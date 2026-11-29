"""Conservative inventory of literal LaTeX theorem environments.

Not a TeX engine. Macro-generated statements and multi-file sources are
not expanded. A successful extraction is not mathematical verification.
"""
import re

KINDS = {"theorem", "lemma", "proposition", "definition", "corollary"}
EXTRA = {"claim", "remark", "notation"}
TOKENS = re.compile(r"\\(begin|end|label)\s*\{([^{}]+)\}")
UNSUPPORTED = re.compile(r"\\(?:input|include|subfile|import|subimport|verb\*?)\b")
OPAQUE = {"verbatim", "verbatim*", "lstlisting", "minted", "comment"}


def mask_comments(source):
    # Preserve character offsets and line numbers.
    result = []
    for line in source.splitlines(keepends=True):
        for m in re.finditer("%", line):
            i = m.start()
            preceding = len(line[:i]) - len(line[:i].rstrip("\\"))
            if preceding % 2 == 0:
                line = line[:i] + re.sub(r"[^\r\n]", " ", line[i:])
                break
        result.append(line)
    return "".join(result)


def extract(source):
    clean = mask_comments(source)
    if UNSUPPORTED.search(clean):
        raise ValueError("Unsupported literal input/include/verb; manual review required")
    stack, statements, extra = [], [], []
    for m in TOKENS.finditer(clean):
        cmd, name = m.groups()
        if cmd == "begin":
            if name in OPAQUE:
                raise ValueError("Unsupported opaque environment: " + name)
            stack.append({"kind": name, "start": m.start(), "labels": []})
        elif cmd == "label":
            if stack and stack[-1]["kind"] in KINDS | EXTRA:
                stack[-1]["labels"].append(name)
        else:
            if not stack or stack[-1]["kind"] != name:
                raise ValueError("Unbalanced literal environment: " + name)
            item = stack.pop()
            if name in KINDS | EXTRA:
                start = item.pop("start")
                item["line"] = source.count("\n", 0, start) + 1
                item["end_line"] = source.count("\n", 0, m.end()) + 1
                item["source"] = source[start:m.end()]
                (statements if name in KINDS else extra).append(item)
    if stack:
        raise ValueError("Unclosed literal environment: " + stack[-1]["kind"])
    return sorted(statements, key=lambda s: s["line"]), sorted(extra, key=lambda s: s["line"])
