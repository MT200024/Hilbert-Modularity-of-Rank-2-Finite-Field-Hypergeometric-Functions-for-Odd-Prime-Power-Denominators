"""Read-only byte snapshots. No manuscript write operations."""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path


@dataclass(frozen=True)
class Snapshot:
    path: Path
    data: bytes
    digest: str

    @classmethod
    def read(cls, path):
        path = Path(path).resolve(strict=True)
        if not path.is_file():
            raise ValueError("Input must be a regular file")
        data = path.read_bytes()
        return cls(path, data, sha256(data).hexdigest())

    def require_unchanged(self):
        if sha256(self.path.read_bytes()).hexdigest() != self.digest:
            raise ValueError("Input changed during audit: " + str(self.path))

    def require_expected(self, expected):
        if expected is not None and self.digest != expected.lower():
            raise ValueError("Input does not match approved SHA-256")
