import PaperIIClean.FrobeniusPower
import PaperIIClean.ResidualFrobeniusDensity
import PaperIIClean.Batch9Candidates

/-! #1 and #2: final trace and quadratic-twist identities;
the full main theorem still requires actual motive comparison. -/
namespace PaperIIClean.NonGeometric.E
theorem inert_trace_from_roots {R : Type*} [CommRing R]
    (a b t n : R) (ht : a+b = t) (hn : a*b = n) :
    a^2+b^2 = t^2-2*n := by
  rw [← ht, ← hn]
  ring
theorem quadratic_twist_inert_trace {R : Type*} [CommRing R]
    (a b d : R) (hd : d*d = 1) :
    (d*a)^2+(d*b)^2 = a^2+b^2 := by
  calc
    (d*a)^2+(d*b)^2 = (d*d)*(a^2+b^2) := by ring
    _ = a^2+b^2 := by rw [hd, one_mul]
end PaperIIClean.NonGeometric.E
