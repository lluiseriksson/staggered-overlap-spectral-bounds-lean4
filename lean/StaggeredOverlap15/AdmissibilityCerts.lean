/-
  StaggeredOverlap15/AdmissibilityCerts.lean
  Pure-Init Lean 4.36.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).
  Algebraic Cauchy-Schwarz inequalities over Int used in the symmetric coupling reductions.
  (Interval-partition positivity of u_{2f} and u_{1f} is certified in Layer 2
   src/exact_certificates.py and Layer 3 src/interval_audit.py.)
-/

import StaggeredOverlap15.Basic

namespace StaggeredOverlap15

/-- Exact algebraic Cauchy-Schwarz quadratic upper bound:
    for all a, b in Int, (a + b)^2 <= 2*(a^2 + b^2). -/
theorem cauchy_schwarz_2 (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h : (a - b) * (a - b) ≥ 0 := int_sq_nonneg _
  have hid : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    omega
  omega

/-- Four-term algebraic Cauchy-Schwarz inequality:
    for all a, b, c, d in Int, (a + b + c + d)^2 <= 4*(a^2 + b^2 + c^2 + d^2). -/
theorem cauchy_schwarz_4 (a b c d : Int) :
    (a + b + c + d) * (a + b + c + d) ≤ 4 * (a * a + b * b + c * c + d * d) := by
  have h1 := cauchy_schwarz_2 a b
  have h2 := cauchy_schwarz_2 c d
  have h3 := cauchy_schwarz_2 (a + b) (c + d)
  have h4 : (a + b + c + d) = (a + b) + (c + d) := by omega
  rw [h4]
  omega

end StaggeredOverlap15
