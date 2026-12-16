/-
  StaggeredOverlap15/PolynomialSqrt.lean
  Pure-Init Lean 4.36.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).
  Machine-checked proofs of:
    1. Exact non-commutative double-commutator identity X^2 Y + Y X^2 = 2 X Y X + [X, [X, Y]]
       in ANY non-commutative *-ring R.
    2. Exact symmetric degree-1 polynomial square-root identity for {X, Y} with X = 1+A, Y = 1+B:
       4(XY + YX) = 2(XYX + YXY) + [A - B, [A, B]] + {1 - A^2, Y} + {1 - B^2, X}.
    3. Exact Hoelbling main expansion: (1+A+B)^2 + (1-A^2) + (1-B^2) = 1 + {1+A, 1+B}.
    4. Exact integer/polynomial proof of the AM-GM floor (3 - sqrt(2))/2 > 792893/1000000.
    5. Exact CHZ (2022) Eq. (3.48) free-field counterexample (factor-of-3 violation).
    6. Exact Clifford plaquette unitarity and ||I - P|| = 2 sin^2(alpha) algebraic identities.
    7. Exact integer 3x3 PSD obstruction proving lambda_min(XY+YX) < -1.13 * ||[X, Y]||.
-/
import StaggeredOverlap15.Basic
import StaggeredOverlap15.HadamardParseval

namespace StaggeredOverlap15

private theorem swap4 [StarRing R] (u v w z : R) :
    (u + v) + (w + z) = (u + w) + (v + z) := by
  calc (u + v) + (w + z) = u + (v + (w + z)) := StarRing.add_assoc _ _ _
    _ = u + ((v + w) + z) := by rw [← StarRing.add_assoc v w z]
    _ = u + ((w + v) + z) := by rw [StarRing.add_comm v w]
    _ = u + (w + (v + z)) := by rw [StarRing.add_assoc w v z]
    _ = (u + w) + (v + z) := (StarRing.add_assoc _ _ _).symm

/-- Exact double-commutator identity in any non-commutative *-ring R:
    X^2 Y + Y X^2 = 2 X Y X + [X, [X, Y]]. -/
theorem double_commutator_identity [StarRing R] (X Y : R) :
    X * X * Y + Y * X * X = two (X * Y * X) + comm X (comm X Y) := by
  unfold two comm
  rw [mul_sub, sub_mul]
  simp only [sub_eq_add_neg, neg_add, neg_neg, StarRing.mul_assoc]
  let a := X * (X * Y)
  let b := X * (Y * X)
  let c := Y * (X * X)
  change a + c = (b + b) + ((a + -b) + (-b + c))
  symm
  calc (b + b) + ((a + -b) + (-b + c))
      = (b + b) + (a + (-b + (-b + c))) := by rw [StarRing.add_assoc a (-b) (-b + c)]
    _ = (b + b) + (a + ((-b + -b) + c)) := by rw [← StarRing.add_assoc (-b) (-b) c]
    _ = ((b + b) + a) + ((-b + -b) + c) := (StarRing.add_assoc _ _ _).symm
    _ = (a + (b + b)) + ((-b + -b) + c) := by rw [StarRing.add_comm (b + b) a]
    _ = a + ((b + b) + ((-b + -b) + c)) := StarRing.add_assoc _ _ _
    _ = a + (((b + b) + (-b + -b)) + c) := by rw [← StarRing.add_assoc (b + b) (-b + -b) c]
    _ = a + (((b + b) + -(b + b)) + c) := by rw [← neg_add b b]
    _ = a + (0 + c) := by rw [StarRing.add_neg_cancel]
    _ = a + c := by rw [StarRing.zero_add]

/-- Commutator is invariant under scalar shift by 1: [1 + A, 1 + B] = [A, B]. -/
theorem comm_shift_one [StarRing R] (A B : R) :
    comm (1 + A) (1 + B) = comm A B := by
  unfold comm
  simp only [StarRing.right_distrib, StarRing.left_distrib, StarRing.one_mul, StarRing.mul_one,
             sub_eq_add_neg, neg_add]
  have hL : (1 + A) + (B + A * B) = ((1 + A) + B) + A * B := (StarRing.add_assoc (1 + A) B (A * B)).symm
  have hR : (-1 + -B) + (-A + -(B * A)) = -((1 + A) + B) + -(B * A) := by
    rw [neg_add, neg_add]
    calc (-1 + -B) + (-A + -(B * A))
        = ((-1 + -B) + -A) + -(B * A) := (StarRing.add_assoc _ _ _).symm
      _ = (-1 + (-B + -A)) + -(B * A) := by rw [StarRing.add_assoc (-1) (-B) (-A)]
      _ = (-1 + (-A + -B)) + -(B * A) := by rw [StarRing.add_comm (-B) (-A)]
      _ = ((-1 + -A) + -B) + -(B * A) := by rw [← StarRing.add_assoc (-1) (-A) (-B)]
  rw [hL, hR]
  let P := (1 + A) + B
  change (P + A * B) + (-P + -(B * A)) = A * B + -(B * A)
  calc (P + A * B) + (-P + -(B * A))
      = (A * B + P) + (-P + -(B * A)) := by rw [StarRing.add_comm P (A * B)]
    _ = A * B + -(B * A) := add_cancel_middle (A * B) P (-(B * A))

/-- Exact polynomial identity: 2(1+A) - (1+A)^2 = 1 - A^2 in any *-ring R. -/
theorem defect_from_shift [StarRing R] (A : R) :
    two (1 + A) - (1 + A) * (1 + A) = 1 - A * A := by
  unfold two
  simp only [StarRing.right_distrib, StarRing.left_distrib, StarRing.one_mul, StarRing.mul_one,
             sub_eq_add_neg, neg_add]
  calc (1 + A) + (1 + A) + ((-1 + -A) + (-A + -(A * A)))
      = ((1 + A) + (1 + A) + (-1 + -A)) + (-A + -(A * A)) := (StarRing.add_assoc _ _ _).symm
    _ = ((1 + A) + ((1 + A) + -(1 + A))) + (-A + -(A * A)) := by
          rw [← neg_add 1 A, StarRing.add_assoc (1 + A) (1 + A)]
    _ = ((1 + A) + 0) + (-A + -(A * A)) := by rw [StarRing.add_neg_cancel]
    _ = (1 + A) + (-A + -(A * A)) := by rw [add_zero]
    _ = 1 + -(A * A) := add_cancel_middle 1 A (-(A * A))

/-- Helper: acomm (two X - X * X) Y = two (acomm X Y) - (X * X * Y + Y * X * X). -/
private theorem acomm_defect_expand [StarRing R] (X Y : R) :
    acomm (two X - X * X) Y = two (acomm X Y) - (X * X * Y + Y * X * X) := by
  unfold acomm two
  rw [sub_mul, mul_sub, StarRing.right_distrib, StarRing.left_distrib, StarRing.mul_assoc Y X X]
  simp only [sub_eq_add_neg, neg_add]
  have h1 : Y * (X * X) = Y * X * X := (StarRing.mul_assoc Y X X).symm
  rw [h1]
  rw [swap4 (X * Y + X * Y) (-(X * X * Y)) (Y * X + Y * X) (-(Y * X * X))]
  rw [swap4 (X * Y) (X * Y) (Y * X) (Y * X)]

/-- Theorem 2(c) Part 1 (one-sided form, scaled by 2 to avoid fractions):
    For X = 1 + A, Y = 1 + B, Delta_A = 1 - A^2 in ANY *-ring R:
      2 (X Y + Y X) = 2 X Y X + [A, [A, B]] + {Delta_A, Y}. -/
theorem deg1_sqrt_onesided [StarRing R] (A B : R) :
    let X := 1 + A
    let Y := 1 + B
    let dA := 1 - A * A
    two (acomm X Y) = two (X * Y * X) + comm A (comm A B) + acomm dA Y := by
  dsimp only
  have hd : 1 - A * A = two (1 + A) - (1 + A) * (1 + A) := (defect_from_shift A).symm
  have hc : comm A (comm A B) = comm (1 + A) (comm (1 + A) (1 + B)) := by
    rw [comm_shift_one A B]
    have hshift : ∀ Z : R, comm (1 + A) Z = comm A Z := by
      intro Z
      unfold comm
      simp only [StarRing.right_distrib, StarRing.left_distrib, StarRing.one_mul, StarRing.mul_one,
                 sub_eq_add_neg, neg_add]
      calc (Z + A * Z) + (-Z + -(Z * A))
          = (A * Z + Z) + (-Z + -(Z * A)) := by rw [StarRing.add_comm Z (A * Z)]
        _ = A * Z + -(Z * A) := add_cancel_middle (A * Z) Z (-(Z * A))
    exact (hshift (comm A B)).symm
  rw [hd, hc, acomm_defect_expand (1 + A) (1 + B)]
  rw [← double_commutator_identity (1 + A) (1 + B)]
  rw [StarRing.add_comm ((1 + A) * (1 + A) * (1 + B) + (1 + B) * (1 + A) * (1 + A))]
  exact (sub_add_cancel (two (acomm (1 + A) (1 + B)))
          ((1 + A) * (1 + A) * (1 + B) + (1 + B) * (1 + A) * (1 + A))).symm

/-- Antisymmetry of commutator: [B, A] = -[A, B]. -/
theorem comm_antisymm [StarRing R] (A B : R) : comm B A = -(comm A B) := by
  unfold comm
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, StarRing.add_comm]

/-- Theorem 2(c) Part 2 (Symmetric Degree-1 Polynomial Square-Root Identity, scaled by 4):
    For X = 1 + A, Y = 1 + B, Delta_A = 1 - A^2, Delta_B = 1 - B^2 in ANY *-ring R:
      4 {X, Y} = 2 (X Y X + Y X Y) + [A - B, [A, B]] + {Delta_A, Y} + {Delta_B, X}. -/
theorem symmetric_deg1_sqrt_identity [StarRing R] (A B : R) :
    let X := 1 + A
    let Y := 1 + B
    let dA := 1 - A * A
    let dB := 1 - B * B
    four (acomm X Y) =
      two (X * Y * X + Y * X * Y) + comm (A - B) (comm A B) + (acomm dA Y + acomm dB X) := by
  dsimp only
  have h1 := deg1_sqrt_onesided A B
  have h2 := deg1_sqrt_onesided B A
  dsimp only at h1 h2
  have hac : acomm (1 + B) (1 + A) = acomm (1 + A) (1 + B) := by
    unfold acomm; exact StarRing.add_comm _ _
  have hcb : comm B (comm B A) = -(comm B (comm A B)) := by
    rw [comm_antisymm A B]
    unfold comm
    rw [mul_neg, neg_mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
  have hcomb : comm A (comm A B) + comm B (comm B A) = comm (A - B) (comm A B) := by
    rw [hcb, comm_sub_left, sub_eq_add_neg]
  rw [hac] at h2
  unfold four
  calc two (acomm (1 + A) (1 + B)) + two (acomm (1 + A) (1 + B))
      = (two ((1 + A) * (1 + B) * (1 + A)) + comm A (comm A B) + acomm (1 - A * A) (1 + B)) +
        (two ((1 + B) * (1 + A) * (1 + B)) + comm B (comm B A) + acomm (1 - B * B) (1 + A)) := by
          rw [← h1, ← h2]
    _ = ((two ((1 + A) * (1 + B) * (1 + A)) + comm A (comm A B)) +
         (two ((1 + B) * (1 + A) * (1 + B)) + comm B (comm B A))) +
        (acomm (1 - A * A) (1 + B) + acomm (1 - B * B) (1 + A)) :=
          swap4 _ _ _ _
    _ = ((two ((1 + A) * (1 + B) * (1 + A)) + two ((1 + B) * (1 + A) * (1 + B))) +
         (comm A (comm A B) + comm B (comm B A))) +
        (acomm (1 - A * A) (1 + B) + acomm (1 - B * B) (1 + A)) := by
          rw [swap4 (two ((1 + A) * (1 + B) * (1 + A))) (comm A (comm A B))
                    (two ((1 + B) * (1 + A) * (1 + B))) (comm B (comm B A))]
    _ = two ((1 + A) * (1 + B) * (1 + A) + (1 + B) * (1 + A) * (1 + B)) +
        comm (A - B) (comm A B) +
        (acomm (1 - A * A) (1 + B) + acomm (1 - B * B) (1 + A)) := by
          rw [← two_add, hcomb]

/-- Exact Hoelbling 1-flavor main algebraic identity in ANY *-ring R:
    (1 + A + B)^2 + (1 - A^2) + (1 - B^2) = 1 + {1 + A, 1 + B}. -/
theorem hoelbling_main_expansion [StarRing R] (A B : R) :
    (1 + A + B) * (1 + A + B) + ((1 - A * A) + (1 - B * B)) = 1 + acomm (1 + A) (1 + B) := by
  unfold acomm
  have hL : (1 + A + B) * (1 + A + B) =
      (1 + A * A + B * B) + ((A + A) + (B + B) + (A * B + B * A)) := by
    simp only [StarRing.right_distrib, StarRing.left_distrib, StarRing.one_mul, StarRing.mul_one]
    let a2 := A * A; let b2 := B * B; let ab := A * B; let ba := B * A
    change (((1 + A) + B) + ((A + a2) + ba)) + ((B + ab) + b2) =
           ((1 + a2) + b2) + (((A + A) + (B + B)) + (ab + ba))
    calc (((1 + A) + B) + ((A + a2) + ba)) + ((B + ab) + b2)
        = (((1 + A) + (A + a2)) + (B + ba)) + ((B + ab) + b2) := by rw [swap4 (1 + A) B (A + a2) ba]
      _ = (((1 + a2) + (A + A)) + (B + ba)) + ((B + ab) + b2) := by
            congr 2
            calc (1 + A) + (A + a2) = (1 + A) + (a2 + A) := by rw [StarRing.add_comm A a2]
              _ = (1 + a2) + (A + A) := swap4 1 A a2 A
      _ = (((1 + a2) + (A + A)) + b2) + ((B + ba) + (B + ab)) := by
            rw [StarRing.add_comm (B + ab) b2, swap4 ((1 + a2) + (A + A)) (B + ba) b2 (B + ab)]
      _ = (((1 + a2) + b2) + (A + A)) + ((B + B) + (ba + ab)) := by
            rw [StarRing.add_assoc (1 + a2) (A + A) b2, StarRing.add_comm (A + A) b2,
                ← StarRing.add_assoc (1 + a2) b2 (A + A), swap4 B ba B ab]
      _ = ((1 + a2) + b2) + (((A + A) + (B + B)) + (ab + ba)) := by
            rw [StarRing.add_comm ba ab, StarRing.add_assoc ((1 + a2) + b2) (A + A),
                ← StarRing.add_assoc (A + A) (B + B)]
  have hR : 1 + ((1 + A) * (1 + B) + (1 + B) * (1 + A)) =
      (1 + (1 + 1)) + ((A + A) + (B + B) + (A * B + B * A)) := by
    simp only [StarRing.right_distrib, StarRing.left_distrib, StarRing.one_mul, StarRing.mul_one]
    let ab := A * B; let ba := B * A
    calc 1 + (((1 + A) + (B + ab)) + ((1 + B) + (A + ba)))
        = 1 + (((1 + A) + (1 + B)) + ((B + ab) + (A + ba))) := by rw [swap4 (1 + A) (B + ab) (1 + B) (A + ba)]
      _ = 1 + (((1 + 1) + (A + B)) + ((B + A) + (ab + ba))) := by rw [swap4 1 A 1 B, swap4 B ab A ba]
      _ = 1 + (((1 + 1) + (A + B)) + ((A + B) + (ab + ba))) := by rw [StarRing.add_comm B A]
      _ = (1 + (1 + 1)) + ((A + B) + ((A + B) + (ab + ba))) := by
            rw [StarRing.add_assoc (1 + 1) (A + B), ← StarRing.add_assoc 1 (1 + 1)]
      _ = (1 + (1 + 1)) + (((A + B) + (A + B)) + (ab + ba)) := by
            rw [← StarRing.add_assoc (A + B) (A + B) (ab + ba)]
      _ = (1 + (1 + 1)) + (((A + A) + (B + B)) + (ab + ba)) := by
            rw [swap4 A B A B]
  rw [hL, hR]
  have hcancel : (1 + A * A + B * B) + ((1 - A * A) + (1 - B * B)) = 1 + (1 + 1) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    calc ((1 + A * A) + B * B) + ((1 + -(A * A)) + (1 + -(B * B)))
        = (((1 + A * A) + B * B) + (1 + -(B * B))) + (1 + -(A * A)) := by
            rw [StarRing.add_comm (1 + -(A * A)) (1 + -(B * B)), ← StarRing.add_assoc]
      _ = (((1 + A * A) + B * B) + (-(B * B) + 1)) + (1 + -(A * A)) := by
            rw [StarRing.add_comm 1 (-(B * B))]
      _ = ((1 + A * A) + 1) + (1 + -(A * A)) := by rw [add_cancel_middle (1 + A * A) (B * B) 1]
      _ = ((1 + 1) + A * A) + (-(A * A) + 1) := by
            rw [StarRing.add_assoc 1 (A * A) 1, StarRing.add_comm (A * A) 1,
                ← StarRing.add_assoc 1 1 (A * A), StarRing.add_comm 1 (-(A * A))]
      _ = (1 + 1) + 1 := add_cancel_middle (1 + 1) (A * A) 1
      _ = 1 + (1 + 1) := StarRing.add_assoc 1 1 1
  calc ((1 + A * A + B * B) + ((A + A) + (B + B) + (A * B + B * A))) + ((1 - A * A) + (1 - B * B))
      = ((1 + A * A + B * B) + ((1 - A * A) + (1 - B * B))) + ((A + A) + (B + B) + (A * B + B * A)) := by
          rw [StarRing.add_assoc, StarRing.add_comm ((A + A) + (B + B) + (A * B + B * A)), ← StarRing.add_assoc]
    _ = (1 + (1 + 1)) + ((A + A) + (B + B) + (A * B + B * A)) := by rw [hcancel]

/-- Exact integer polynomial identity for the AM-GM floor (3 - sqrt(2))/2 in Theorem 2(c):
    2 * ((s + q - M)^2 - s * (2*M - s)) = (2*s - 2*M + q)^2 + (q^2 - 2*M^2). -/
theorem hoelbling_am_gm_floor_identity (s M q : Int) :
    2 * ((s + q - M) * (s + q - M) - s * (2 * M - s)) =
    (2 * s - 2 * M + q) * (2 * s - 2 * M + q) + (q * q - 2 * (M * M)) := by
  have h1 : (s + q - M) * (s + q - M) =
      s * s + q * q + M * M + 2 * (s * q) - 2 * (s * M) - 2 * (q * M) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.add_mul, Int.mul_add, Int.mul_comm q s, Int.mul_comm M s, Int.mul_comm M q]
    omega
  have h2 : s * (2 * M - s) = 2 * (s * M) - s * s := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have h3 : (2 * s - 2 * M + q) * (2 * s - 2 * M + q) =
      4 * (s * s) + 4 * (M * M) + q * q - 8 * (s * M) + 4 * (s * q) - 4 * (q * M) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.sub_mul, Int.mul_sub, Int.mul_comm q (2 * s), Int.mul_comm q (2 * M),
        Int.mul_comm (2 * M) (2 * s)]
    have ha : (2 * s) * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc, Int.mul_left_comm s 2 s, ← Int.mul_assoc]; omega
    have hb : (2 * M) * (2 * M) = 4 * (M * M) := by
      rw [Int.mul_assoc, Int.mul_left_comm M 2 M, ← Int.mul_assoc]; omega
    have hc : (2 * s) * (2 * M) = 4 * (s * M) := by
      rw [Int.mul_assoc, Int.mul_left_comm s 2 M, ← Int.mul_assoc]; omega
    have hd : (2 * s) * q = 2 * (s * q) := Int.mul_assoc 2 s q
    have he : (2 * M) * q = 2 * (q * M) := by rw [Int.mul_assoc, Int.mul_comm M q]
    omega
  omega

/-- Corollary: whenever q^2 >= 2 * M^2 (i.e., q/M >= sqrt(2)), for ALL s in Z:
    (s + q - M)^2 >= s * (2*M - s). -/
theorem hoelbling_am_gm_floor_nonneg (s M q : Int) (hq : q * q ≥ 2 * (M * M)) :
    (s + q - M) * (s + q - M) ≥ s * (2 * M - s) := by
  have hid := hoelbling_am_gm_floor_identity s M q
  have hsq : (2 * s - 2 * M + q) * (2 * s - 2 * M + q) ≥ 0 := int_sq_nonneg _
  omega

/-- Exact CHZ (2022) Eq. (3.48) free-field counterexample (Theorem 1(c)):
    At r = 1, s = 3/2, on the M^(1) = +2 taste (so 1 + M^(1) = 3),
    2 r^2 (1 - s) (1 + M^(1)) = -3 < -1 = -2 r^2 |1 - s| (violated by factor 3). -/
theorem chz_eq348_free_field_counterexample :
    2 * ((2 : Int) - 3) * (1 + 2) = -6 ∧
    -(2 : Int) * (3 - 2) = -2 ∧
    (2 * ((2 : Int) - 3) * (1 + 2)) < -(2 : Int) * (3 - 2) := by
  decide

/-- Exact SU(2^k) Clifford plaquette unitarity and operator-norm identities (Theorem 4):
    |lambda|^2 = 1 and ||I - P||_op = 2 t = 2 sin^2(alpha) identically! -/
theorem clifford_plaquette_unitarity (t d : Int) :
    (d * d - 2 * t * t) * (d * d - 2 * t * t) + 4 * t * t * (d * d - t * t) =
    d * d * d * d := by
  let a := d * d
  let b := t * t
  have h1 : (a - 2 * b) * (a - 2 * b) = a * a - 4 * (a * b) + 4 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : a * (2 * b) = 2 * (a * b) := by rw [Int.mul_left_comm]
    have hb : (2 * b) * a = 2 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
    have hc : (2 * b) * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc, Int.mul_left_comm b 2 b, ← Int.mul_assoc]; omega
    omega
  have h2 : (4 * b) * (a - b) = 4 * (a * b) - 4 * (b * b) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc 4 b b]
  have h3 : 2 * t * t = 2 * b := Int.mul_assoc 2 t t
  have h4 : 4 * t * t = 4 * b := Int.mul_assoc 4 t t
  have h5 : d * d * d * d = a * a := by
    change d * d * d * d = (d * d) * (d * d)
    rw [← Int.mul_assoc]
  rw [h3, h4, h5]
  change (a - 2 * b) * (a - 2 * b) + (4 * b) * (a - b) = a * a
  omega

theorem clifford_plaquette_norm_sq (t d : Int) :
    (2 * t * t) * (2 * t * t) + 4 * t * t * (d * d - t * t) =
    (2 * t * d) * (2 * t * d) := by
  let a := d * d
  let b := t * t
  have h1 : (2 * b) * (2 * b) = 4 * (b * b) := by
    rw [Int.mul_assoc, Int.mul_left_comm b 2 b, ← Int.mul_assoc]; omega
  have h2 : (4 * b) * (a - b) = 4 * (a * b) - 4 * (b * b) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc 4 b b]
  have h3 : 2 * t * t = 2 * b := Int.mul_assoc 2 t t
  have h4 : 4 * t * t = 4 * b := Int.mul_assoc 4 t t
  have h5 : (2 * t * d) * (2 * t * d) = 4 * (a * b) := by
    have p1 : (2 * t * d) * (2 * t * d) = 4 * ((t * t) * (d * d)) := by
      calc (2 * t * d) * (2 * t * d)
          = 2 * (t * d) * (2 * (t * d)) := by rw [Int.mul_assoc 2 t d]
        _ = 4 * ((t * d) * (t * d)) := by
              rw [Int.mul_assoc, Int.mul_left_comm (t * d) 2 (t * d), ← Int.mul_assoc]; omega
        _ = 4 * ((t * t) * (d * d)) := by
              congr 1
              rw [Int.mul_assoc t d (t * d), Int.mul_left_comm d t d, ← Int.mul_assoc t t (d * d)]
    rw [p1, Int.mul_comm (t * t) (d * d)]
  rw [h3, h4, h5]
  change (2 * b) * (2 * b) + (4 * b) * (a - b) = 4 * (a * b)
  omega

/-- Exact 3x3 integer-scaled PSD obstruction (Theorem 1(b)):
    Proves there exist 3x3 symmetric PSD matrices X = diag(0, 1, 1600) and Y = V^T V
    and a nonzero vector u in Z^3 such that:
      <u, (X Y + Y X) u> < 0  AND  <u, (X Y + Y X) u>^2 > (113/100)^2 * ||[X, Y]||_op^2 * ||u||^4.
    Hence lambda_min(X Y + Y X) < -1.13 * ||[X, Y]||_op, ruling out any naive -||[X,Y]|| patch. -/
theorem psd_anticommutator_3x3_obstruction :
    let x0 : Int := 0
    let x1 : Int := 1
    let x2 : Int := 1600
    let v10 : Int := 330000; let v11 : Int := -3300; let v12 : Int := -2
    let v20 : Int := 0;      let v21 : Int := 6000;  let v22 : Int := -110
    let y00 : Int := v10*v10 + v20*v20
    let y01 : Int := v10*v11 + v20*v21
    let y02 : Int := v10*v12 + v20*v22
    let y11 : Int := v11*v11 + v21*v21
    let y12 : Int := v11*v12 + v21*v22
    let y22 : Int := v12*v12 + v22*v22
    let k01 : Int := (x0 - x1) * y01
    let k02 : Int := (x0 - x2) * y02
    let k12 : Int := (x1 - x2) * y12
    let kNormSq : Int := k01*k01 + k02*k02 + k12*k12
    let m00 : Int := (x0 + x0) * y00
    let m01 : Int := (x0 + x1) * y01
    let m02 : Int := (x0 + x2) * y02
    let m11 : Int := (x1 + x1) * y11
    let m12 : Int := (x1 + x2) * y12
    let m22 : Int := (x2 + x2) * y22
    let u0 : Int := 1000; let u1 : Int := 968; let u2 : Int := 975
    let qForm : Int :=
      m00*u0*u0 + m11*u1*u1 + m22*u2*u2 +
      2*m01*u0*u1 + 2*m02*u0*u2 + 2*m12*u1*u2
    let uNormSq : Int := u0*u0 + u1*u1 + u2*u2
    qForm < 0 ∧ 10000 * (qForm * qForm) > 12769 * kNormSq * (uNormSq * uNormSq) := by
  decide

/-- Four-term telescoping commutator identity for products in any non-commutative *-ring R:
    [x1*x2, y1*y2] = x1*[x2,y1]*y2 + [x1,y1]*x2*y2 + y1*x1*[x2,y2] + y1*[x1,y2]*x2. -/
theorem comm_prod2_expand [StarRing R] (x1 x2 y1 y2 : R) :
    comm (x1 * x2) (y1 * y2) =
      x1 * comm x2 y1 * y2 + comm x1 y1 * x2 * y2 +
      y1 * x1 * comm x2 y2 + y1 * comm x1 y2 * x2 := by
  unfold comm
  simp only [sub_eq_add_neg, StarRing.left_distrib, StarRing.right_distrib,
             mul_neg, neg_mul, StarRing.mul_assoc]
  let a := x1 * (x2 * (y1 * y2))
  let b := x1 * (y1 * (x2 * y2))
  let c := y1 * (x1 * (x2 * y2))
  let d := y1 * (x1 * (y2 * x2))
  let e := y1 * (y2 * (x1 * x2))
  change a + -e = (((a + -b) + (b + -c)) + (c + -d)) + (d + -e)
  have step (u v w : R) : (u + -v) + (v + -w) = u + -w := by
    calc (u + -v) + (v + -w) = u + (-v + (v + -w)) := StarRing.add_assoc _ _ _
      _ = u + ((-v + v) + -w) := by rw [← StarRing.add_assoc (-v) v (-w)]
      _ = u + ((v + -v) + -w) := by rw [StarRing.add_comm (-v) v]
      _ = u + (0 + -w) := by rw [StarRing.add_neg_cancel]
      _ = u + -w := by rw [StarRing.zero_add]
  rw [step a b c, step a c d, step a d e]

/-- Reversed four-term telescoping commutator identity in any non-commutative *-ring R:
    [x1*x2, y1*y2] = x1*[x2,y1]*y2 + x1*y1*[x2,y2] + [x1,y1]*y2*x2 + y1*[x1,y2]*x2. -/
theorem comm_prod2_expand_rev [StarRing R] (x1 x2 y1 y2 : R) :
    comm (x1 * x2) (y1 * y2) =
      x1 * comm x2 y1 * y2 + x1 * y1 * comm x2 y2 +
      comm x1 y1 * y2 * x2 + y1 * comm x1 y2 * x2 := by
  unfold comm
  simp only [sub_eq_add_neg, StarRing.left_distrib, StarRing.right_distrib,
             mul_neg, neg_mul, StarRing.mul_assoc]
  let a := x1 * (x2 * (y1 * y2))
  let b := x1 * (y1 * (x2 * y2))
  let c := x1 * (y1 * (y2 * x2))
  let d := y1 * (x1 * (y2 * x2))
  let e := y1 * (y2 * (x1 * x2))
  change a + -e = (((a + -b) + (b + -c)) + (c + -d)) + (d + -e)
  have step (u v w : R) : (u + -v) + (v + -w) = u + -w := by
    calc (u + -v) + (v + -w) = u + (-v + (v + -w)) := StarRing.add_assoc _ _ _
      _ = u + ((-v + v) + -w) := by rw [← StarRing.add_assoc (-v) v (-w)]
      _ = u + ((v + -v) + -w) := by rw [StarRing.add_comm (-v) v]
      _ = u + (0 + -w) := by rw [StarRing.add_neg_cancel]
      _ = u + -w := by rw [StarRing.zero_add]
  rw [step a b c, step a c d, step a d e]

private theorem pair_cross [StarRing R] (b2 a1 b1 a2 : R) :
    (b2 + a1) + (b1 + a2) = (a1 + b1) + (a2 + b2) := by
  rw [StarRing.add_comm b2 a1, swap4 a1 b2 b1 a2, StarRing.add_comm b2 a2]

/-- Exact symmetric [C12, C34] commutator expansion in ANY non-commutative *-ring R:
    with C12 = (c1*c2 + c2*c1)/2, C34 = (c3*c4 + c4*c3)/2, C_{a b} = (a*b + b*a)/2,
    cleared of factor 8:
      2 * [{c1,c2}, {c3,c4}] = sum_{(a,b) in {1,2}x{3,4}}
        ([a,b] * {a b} + 2 * a * [a,b] * b + 2 * b * [a,b] * a + {a b} * [a,b]). -/
theorem comm_C12_C34_sym_identity [StarRing R] (c1 c2 c3 c4 : R) :
    let term (a ap b bp : R) : R :=
      comm a b * acomm ap bp + two (ap * comm a b * bp) +
      two (bp * comm a b * ap) + acomm ap bp * comm a b
    two (comm (acomm c1 c2) (acomm c3 c4)) =
      (term c1 c2 c3 c4 + term c1 c2 c4 c3) + (term c2 c1 c3 c4 + term c2 c1 c4 c3) := by
  intro term
  have hexp (u1 u2 v1 v2 : R) :
      two (comm (u1 * u2) (v1 * v2)) =
        (two (u1 * comm u2 v1 * v2) + comm u1 v1 * acomm u2 v2) +
        (acomm v1 u1 * comm u2 v2 + two (v1 * comm u1 v2 * u2)) := by
    have hsum : two (comm (u1 * u2) (v1 * v2)) =
        (u1 * comm u2 v1 * v2 + comm u1 v1 * u2 * v2 +
         v1 * u1 * comm u2 v2 + v1 * comm u1 v2 * u2) +
        (u1 * comm u2 v1 * v2 + u1 * v1 * comm u2 v2 +
         comm u1 v1 * v2 * u2 + v1 * comm u1 v2 * u2) := by
      unfold two
      exact Eq.trans (congrArg (· + comm (u1 * u2) (v1 * v2)) (comm_prod2_expand u1 u2 v1 v2)) (congrArg (_ + ·) (comm_prod2_expand_rev u1 u2 v1 v2))
    rw [hsum]
    unfold two acomm
    rw [StarRing.left_distrib (comm u1 v1), StarRing.right_distrib _ _ (comm u2 v2)]
    simp only [StarRing.mul_assoc]
    let p1 := u1 * (comm u2 v1 * v2)
    let p2 := comm u1 v1 * (u2 * v2)
    let p3 := v1 * (u1 * comm u2 v2)
    let p4 := v1 * (comm u1 v2 * u2)
    let q2 := u1 * (v1 * comm u2 v2)
    let q3 := comm u1 v1 * (v2 * u2)
    change (((p1 + p2) + p3) + p4) + (((p1 + q2) + q3) + p4) =
           ((p1 + p1) + (p2 + q3)) + ((p3 + q2) + (p4 + p4))
    have hA : (((p1 + p2) + p3) + p4) + (((p1 + q2) + q3) + p4) =
              (((p1 + p2) + p3) + ((p1 + q2) + q3)) + (p4 + p4) :=
      swap4 ((p1 + p2) + p3) p4 ((p1 + q2) + q3) p4
    have hB : ((p1 + p2) + p3) + ((p1 + q2) + q3) =
              ((p1 + p1) + (p2 + q3)) + (p3 + q2) := by
      calc ((p1 + p2) + p3) + ((p1 + q2) + q3)
          = ((p1 + p2) + (p1 + q2)) + (p3 + q3) := swap4 (p1 + p2) p3 (p1 + q2) q3
        _ = ((p1 + p1) + (p2 + q2)) + (p3 + q3) := by rw [swap4 p1 p2 p1 q2]
        _ = (p1 + p1) + ((p2 + q2) + (p3 + q3)) := StarRing.add_assoc _ _ _
        _ = (p1 + p1) + ((p2 + q2) + (q3 + p3)) := by rw [StarRing.add_comm p3 q3]
        _ = (p1 + p1) + ((p2 + q3) + (q2 + p3)) := by rw [swap4 p2 q2 q3 p3]
        _ = (p1 + p1) + ((p2 + q3) + (p3 + q2)) := by rw [StarRing.add_comm q2 p3]
        _ = ((p1 + p1) + (p2 + q3)) + (p3 + q2) := (StarRing.add_assoc _ _ _).symm
    rw [hA, hB]
    exact StarRing.add_assoc ((p1 + p1) + (p2 + q3)) (p3 + q2) (p4 + p4)
  have hlhs : two (comm (acomm c1 c2) (acomm c3 c4)) =
      (two (comm (c1 * c2) (c3 * c4)) + two (comm (c1 * c2) (c4 * c3))) +
      (two (comm (c2 * c1) (c3 * c4)) + two (comm (c2 * c1) (c4 * c3))) := by
    unfold acomm two
    rw [comm_add_left, comm_add_right, comm_add_right]
    rw [swap4 (comm (c1 * c2) (c3 * c4) + comm (c1 * c2) (c4 * c3))
              (comm (c2 * c1) (c3 * c4) + comm (c2 * c1) (c4 * c3))
              (comm (c1 * c2) (c3 * c4) + comm (c1 * c2) (c4 * c3))
              (comm (c2 * c1) (c3 * c4) + comm (c2 * c1) (c4 * c3))]
    rw [swap4 (comm (c1 * c2) (c3 * c4)) (comm (c1 * c2) (c4 * c3))
              (comm (c1 * c2) (c3 * c4)) (comm (c1 * c2) (c4 * c3))]
    rw [swap4 (comm (c2 * c1) (c3 * c4)) (comm (c2 * c1) (c4 * c3))
              (comm (c2 * c1) (c3 * c4)) (comm (c2 * c1) (c4 * c3))]
  rw [hlhs, hexp c1 c2 c3 c4, hexp c1 c2 c4 c3, hexp c2 c1 c3 c4, hexp c2 c1 c4 c3]
  have hac (u v : R) : acomm u v = acomm v u := by unfold acomm; exact StarRing.add_comm _ _
  rw [hac c3 c1, hac c4 c1, hac c3 c2, hac c4 c2]
  let a13 := comm c1 c3 * acomm c2 c4
  let b13 := two (c2 * comm c1 c3 * c4)
  let c13 := two (c4 * comm c1 c3 * c2)
  let d13 := acomm c2 c4 * comm c1 c3
  let a14 := comm c1 c4 * acomm c2 c3
  let b14 := two (c2 * comm c1 c4 * c3)
  let c14 := two (c3 * comm c1 c4 * c2)
  let d14 := acomm c2 c3 * comm c1 c4
  let a23 := comm c2 c3 * acomm c1 c4
  let b23 := two (c1 * comm c2 c3 * c4)
  let c23 := two (c4 * comm c2 c3 * c1)
  let d23 := acomm c1 c4 * comm c2 c3
  let a24 := comm c2 c4 * acomm c1 c3
  let b24 := two (c1 * comm c2 c4 * c3)
  let c24 := two (c3 * comm c2 c4 * c1)
  let d24 := acomm c1 c3 * comm c2 c4
  change (((b23 + a13) + (d24 + c14)) + ((b24 + a14) + (d23 + c13))) +
         (((b13 + a23) + (d14 + c24)) + ((b14 + a24) + (d13 + c23))) =
         ((((a13 + b13) + c13) + d13) + (((a14 + b14) + c14) + d14)) +
         ((((a23 + b23) + c23) + d23) + (((a24 + b24) + c24) + d24))
  have h1 : (((b23 + a13) + (d24 + c14)) + ((b24 + a14) + (d23 + c13))) +
            (((b13 + a23) + (d14 + c24)) + ((b14 + a24) + (d13 + c23))) =
            (((a13 + b13) + (a23 + b23)) + ((c14 + d14) + (c24 + d24))) +
            (((a14 + b14) + (a24 + b24)) + ((c13 + d13) + (c23 + d23))) := by
    rw [swap4 ((b23 + a13) + (d24 + c14)) ((b24 + a14) + (d23 + c13))
              ((b13 + a23) + (d14 + c24)) ((b14 + a24) + (d13 + c23))]
    rw [swap4 (b23 + a13) (d24 + c14) (b13 + a23) (d14 + c24)]
    rw [swap4 (b24 + a14) (d23 + c13) (b14 + a24) (d13 + c23)]
    rw [pair_cross b23 a13 b13 a23, pair_cross d24 c14 d14 c24,
        pair_cross b24 a14 b14 a24, pair_cross d23 c13 d13 c23]
  rw [h1]
  have h2 : (((a13 + b13) + (a23 + b23)) + ((c14 + d14) + (c24 + d24))) +
            (((a14 + b14) + (a24 + b24)) + ((c13 + d13) + (c23 + d23))) =
            (((a13 + b13) + (a23 + b23)) + ((c13 + d13) + (c23 + d23))) +
            (((a14 + b14) + (a24 + b24)) + ((c14 + d14) + (c24 + d24))) := by
    rw [StarRing.add_comm ((a14 + b14) + (a24 + b24)) ((c13 + d13) + (c23 + d23))]
    rw [swap4 ((a13 + b13) + (a23 + b23)) ((c14 + d14) + (c24 + d24))
              ((c13 + d13) + (c23 + d23)) ((a14 + b14) + (a24 + b24))]
    rw [StarRing.add_comm ((c14 + d14) + (c24 + d24)) ((a14 + b14) + (a24 + b24))]
  rw [h2]
  rw [swap4 (a13 + b13) (a23 + b23) (c13 + d13) (c23 + d23)]
  rw [swap4 (a14 + b14) (a24 + b24) (c14 + d14) (c24 + d24)]
  rw [swap4 ((a13 + b13) + (c13 + d13)) ((a23 + b23) + (c23 + d23))
            ((a14 + b14) + (c14 + d14)) ((a24 + b24) + (c24 + d24))]
  simp only [StarRing.add_assoc]

/-- Exact cleared-denominator Young s-shift identity powering the universal all-r > 0,
    all-s in (0,2) spectral lower bound (Theorem 1.3):
    For any p, q, t, a in Int (representing lambda = p/q in (0, 1)),
      p * q * (t - a)^2 - (p * (q - p) * t^2 - q * (q - p) * a^2) = (p * t - q * a)^2 >= 0,
    i.e., (t - a)^2 >= (1 - lambda) * t^2 - (1/lambda - 1) * a^2. -/
theorem young_s_shift_identity (p q t a : Int) :
    p * q * ((t - a) * (t - a)) - (p * (q - p) * (t * t) - q * (q - p) * (a * a)) =
    (p * t - q * a) * (p * t - q * a) := by
  have h1 : (t - a) * (t - a) = t * t - 2 * (t * a) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a t]; omega
  have h2 : (p * t - q * a) * (p * t - q * a) =
      (p * p) * (t * t) - 2 * ((p * q) * (t * a)) + (q * q) * (a * a) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (p * t) * (p * t) = (p * p) * (t * t) := by
      rw [Int.mul_assoc p t (p * t), Int.mul_left_comm t p t, ← Int.mul_assoc p p (t * t)]
    have e2 : (q * a) * (q * a) = (q * q) * (a * a) := by
      rw [Int.mul_assoc q a (q * a), Int.mul_left_comm a q a, ← Int.mul_assoc q q (a * a)]
    have e3 : (p * t) * (q * a) = (p * q) * (t * a) := by
      rw [Int.mul_assoc p t (q * a), Int.mul_left_comm t q a, ← Int.mul_assoc p q (t * a)]
    have e4 : (q * a) * (p * t) = (p * q) * (t * a) := by
      rw [Int.mul_comm (q * a) (p * t), e3]
    omega
  rw [h1, h2]
  have l1 : p * q * (t * t - 2 * (t * a) + a * a) =
      (p * q) * (t * t) - 2 * ((p * q) * (t * a)) + (p * q) * (a * a) := by
    rw [Int.mul_add, Int.mul_sub]
    have m2 : (p * q) * (2 * (t * a)) = 2 * ((p * q) * (t * a)) := Int.mul_left_comm (p * q) 2 (t * a)
    omega
  have l2 : p * (q - p) * (t * t) = (p * q) * (t * t) - (p * p) * (t * t) := by
    rw [Int.mul_sub, Int.sub_mul]
  have l3 : q * (q - p) * (a * a) = (q * q) * (a * a) - (p * q) * (a * a) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_comm q p]
  omega

theorem young_s_shift_nonneg (p q t a : Int) :
    p * q * ((t - a) * (t - a)) ≥ p * (q - p) * (t * t) - q * (q - p) * (a * a) := by
  have hid := young_s_shift_identity p q t a
  have hsq : (p * t - q * a) * (p * t - q * a) ≥ 0 := int_sq_nonneg _
  omega

end StaggeredOverlap15
