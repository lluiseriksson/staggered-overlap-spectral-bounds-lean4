/-
  StaggeredOverlap15/HadamardParseval.lean
  Pure-Init Lean 4.36.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).
  Machine-checked proofs in any non-commutative *-ring R (e.g. B(H)):
    1. Z_2 x Z_2 Hadamard-Parseval commutator identity (Theorem 2(a)).
    2. Arbitrary-length non-commutative operator-convexity identity on List R (Theorem 2(b)).
    3. Arbitrary-length non-commutative telescoping sum-of-squares identity (Theorem 2(b)).
    4. Exact Hermitian-part cross-term cancellation for Combes-Thomas (Theorem 5(a)).
-/
import StaggeredOverlap15.Basic

namespace StaggeredOverlap15

def two [StarRing R] (x : R) : R := x + x
def four [StarRing R] (x : R) : R := two (two x)

theorem two_add [StarRing R] (a b : R) : two (a + b) = two a + two b := by
  unfold two
  calc (a + b) + (a + b)
      = a + (b + (a + b)) := StarRing.add_assoc _ _ _
    _ = a + ((b + a) + b) := by rw [← StarRing.add_assoc b a b]
    _ = a + ((a + b) + b) := by rw [StarRing.add_comm b a]
    _ = a + (a + (b + b)) := by rw [StarRing.add_assoc a b b]
    _ = (a + a) + (b + b) := (StarRing.add_assoc _ _ _).symm

theorem four_add [StarRing R] (a b : R) : four (a + b) = four a + four b := by
  unfold four
  rw [two_add, two_add]

/-- Four-element Hadamard-Parseval identity in any non-commutative *-ring R:
    |a+b+c+d|^2 + |a-b+c-d|^2 + |a+b-c-d|^2 + |a-b-c+d|^2
      = 4(|a|^2 + |b|^2 + |c|^2 + |d|^2). -/
theorem hadamard_parseval_4 [StarRing R] (a b c d : R) :
    (modSq ((a + b) + (c + d)) + modSq ((a + b) - (c + d))) +
    (modSq ((a - b) + (c - d)) + modSq ((a - b) - (c - d))) =
    four (modSq a + modSq b + (modSq c + modSq d)) := by
  rw [parallelogram_2 (a + b) (c + d), parallelogram_2 (a - b) (c - d)]
  change (two (modSq (a + b)) + two (modSq (c + d))) +
         (two (modSq (a - b)) + two (modSq (c - d))) = _
  have hr : ∀ x y z w : R, (x + y) + (z + w) = (x + z) + (y + w) := by
    intro x y z w
    calc (x + y) + (z + w) = x + (y + (z + w)) := StarRing.add_assoc _ _ _
      _ = x + ((y + z) + w) := by rw [← StarRing.add_assoc y z w]
      _ = x + ((z + y) + w) := by rw [StarRing.add_comm y z]
      _ = x + (z + (y + w)) := by rw [StarRing.add_assoc z y w]
      _ = (x + z) + (y + w) := (StarRing.add_assoc _ _ _).symm
  rw [hr, ← two_add, ← two_add, parallelogram_2 a b, parallelogram_2 c d]
  change two (two (modSq a) + two (modSq b)) + two (two (modSq c) + two (modSq d)) = _
  rw [two_add, two_add]
  change (four (modSq a) + four (modSq b)) + (four (modSq c) + four (modSq d)) = _
  rw [← four_add, ← four_add, ← four_add]

/-- Exact commutator expansion for doubled C_k = T_k + T_k* and S_k = T_k - T_k*. -/
theorem comm_add_left [StarRing R] (a b c : R) : comm (a + b) c = comm a c + comm b c := by
  unfold comm
  rw [StarRing.right_distrib, StarRing.left_distrib, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
  calc (a * c + b * c) + (-(c * a) + -(c * b))
      = a * c + (b * c + (-(c * a) + -(c * b))) := StarRing.add_assoc _ _ _
    _ = a * c + ((b * c + -(c * a)) + -(c * b)) := by rw [← StarRing.add_assoc (b * c)]
    _ = a * c + ((-(c * a) + b * c) + -(c * b)) := by rw [StarRing.add_comm (b * c)]
    _ = a * c + (-(c * a) + (b * c + -(c * b))) := by rw [StarRing.add_assoc (-(c * a))]
    _ = (a * c + -(c * a)) + (b * c + -(c * b)) := (StarRing.add_assoc _ _ _).symm

theorem comm_sub_left [StarRing R] (a b c : R) : comm (a - b) c = comm a c - comm b c := by
  unfold comm
  rw [sub_mul, mul_sub]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  calc (a * c + -(b * c)) + (-(c * a) + c * b)
      = a * c + (-(b * c) + (-(c * a) + c * b)) := StarRing.add_assoc _ _ _
    _ = a * c + ((-(b * c) + -(c * a)) + c * b) := by rw [← StarRing.add_assoc (-(b * c))]
    _ = a * c + ((-(c * a) + -(b * c)) + c * b) := by rw [StarRing.add_comm (-(b * c))]
    _ = a * c + (-(c * a) + (-(b * c) + c * b)) := by rw [StarRing.add_assoc (-(c * a))]
    _ = (a * c + -(c * a)) + (-(b * c) + c * b) := (StarRing.add_assoc _ _ _).symm

theorem comm_add_right [StarRing R] (a b c : R) : comm a (b + c) = comm a b + comm a c := by
  unfold comm
  rw [StarRing.left_distrib, StarRing.right_distrib, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
  calc (a * b + a * c) + (-(b * a) + -(c * a))
      = a * b + (a * c + (-(b * a) + -(c * a))) := StarRing.add_assoc _ _ _
    _ = a * b + ((a * c + -(b * a)) + -(c * a)) := by rw [← StarRing.add_assoc (a * c)]
    _ = a * b + ((-(b * a) + a * c) + -(c * a)) := by rw [StarRing.add_comm (a * c)]
    _ = a * b + (-(b * a) + (a * c + -(c * a))) := by rw [StarRing.add_assoc (-(b * a))]
    _ = (a * b + -(b * a)) + (a * c + -(c * a)) := (StarRing.add_assoc _ _ _).symm

theorem comm_sub_right [StarRing R] (a b c : R) : comm a (b - c) = comm a b - comm a c := by
  unfold comm
  rw [mul_sub, sub_mul]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  calc (a * b + -(a * c)) + (-(b * a) + c * a)
      = a * b + (-(a * c) + (-(b * a) + c * a)) := StarRing.add_assoc _ _ _
    _ = a * b + ((-(a * c) + -(b * a)) + c * a) := by rw [← StarRing.add_assoc (-(a * c))]
    _ = a * b + ((-(b * a) + -(a * c)) + c * a) := by rw [StarRing.add_comm (-(a * c))]
    _ = a * b + (-(b * a) + (-(a * c) + c * a)) := by rw [StarRing.add_assoc (-(b * a))]
    _ = (a * b + -(b * a)) + (-(a * c) + c * a) := (StarRing.add_assoc _ _ _).symm

/-- Theorem 2(a): Exact Z_2 x Z_2 Hadamard-Parseval Commutator Identity in any *-ring R.
    Writing C_k = T_k + T_k* (= 2 C_k^phys) and S_k = T_k - T_k* (= 2i S_k^phys):
      |[C_1, C_2]|^2 + |[C_1, S_2]|^2 + |[S_1, C_2]|^2 + |[S_1, S_2]|^2
        = 4 (|[T_1, T_2]|^2 + |[T_1, T_2*]|^2 + |[T_1*, T_2]|^2 + |[T_1*, T_2*]|^2).
    Dividing by 16 gives |[C_1^phys, C_2^phys]|^2 + |[C_1^phys, S_2^phys]|^2
      + |[S_1^phys, C_2^phys]|^2 + |[S_1^phys, S_2^phys]|^2
      = (1/4) sum |[T_1^±, T_2^±]|^2 <= eps^2 I. -/
theorem hadamard_parseval_commutators [StarRing R] (T1 T2 : R) :
    let C1 := T1 + star T1
    let C2 := T2 + star T2
    let S1 := T1 - star T1
    let S2 := T2 - star T2
    (modSq (comm C1 C2) + modSq (comm C1 S2)) +
    (modSq (comm S1 C2) + modSq (comm S1 S2)) =
    four (modSq (comm T1 T2) + modSq (comm (star T1) T2) +
          (modSq (comm T1 (star T2)) + modSq (comm (star T1) (star T2)))) := by
  dsimp only
  have hCC : comm (T1 + star T1) (T2 + star T2) =
      (comm T1 T2 + comm (star T1) T2) + (comm T1 (star T2) + comm (star T1) (star T2)) := by
    rw [comm_add_right, comm_add_left, comm_add_left]
  have hCS : comm (T1 + star T1) (T2 - star T2) =
      (comm T1 T2 + comm (star T1) T2) - (comm T1 (star T2) + comm (star T1) (star T2)) := by
    rw [comm_sub_right, comm_add_left, comm_add_left]
  have hSC : comm (T1 - star T1) (T2 + star T2) =
      (comm T1 T2 - comm (star T1) T2) + (comm T1 (star T2) - comm (star T1) (star T2)) := by
    rw [comm_add_right, comm_sub_left, comm_sub_left]
  have hSS : comm (T1 - star T1) (T2 - star T2) =
      (comm T1 T2 - comm (star T1) T2) - (comm T1 (star T2) - comm (star T1) (star T2)) := by
    rw [comm_sub_right, comm_sub_left, comm_sub_left]
  rw [hCC, hCS, hSC, hSS]
  exact hadamard_parseval_4 (comm T1 T2) (comm (star T1) T2)
                            (comm T1 (star T2)) (comm (star T1) (star T2))

/-- List sum, scalar Nat multiplication, sum of modSq, and pairwise |x_i - x_j|^2. -/
def listSum [StarRing R] : List R → R
  | [] => 0
  | x :: xs => x + listSum xs

def natScale [StarRing R] : Nat → R → R
  | 0, _ => 0
  | n + 1, x => x + natScale n x

def sumModSq [StarRing R] : List R → R
  | [] => 0
  | x :: xs => modSq x + sumModSq xs

def pairDiffOne [StarRing R] (a : R) : List R → R
  | [] => 0
  | b :: bs => modSq (a - b) + pairDiffOne a bs

def pairDiffModSq [StarRing R] : List R → R
  | [] => 0
  | x :: xs => pairDiffOne x xs + pairDiffModSq xs

theorem natScale_add [StarRing R] (n : Nat) (a b : R) :
    natScale n (a + b) = natScale n a + natScale n b := by
  induction n with
  | zero => exact (StarRing.zero_add 0).symm
  | succ k ih =>
    unfold natScale
    rw [ih]
    calc (a + b) + (natScale k a + natScale k b)
        = a + (b + (natScale k a + natScale k b)) := StarRing.add_assoc _ _ _
      _ = a + ((b + natScale k a) + natScale k b) := by rw [← StarRing.add_assoc b]
      _ = a + ((natScale k a + b) + natScale k b) := by rw [StarRing.add_comm b]
      _ = a + (natScale k a + (b + natScale k b)) := by rw [StarRing.add_assoc (natScale k a)]
      _ = (a + natScale k a) + (b + natScale k b) := (StarRing.add_assoc _ _ _).symm

theorem pairDiffOne_expand [StarRing R] (a : R) (xs : List R) :
    pairDiffOne a xs + (star a * listSum xs + star (listSum xs) * a) =
    natScale xs.length (modSq a) + sumModSq xs := by
  induction xs with
  | nil =>
    simp only [pairDiffOne, listSum, List.length, natScale, sumModSq, star]
    rw [StarRing.star_zero, mul_zero, zero_mul, StarRing.zero_add, StarRing.zero_add]
  | cons b bs ih =>
    simp only [pairDiffOne, listSum, List.length, natScale, sumModSq]
    have hstep : modSq (a - b) + (star a * b + star b * a) = modSq a + modSq b := by
      unfold modSq
      rw [star_sub, sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg]
      calc ((star a * a + -(star a * b)) + (-(star b * a) + star b * b)) + (star a * b + star b * a)
          = (star a * a + star b * b + (-(star a * b) + -(star b * a))) + (star a * b + star b * a) := by
              congr 1
              calc (star a * a + -(star a * b)) + (-(star b * a) + star b * b)
                  = star a * a + (-(star a * b) + (-(star b * a) + star b * b)) := StarRing.add_assoc _ _ _
                _ = star a * a + ((-(star a * b) + -(star b * a)) + star b * b) := by rw [← StarRing.add_assoc (-(star a * b))]
                _ = star a * a + (star b * b + (-(star a * b) + -(star b * a))) := by rw [StarRing.add_comm (-(star a * b) + -(star b * a))]
                _ = (star a * a + star b * b) + (-(star a * b) + -(star b * a)) := (StarRing.add_assoc _ _ _).symm
        _ = (star a * a + star b * b) + (-(star a * b + star b * a) + (star a * b + star b * a)) := by
              rw [← neg_add, StarRing.add_assoc]
        _ = (star a * a + star b * b) + 0 := by rw [neg_add_cancel]
        _ = star a * a + star b * b := add_zero _
    have hdist : star a * (b + listSum bs) + star (b + listSum bs) * a =
        (star a * b + star b * a) + (star a * listSum bs + star (listSum bs) * a) := by
      unfold star
      rw [StarRing.left_distrib, StarRing.star_add, StarRing.right_distrib]
      calc (StarRing.star a * b + StarRing.star a * listSum bs) +
           (StarRing.star b * a + StarRing.star (listSum bs) * a)
          = StarRing.star a * b + (StarRing.star a * listSum bs +
            (StarRing.star b * a + StarRing.star (listSum bs) * a)) := StarRing.add_assoc _ _ _
        _ = StarRing.star a * b + ((StarRing.star a * listSum bs + StarRing.star b * a) +
            StarRing.star (listSum bs) * a) := by rw [← StarRing.add_assoc (StarRing.star a * listSum bs)]
        _ = StarRing.star a * b + ((StarRing.star b * a + StarRing.star a * listSum bs) +
            StarRing.star (listSum bs) * a) := by rw [StarRing.add_comm (StarRing.star a * listSum bs)]
        _ = StarRing.star a * b + (StarRing.star b * a +
            (StarRing.star a * listSum bs + StarRing.star (listSum bs) * a)) := by rw [StarRing.add_assoc (StarRing.star b * a)]
        _ = (StarRing.star a * b + StarRing.star b * a) +
            (StarRing.star a * listSum bs + StarRing.star (listSum bs) * a) := (StarRing.add_assoc _ _ _).symm
    rw [hdist]
    calc (modSq (a - b) + pairDiffOne a bs) +
         ((star a * b + star b * a) + (star a * listSum bs + star (listSum bs) * a))
        = (modSq (a - b) + (star a * b + star b * a)) +
          (pairDiffOne a bs + (star a * listSum bs + star (listSum bs) * a)) := by
            calc (modSq (a - b) + pairDiffOne a bs) +
                 ((star a * b + star b * a) + (star a * listSum bs + star (listSum bs) * a))
                = modSq (a - b) + (pairDiffOne a bs + ((star a * b + star b * a) +
                  (star a * listSum bs + star (listSum bs) * a))) := StarRing.add_assoc _ _ _
              _ = modSq (a - b) + ((pairDiffOne a bs + (star a * b + star b * a)) +
                  (star a * listSum bs + star (listSum bs) * a)) := by rw [← StarRing.add_assoc (pairDiffOne a bs)]
              _ = modSq (a - b) + (((star a * b + star b * a) + pairDiffOne a bs) +
                  (star a * listSum bs + star (listSum bs) * a)) := by rw [StarRing.add_comm (pairDiffOne a bs)]
              _ = modSq (a - b) + ((star a * b + star b * a) + (pairDiffOne a bs +
                  (star a * listSum bs + star (listSum bs) * a))) := by rw [StarRing.add_assoc (star a * b + star b * a)]
              _ = (modSq (a - b) + (star a * b + star b * a)) +
                  (pairDiffOne a bs + (star a * listSum bs + star (listSum bs) * a)) := (StarRing.add_assoc _ _ _).symm
      _ = (modSq a + modSq b) + (natScale bs.length (modSq a) + sumModSq bs) := by rw [hstep, ih]
      _ = (modSq a + natScale bs.length (modSq a)) + (modSq b + sumModSq bs) := by
            calc (modSq a + modSq b) + (natScale bs.length (modSq a) + sumModSq bs)
                = modSq a + (modSq b + (natScale bs.length (modSq a) + sumModSq bs)) := StarRing.add_assoc _ _ _
              _ = modSq a + ((modSq b + natScale bs.length (modSq a)) + sumModSq bs) := by rw [← StarRing.add_assoc (modSq b)]
              _ = modSq a + ((natScale bs.length (modSq a) + modSq b) + sumModSq bs) := by rw [StarRing.add_comm (modSq b)]
              _ = modSq a + (natScale bs.length (modSq a) + (modSq b + sumModSq bs)) := by rw [StarRing.add_assoc (natScale bs.length (modSq a))]
              _ = (modSq a + natScale bs.length (modSq a)) + (modSq b + sumModSq bs) := (StarRing.add_assoc _ _ _).symm

/-- Theorem 2(b) Part 1: Exact Non-Commutative Operator-Convexity Identity for arbitrary List R:
    |sum_i B_i|^2 + sum_{i < j} |B_i - B_j|^2 = n * sum_i |B_i|^2. -/
theorem operator_convexity_list [StarRing R] (xs : List R) :
    modSq (listSum xs) + pairDiffModSq xs = natScale xs.length (sumModSq xs) := by
  induction xs with
  | nil =>
    simp only [listSum, pairDiffModSq, List.length, natScale, modSq, star]
    rw [StarRing.star_zero, mul_zero, StarRing.zero_add]
  | cons a bs ih =>
    simp only [listSum, pairDiffModSq, List.length, natScale, sumModSq]
    rw [natScale_add]
    have hms : modSq (a + listSum bs) =
        modSq a + (star a * listSum bs + star (listSum bs) * a) + modSq (listSum bs) := by
      unfold modSq star
      rw [StarRing.star_add, StarRing.right_distrib, StarRing.left_distrib, StarRing.left_distrib]
      calc (StarRing.star a * a + StarRing.star a * listSum bs) +
           (StarRing.star (listSum bs) * a + StarRing.star (listSum bs) * listSum bs)
          = StarRing.star a * a + (StarRing.star a * listSum bs +
            (StarRing.star (listSum bs) * a + StarRing.star (listSum bs) * listSum bs)) := StarRing.add_assoc _ _ _
        _ = StarRing.star a * a + ((StarRing.star a * listSum bs + StarRing.star (listSum bs) * a) +
            StarRing.star (listSum bs) * listSum bs) := by rw [← StarRing.add_assoc (StarRing.star a * listSum bs)]
        _ = (StarRing.star a * a + (StarRing.star a * listSum bs + StarRing.star (listSum bs) * a)) +
            StarRing.star (listSum bs) * listSum bs := (StarRing.add_assoc _ _ _).symm
    rw [hms]
    calc (modSq a + (star a * listSum bs + star (listSum bs) * a) + modSq (listSum bs)) +
         (pairDiffOne a bs + pairDiffModSq bs)
        = (modSq a + (pairDiffOne a bs + (star a * listSum bs + star (listSum bs) * a))) +
          (modSq (listSum bs) + pairDiffModSq bs) := by
            let u := modSq a
            let v := star a * listSum bs + star (listSum bs) * a
            let w := modSq (listSum bs)
            let p := pairDiffOne a bs
            let q := pairDiffModSq bs
            change ((u + v) + w) + (p + q) = (u + (p + v)) + (w + q)
            calc ((u + v) + w) + (p + q)
                = (u + v) + (w + (p + q)) := StarRing.add_assoc _ _ _
              _ = (u + v) + ((w + p) + q) := by rw [← StarRing.add_assoc w p q]
              _ = (u + v) + ((p + w) + q) := by rw [StarRing.add_comm w p]
              _ = (u + v) + (p + (w + q)) := by rw [StarRing.add_assoc p w q]
              _ = ((u + v) + p) + (w + q) := (StarRing.add_assoc _ _ _).symm
              _ = (u + (v + p)) + (w + q) := by rw [StarRing.add_assoc u v p]
              _ = (u + (p + v)) + (w + q) := by rw [StarRing.add_comm v p]
      _ = (modSq a + (natScale bs.length (modSq a) + sumModSq bs)) + natScale bs.length (sumModSq bs) := by
            rw [pairDiffOne_expand, ih]
      _ = (modSq a + sumModSq bs) + (natScale bs.length (modSq a) + natScale bs.length (sumModSq bs)) := by
            let u := modSq a
            let n1 := natScale bs.length (modSq a)
            let s := sumModSq bs
            let n2 := natScale bs.length (sumModSq bs)
            change (u + (n1 + s)) + n2 = (u + s) + (n1 + n2)
            calc (u + (n1 + s)) + n2
                = (u + (s + n1)) + n2 := by rw [StarRing.add_comm n1 s]
              _ = ((u + s) + n1) + n2 := by rw [← StarRing.add_assoc u s n1]
              _ = (u + s) + (n1 + n2) := StarRing.add_assoc _ _ _

/-- Product of a list of operators in a non-commutative *-ring. -/
def listProd [StarRing R] : List R → R
  | [] => 1
  | c :: cs => c * listProd cs

/-- Telescoping sum of W_k* (1 - C_k* C_k) W_k for W_k = prod_{j > k} C_j. -/
def telescopingSum [StarRing R] : List R → R
  | [] => 0
  | c :: cs =>
    let w := listProd cs
    star w * (1 - star c * c) * w + telescopingSum cs

/-- Theorem 2(b) Part 2: Exact Non-Commutative Telescoping Sum-of-Squares Identity
    for ANY finite list of operators C_1, ..., C_d in ANY *-ring R:
      (listProd cs)* * (listProd cs) + telescopingSum cs = 1. -/
theorem telescoping_sos_list [StarRing R] (cs : List R) :
    modSq (listProd cs) + telescopingSum cs = 1 := by
  induction cs with
  | nil =>
    unfold listProd telescopingSum modSq star
    rw [StarRing.star_one, StarRing.one_mul, add_zero]
  | cons c bs ih =>
    unfold listProd telescopingSum modSq
    let w := listProd bs
    change star (c * w) * (c * w) + (star w * (1 - star c * c) * w + telescopingSum bs) = 1
    have hmul : star (c * w) * (c * w) = star w * (star c * c) * w := by
      unfold star
      rw [StarRing.star_mul, StarRing.mul_assoc, StarRing.mul_assoc, ← StarRing.mul_assoc (StarRing.star c)]
    have hstep : star w * (star c * c) * w + star w * (1 - star c * c) * w = star w * w := by
      rw [← StarRing.right_distrib, ← StarRing.left_distrib, sub_eq_add_neg,
          StarRing.add_comm 1 (-(star c * c)), ← StarRing.add_assoc,
          StarRing.add_neg_cancel, StarRing.zero_add, StarRing.mul_one]
    rw [hmul, ← StarRing.add_assoc, hstep]
    exact ih

/-- Theorem 5(a): Exact Hermitian-Part Cross-Term Cancellation for Combes-Thomas Tilt.
    For ANY operators A, De, Do in ANY *-ring R:
      (A + De - Do)* (A + De + Do) + (A + De + Do)* (A + De - Do)
        = 2 (|A + De|^2 - |Do|^2). -/
theorem combes_thomas_hermitian_cancellation [StarRing R] (A De Do : R) :
    let B := A + De
    star (B - Do) * (B + Do) + star (B + Do) * (B - Do) =
    two (modSq B - modSq Do) := by
  dsimp only
  generalize A + De = B
  have h1 : star (B - Do) * (B + Do) =
      (modSq B - modSq Do) + (star B * Do - star Do * B) := by
    unfold modSq
    rw [star_sub, sub_mul, StarRing.left_distrib, StarRing.left_distrib]
    simp only [sub_eq_add_neg, neg_add]
    calc (star B * B + star B * Do) + (-(star Do * B) + -(star Do * Do))
        = star B * B + (star B * Do + (-(star Do * B) + -(star Do * Do))) := StarRing.add_assoc _ _ _
      _ = star B * B + (star B * Do + (-(star Do * Do) + -(star Do * B))) := by rw [StarRing.add_comm (-(star Do * B))]
      _ = star B * B + ((star B * Do + -(star Do * Do)) + -(star Do * B)) := by rw [← StarRing.add_assoc (star B * Do)]
      _ = star B * B + ((-(star Do * Do) + star B * Do) + -(star Do * B)) := by rw [StarRing.add_comm (star B * Do)]
      _ = star B * B + (-(star Do * Do) + (star B * Do + -(star Do * B))) := by rw [StarRing.add_assoc (-(star Do * Do))]
      _ = (star B * B + -(star Do * Do)) + (star B * Do + -(star Do * B)) := (StarRing.add_assoc _ _ _).symm
  have h2 : star (B + Do) * (B - Do) =
      (modSq B - modSq Do) + -(star B * Do - star Do * B) := by
    unfold modSq
    have hs : star (B + Do) = star B + star Do := StarRing.star_add B Do
    rw [hs, StarRing.right_distrib, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc (star B * B + -(star B * Do)) + (star Do * B + -(star Do * Do))
        = star B * B + (-(star B * Do) + (star Do * B + -(star Do * Do))) := StarRing.add_assoc _ _ _
      _ = star B * B + (-(star B * Do) + (-(star Do * Do) + star Do * B)) := by rw [StarRing.add_comm (star Do * B)]
      _ = star B * B + ((-(star B * Do) + -(star Do * Do)) + star Do * B) := by rw [← StarRing.add_assoc (-(star B * Do))]
      _ = star B * B + ((-(star Do * Do) + -(star B * Do)) + star Do * B) := by rw [StarRing.add_comm (-(star B * Do))]
      _ = star B * B + (-(star Do * Do) + (-(star B * Do) + star Do * B)) := by rw [StarRing.add_assoc (-(star Do * Do))]
      _ = (star B * B + -(star Do * Do)) + (-(star B * Do) + star Do * B) := (StarRing.add_assoc _ _ _).symm
  rw [h1, h2]
  unfold two
  let X := modSq B - modSq Do
  let Y := star B * Do - star Do * B
  change (X + Y) + (X + -Y) = X + X
  calc (X + Y) + (X + -Y) = (X + Y) + (-Y + X) := by rw [StarRing.add_comm X (-Y)]
    _ = X + X := add_cancel_middle X Y X

end StaggeredOverlap15
