/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.SumOfSquaresCertificate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A quadratic certificate for the repeated-squaring equations

Index the pairs of variables from zero. The coefficient of $y_i$ in the $i$th square root
is $-2^{2^i}$. Squaring its magnitude gives the coefficient needed for the next link;
only the initial linear term survives the sum over the chain.

## References

* [R. O'Donnell, *SOS Is Not Obviously Automatizable, Even Approximately*
  (§2, pp. 59:3–4)][odonnell2017sos] (not read; unverified).
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace MathlibExt.Logic.SumOfSquaresCertificateWanted.RepeatedSquaring

/-- **Repeated-squaring weights.** With indices starting at zero, $c_i=2^{2^i}$. -/
def weight (i : ℕ) : ℕ := 2 ^ 2 ^ i

private theorem weight_succ (i : ℕ) : weight (i + 1) = weight i ^ 2 := by
  simp only [weight, pow_succ 2 i, pow_mul]

private theorem telescope {R : Type*} [CommRing R] (k : ℕ) (y : Fin (k + 1) → R) :
    (∑ i : Fin (k + 1), (weight i : R) * y i) =
      2 * y 0 + ∑ i : Fin k, (weight i : R) ^ 2 * y i.succ := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, weight_succ, Nat.cast_pow]
  rfl

/-- **The repeated-squaring identity.** For $n=k+1$, the squares $(x_i-c_i y_i)^2$,
corrected by the Boolean and coupling equations and by the $k$ chain links and terminal
square, sum to $\sum_i x_i-2y_0$. The identity holds over any commutative ring, in
particular for the indeterminates of the integer and real polynomial rings.

Source: [R. O'Donnell, *SOS Is Not Obviously Automatizable, Even Approximately*
(§2, pp. 59:3–4)][odonnell2017sos] (not read; unverified). -/
theorem identity {R : Type*} [CommRing R] (k : ℕ) (x y : Fin (k + 1) → R) :
    (∑ i, x i) - 2 * y 0 =
      (∑ i, (x i - (weight i : R) * y i) ^ 2) - (∑ i, (x i ^ 2 - x i)) +
      (∑ i : Fin (k + 1), (weight i : R) * (2 * x i * y i - y i)) -
      (∑ i : Fin k, (weight i.succ : R) * (y i.castSucc ^ 2 - y i.succ)) -
      (weight (Fin.last k) : R) ^ 2 * y (Fin.last k) ^ 2 := by
  have hrow (i : Fin (k + 1)) :
      (x i - (weight i : R) * y i) ^ 2 - (x i ^ 2 - x i) +
        (weight i : R) * (2 * x i * y i - y i) =
        x i - (weight i : R) * y i + (weight i : R) ^ 2 * y i ^ 2 := by ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hrow i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [telescope k y, Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ (weight i : R) ^ 2 * y i ^ 2)]
    at hsum
  simp only [Fin.val_succ, Fin.val_castSucc, weight_succ, Nat.cast_pow, mul_sub,
    Finset.sum_sub_distrib] at hsum ⊢
  linear_combination -hsum

local notation "Poly" n => MvPolynomial (Fin (n + n)) ℝ

/-- **First block of indeterminates.** For $0\le i<n$, $x_i=X_i$ among $2n$ variables. -/
noncomputable abbrev x {n : ℕ} (i : Fin n) : Poly n := X (i.castAdd n)

/-- **Second block of indeterminates.** For $0\le i<n$, $y_i=X_{n+i}$. -/
noncomputable abbrev y {n : ℕ} (i : Fin n) : Poly n := X (i.natAdd n)

/-- **Integral square roots.** The $i$th polynomial before squaring is
$h_i=X_i-c_iX_{n+i}\in\mathbb Z[X_0,\ldots,X_{2n-1}]$. -/
noncomputable def integerRoot {n : ℕ} (i : Fin n) : MvPolynomial (Fin (n + n)) ℤ :=
  X (i.castAdd n) - C (weight i : ℤ) * X (i.natAdd n)

private theorem realRoot {n : ℕ} (i : Fin n) :
    MvPolynomial.map (Int.castRingHom ℝ) (integerRoot i) = x i - (weight i : Poly n) * y i := by
  simp [integerRoot, x, y]

/-- **Equation multipliers.** The three blocks of integer coefficients are
$(-1)_i$, $(c_i)_i$ and $(-c_i^2)_i$, with $0\le i<n$ in each block. -/
def multiplier (n : ℕ) : Fin (n + (n + n)) → ℤ :=
  Fin.append (fun _ ↦ -1) (Fin.append (fun i ↦ (weight i : ℤ)) (fun i ↦ -(weight i : ℤ) ^ 2))

/-- **Repeated-squaring equations.** Set $n=k+1$. The three blocks of (K) have left sides
$x_i^2-x_i$, $2x_i y_i-y_i$ and $y_i^2-y_{i+1}$, with $y_{n-1}^2$ in the last slot
of the third block. All right sides are zero. -/
noncomputable def equations (k : ℕ) : Fin (k.succ + (k.succ + k.succ)) → Poly k.succ :=
  Fin.append (fun i ↦ x i ^ 2 - x i) (Fin.append (fun i ↦ 2 * x i * y i - y i)
    (Fin.snoc (fun i : Fin k ↦ y i.castSucc ^ 2 - y i.succ) (y (Fin.last k) ^ 2)))

/-- **Objective of the example.** For $n=k+1$ set $p_n=\sum_{i=0}^{n-1} x_i-2y_0$. -/
noncomputable def objective (k : ℕ) : Poly k.succ :=
  (∑ i : Fin k.succ, x i) - 2 * y (0 : Fin k.succ)

private theorem appendProducts {R : Type*} [CommRing R] {a b : ℕ}
    (u : Fin a → ℤ) (v : Fin b → ℤ) (p : Fin a → R) (q : Fin b → R) :
    (∑ j, ((Fin.append u v j : ℤ) : R) * Fin.append p q j) =
      (∑ i, (u i : R) * p i) + ∑ i, (v i : R) * q i := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **Integral witness for the polynomial identity.** In the real polynomial ring,
$p_n=\sum_i h_i^2+\sum_j\lambda_j P_j$, where the square roots $h_i$ are mapped
coefficientwise from the integers and the $\lambda_j$ are the integer equation multipliers.
There is no contribution from the inequalities. -/
theorem decomposition (k : ℕ) : objective k =
    (∑ i : Fin k.succ, MvPolynomial.map (Int.castRingHom ℝ) (integerRoot i) ^ 2) +
    ∑ j, (multiplier k.succ j : Poly k.succ) * equations k j := by
  simp only [realRoot]
  rw [objective, identity k x y, multiplier, equations, appendProducts, appendProducts,
    Fin.sum_univ_castSucc (fun j : Fin k.succ ↦ ((-(weight j : ℤ) ^ 2 : ℤ) : Poly k.succ) * _)]
  simp only [Int.cast_neg, Int.cast_one, one_mul, Finset.sum_neg_distrib, Int.cast_natCast,
    Int.cast_pow, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_succ, weight_succ,
    Nat.cast_pow, neg_mul]
  ring

private theorem scaleDegree {σ : Type*} (a : ℝ) (p : MvPolynomial σ ℝ) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  simpa only [totalDegree_C, zero_add] using totalDegree_mul (C a) p

private theorem squareDegree {n : ℕ} (i : Fin n) :
    ((x i - (weight i : Poly n) * y i) ^ 2).totalDegree ≤ 2 := by
  have hscale : ((weight i : Poly n) * y i).totalDegree ≤ 1 := by
    simpa only [map_natCast, y, totalDegree_X] using scaleDegree (weight i) (y i)
  have hroot := totalDegree_sub (x i) ((weight i : Poly n) * y i)
  have hsquare := totalDegree_pow (x i - (weight i : Poly n) * y i) 2
  have hx : (x i).totalDegree = 1 := totalDegree_X _
  rw [hx] at hroot
  omega

private theorem equationDegree (k : ℕ) (j : Fin (k.succ + (k.succ + k.succ))) :
    (equations k j).totalDegree ≤ 2 := by
  unfold equations
  refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)) j
  · rw [Fin.append_left]
    exact (totalDegree_sub _ _).trans (by simp [x, totalDegree_X_pow])
  · rw [Fin.append_right, Fin.append_left]
    have ht : ((2 : Poly k.succ) * x i).totalDegree ≤ 1 := by
      simpa only [map_ofNat, x, totalDegree_X] using scaleDegree 2 (x i)
    have hxy := totalDegree_mul (2 * x i) (y i)
    have hsub := totalDegree_sub (2 * x i * y i) (y i)
    have hy : (y i).totalDegree = 1 := totalDegree_X _
    rw [hy] at hxy hsub
    omega
  · rw [Fin.append_right, Fin.append_right]
    cases i using Fin.lastCases with
    | last => simp [y, totalDegree_X_pow]
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact (totalDegree_sub _ _).trans (by simp [y, totalDegree_X_pow])

private theorem certify (k : ℕ) {a : ℕ} (h : Fin a → Poly k.succ) (r : Poly k.succ)
    (Q : Fin (k.succ + k.succ) → Poly k.succ)
    (hid : r = (∑ i, h i ^ 2) + ∑ j, (multiplier k.succ j : Poly k.succ) * equations k j)
    (hdeg : ∀ i, (h i ^ 2).totalDegree ≤ 2) :
    (sum_of_squares_certificate _ _ _ (equations k) Q).1 2 r := by
  apply ((sum_of_squares_certificate _ _ _ (equations k) Q).2 2 r).mpr
  refine ⟨a, h, fun _ ↦ 0, fun _ i ↦ i.elim0, fun j ↦ (multiplier k.succ j : Poly k.succ),
    by simpa using hid, fun i _ ↦ hdeg i, fun _ i ↦ i.elim0, ?_⟩
  intro j _
  apply le_trans _ (equationDegree k j)
  simpa only [map_intCast] using scaleDegree (multiplier k.succ j) (equations k j)

/-- **Quadratic certificate without box terms.** For $n=k+1$, the equations (K) certify
$p_n\ge 0$ in degree two. Every inequality multiplier is the empty sum of squares, so the
proof applies to arbitrary $Q_j$, in particular the standard boxes $Q_j=1-X_j^2$.

Source: [R. O'Donnell, *SOS Is Not Obviously Automatizable, Even Approximately*
(§2, pp. 59:3–4)][odonnell2017sos] (not read; unverified). -/
theorem degreeTwo (k : ℕ) (Q : Fin (k.succ + k.succ) → Poly k.succ := fun j ↦ 1 - X j ^ 2) :
    (sum_of_squares_certificate _ _ _ (equations k) Q).1 2 (objective k) :=
  certify k _ _ Q (decomposition k) fun i ↦ by simpa only [realRoot] using squareDegree i

/-- **Shifted quadratic certificate.** Appending the constant square $(1/10)^2$ proves
$p_n+1/100\ge 0$ in degree two. As before, none of the box inequalities is used.

Source: [R. O'Donnell, *SOS Is Not Obviously Automatizable, Even Approximately*
(§2, pp. 59:3–4)][odonnell2017sos] (not read; unverified). -/
theorem shiftedDegreeTwo (k : ℕ) (Q : Fin (k.succ + k.succ) → Poly k.succ := fun j ↦ 1 - X j ^ 2) :
    (sum_of_squares_certificate _ _ _ (equations k) Q).1 2 (objective k + C (1 / 100 : ℝ)) := by
  let roots : Fin k.succ → Poly k.succ := fun i ↦ x i - (weight i : Poly k.succ) * y i
  apply certify k (Fin.cons (C (1 / 10 : ℝ)) roots) _ Q
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, ← map_pow]
    norm_num
    rw [decomposition]
    simp only [roots, realRoot]
    ring
  · refine Fin.cases ?_ (fun i ↦ ?_)
    · simp [← map_pow]
    · simpa only [Fin.cons_succ, roots] using squareDegree i

/-- **Coefficient length of the displayed certificate.** Charge $b(z)=1+\operatorname{size}(|z|)$
for a signed integer, and sum $b$ over every nonzero coefficient of every $h_i$ and each
integer multiplier $\lambda_j$, with repetitions. The instance itself is also charged:
for $n=k+1$, the objective costs $2n+3$ bits, the three equation blocks cost $4n$, $5n$
and $4n-2$, and the $2n$ box polynomials cost $8n$. Thus the input contributes $23n+1$.
Empty box multipliers have no coefficients. This counts coefficients, not monomial indices. -/
noncomputable def coefficientBits (k : ℕ) : ℕ :=
  (∑ i : Fin k.succ, ∑ d ∈ (integerRoot i).support, (((integerRoot i).coeff d).natAbs.size + 1)) +
    (∑ j, ((multiplier k.succ j).natAbs.size + 1)) + (23 * k.succ + 1)

private theorem rootBits {n : ℕ} (i : Fin n) :
    (∑ d ∈ (integerRoot i).support, (((integerRoot i).coeff d).natAbs.size + 1)) =
      2 ^ i.val + 4 := by
  classical
  let u := Finsupp.single (i.castAdd n) (1 : ℕ)
  let v := Finsupp.single (i.natAdd n) (1 : ℕ)
  have hvars : i.natAdd n ≠ i.castAdd n := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hh
    omega
  have huv : u ≠ v := by
    intro h
    have hh := congrArg (fun f : Fin (n + n) →₀ ℕ ↦ f (i.castAdd n)) h
    simp only [u, v, Finsupp.single_apply, ite_eq_right hvars, ↓reduceIte, Nat.one_ne_zero] at hh
  have hcoef (d : Fin (n + n) →₀ ℕ) : (integerRoot i).coeff d =
      (if u = d then 1 else 0) - (weight i : ℤ) * (if v = d then 1 else 0) := by
    simp only [integerRoot, coeff_sub, coeff_C_mul, coeff_X, u, v]
  have hw : (weight i : ℤ) ≠ 0 := by simp [weight]
  have hsupp : (integerRoot i).support = {u, v} := by
    ext d
    rw [mem_support_iff, hcoef]
    by_cases hu : u = d <;> by_cases hv : v = d <;> simp_all [eq_comm]
  rw [hsupp]
  simp [huv, huv.symm, hcoef, weight, Nat.size_pow]
  omega

private theorem appendBits {a b : ℕ} (p : Fin a → ℤ) (q : Fin b → ℤ) :
    (∑ j, ((Fin.append p q j).natAbs.size + 1)) =
      (∑ i, ((p i).natAbs.size + 1)) + ∑ i, ((q i).natAbs.size + 1) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **Explicit binary length bound.** For $n=k+1$, the signed binary lengths of the integer
coefficients of the given certificate, including the instance, sum to at most $37\cdot 2^n$.
Adding the rational square costs only the signed numerators and positive denominators of
$1/10$ and $1/100$, giving a total of at most $52\cdot 2^n$. These constants are derived here.

Source: [R. O'Donnell, *SOS Is Not Obviously Automatizable, Even Approximately*
(§2, pp. 59:3–4)][odonnell2017sos] (not read; unverified). -/
theorem coefficientBits_le (k : ℕ) : coefficientBits k ≤ 37 * 2 ^ k.succ ∧
    coefficientBits k + (1 + (1 / 10 : ℚ).num.natAbs.size + (1 / 10 : ℚ).den.size) +
      (1 + (1 / 100 : ℚ).num.natAbs.size + (1 / 100 : ℚ).den.size) ≤ 52 * 2 ^ k.succ := by
  have hgeom : (∑ i : Fin k.succ, 2 ^ i.val) + 1 = 2 ^ k.succ := by
    simpa [Fin.sum_univ_eq_sum_range] using geom_sum_mul_add (1 : ℕ) k.succ
  have hlen : k.succ ≤ 2 ^ k.succ := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hsq (i : Fin k.succ) : ((-(weight i : ℤ) ^ 2).natAbs.size + 1) = 2 * 2 ^ i.val + 2 := by
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast, ← weight_succ, weight, Nat.size_pow,
      pow_succ, Nat.mul_comm (2 ^ i.val) 2]
  simp only [coefficientBits, rootBits, multiplier, appendBits]
  simp only [hsq]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_natCast, weight, Nat.size_pow,
    Nat.size_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]
  have htenth : 1 + (1 / 10 : ℚ).num.natAbs.size + (1 / 10 : ℚ).den.size = 6 := by decide +kernel
  have hhundredth : 1 + (1 / 100 : ℚ).num.natAbs.size + (1 / 100 : ℚ).den.size = 9 := by
    decide +kernel
  rw [htenth, hhundredth]
  constructor <;> omega

-- The exported equation lemmas describe the same formulas as their definitions.
attribute [inherit_doc weight] weight.eq_1
attribute [inherit_doc integerRoot] integerRoot.eq_1
attribute [inherit_doc multiplier] multiplier.eq_1
attribute [inherit_doc equations] equations.eq_1
attribute [inherit_doc objective] objective.eq_1
attribute [inherit_doc coefficientBits] coefficientBits.eq_1

end MathlibExt.Logic.SumOfSquaresCertificateWanted.RepeatedSquaring
