/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.Polynomial.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Error of Hermite interpolation

The Hermite interpolant in Lagrange form, its existence and uniqueness as the
degree-bounded polynomial matching a function in value and first derivative at
distinct nodes, and its error formula: the error at `x` is the product of the
squared differences from the nodes, multiplied by an interior derivative divided
by a factorial. For `x` not a node, a multiple of the squared nodal polynomial
is chosen so that `g = f - (q + c * W)` vanishes at `x` as well as doubly at
the nodes; Rolle's theorem between the `n + 2` consecutive zeros, together with
the `n + 1` vanishing derivatives at the nodes, gives `2 * n + 2` zeros of `g'`,
and repeated applications of Rolle's theorem then select the interior point.
The case where `x` is a node is immediate.

## References

* D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
  Mathematics, University of Maryland, version of 4 January 2021, Section 3.9.2,
  the Lagrange form (3.50), and Theorem 3.20 with its proof.
  <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
-/

@[expose] public section

open scoped Polynomial

namespace Lagrange

/-- **Derivative of a Lagrange basis polynomial.** For real nodes `y` and an index `k`, the value
at `t` of the polynomial derivative of the `k`-th Lagrange basis polynomial for these nodes. At
`t = y k` this is `ℓₖ'(y k)` in the Hermite-Lagrange formula. -/
noncomputable def evalBasisDeriv {m : ℕ} (y : Fin m → ℝ) (k : Fin m) (t : ℝ) : ℝ :=
  Polynomial.eval t (Polynomial.derivative (Lagrange.basis Finset.univ y k))

end Lagrange

namespace MathlibExt.Analysis.Numerical

/-- **Hermite interpolant in Lagrange form.** For nodes `y`, a function `f`, derivative values `fp`
at the nodes, and a point `t`, the value
`∑ i, f (y i) * (1 + 2 * ℓᵢ'(y i) * (y i - t)) * ℓᵢ(t)^2 + ∑ i, fp i * (t - y i) * ℓᵢ(t)^2`, where
`ℓᵢ = Lagrange.evalBasis y i`. Levy, *Introduction to Numerical Analysis* (4 January 2021), §3.9.2,
equation (3.50), gives this formula for pairwise distinct nodes with first-derivative data. -/
noncomputable def evalHermiteInterpolant {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (fp : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (∑ i, f (y i) * (1 + 2 * Lagrange.evalBasisDeriv y i (y i) * (y i - t)) *
    (Lagrange.evalBasis y i t) ^ 2)
  + (∑ i, fp i * (t - y i) * (Lagrange.evalBasis y i t) ^ 2)

open scoped Topology ContDiff
open Set Polynomial

/-! ## The Hermite interpolating polynomial -/

/-- Value-matching summand of the Hermite interpolant: `C (f (y i))` times the linear factor
`1 + 2 * ℓᵢ'(y i) * (y i - X)` times the squared `i`-th Lagrange basis polynomial. -/
private noncomputable def hermiteValTerm {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (i : Fin (n + 1)) : ℝ[X] :=
  C (f (y i)) * (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)) *
    (Lagrange.basis Finset.univ y i) ^ 2

/-- Derivative-matching summand of the Hermite interpolant: `C (fp i)` times `(X - C (y i))`
times the squared `i`-th Lagrange basis polynomial. -/
private noncomputable def hermiteDerivTerm {n : ℕ} (y : Fin (n + 1) → ℝ)
    (fp : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ[X] :=
  C (fp i) * (X - C (y i)) * (Lagrange.basis Finset.univ y i) ^ 2

/-- The Hermite interpolating polynomial: the sum of the value-matching terms plus the sum of
the derivative-matching terms. Its evaluations are `evalHermiteInterpolant`. -/
private noncomputable def hermitePoly {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (fp : Fin (n + 1) → ℝ) : ℝ[X] :=
  (∑ i, hermiteValTerm y f i) + (∑ i, hermiteDerivTerm y fp i)

/-- A Lagrange basis polynomial evaluates to `1` at its own node. -/
private theorem basis_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ) (hy : Function.Injective y)
    (j : Fin (n + 1)) : (Lagrange.basis Finset.univ y j).eval (y j) = 1 :=
  Lagrange.evalBasis_self y hy j

/-- A Lagrange basis polynomial evaluates to `0` at the other nodes. -/
private theorem basis_eval_ne {n : ℕ} (y : Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    (h : i ≠ j) : (Lagrange.basis Finset.univ y i).eval (y j) = 0 :=
  Lagrange.evalBasis_of_ne y h

/-- A Lagrange basis polynomial over `n + 1` nodes has degree at most `n`. The nodes need not be
distinct: each of the `n` factors has degree at most one, and a repeated node only makes a factor
zero. -/
private theorem basis_natDegree_le {n : ℕ} (y : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : (Lagrange.basis Finset.univ y i).natDegree ≤ n := by
  classical
  unfold Lagrange.basis
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (y i) (y j)).natDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold Lagrange.basisDivisor
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
    _ = n := by simp [Finset.card_erase_of_mem]

/-- A value-matching summand vanishes at the other nodes. -/
private theorem valTerm_eval_ne {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (i j : Fin (n + 1)) (h : i ≠ j) : (hermiteValTerm y f i).eval (y j) = 0 := by
  simp [hermiteValTerm, eval_mul, eval_pow, eval_C, basis_eval_ne y i j h]

/-- A value-matching summand takes the function value at its own node. -/
private theorem valTerm_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ) (hy : Function.Injective y)
    (f : ℝ → ℝ) (j : Fin (n + 1)) : (hermiteValTerm y f j).eval (y j) = f (y j) := by
  simp [hermiteValTerm, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_sub, eval_X,
    basis_eval_self y hy j]

/-- A derivative-matching summand vanishes at the other nodes. -/
private theorem derivTerm_eval_ne {n : ℕ} (y : Fin (n + 1) → ℝ) (fp : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (h : i ≠ j) : (hermiteDerivTerm y fp i).eval (y j) = 0 := by
  simp [hermiteDerivTerm, eval_mul, eval_pow, eval_C, basis_eval_ne y i j h]

/-- A derivative-matching summand vanishes at its own node. -/
private theorem derivTerm_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ)
    (fp : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (hermiteDerivTerm y fp j).eval (y j) = 0 := by
  simp [hermiteDerivTerm, eval_mul, eval_pow, eval_sub, eval_X, eval_C]

/-- The interpolating polynomial matches the function value at each node. -/
private theorem hermitePoly_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ)
    (hy : Function.Injective y) (f : ℝ → ℝ) (fp : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (hermitePoly y f fp).eval (y j) = f (y j) := by
  classical
  simp only [hermitePoly, eval_add, eval_finsetSum]
  rw [Finset.sum_eq_single j (fun i _ hij => valTerm_eval_ne y f i j hij)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [Finset.sum_eq_single j (fun i _ hij => derivTerm_eval_ne y fp i j hij)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [valTerm_eval_self y hy f j, derivTerm_eval_self y fp j, add_zero]

/-- Evaluation of the derivative of the linear factor of a value-matching summand. -/
private theorem hermiteA_deriv_eval {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (t : ℝ) :
    (derivative (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X))).eval t =
      -(2 * Lagrange.evalBasisDeriv y i (y i)) := by
  simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_sub,
    derivative_X, eval_add, eval_zero, eval_mul, eval_C, eval_sub, eval_one]
  ring

/-- Evaluation of the linear factor of a derivative-matching summand. -/
private theorem hermiteB_eval {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) :
    (X - C (y i)).eval t = t - y i := by
  simp only [eval_sub, eval_X, eval_C]

/-- Evaluation of the derivative of the linear factor of a derivative-matching summand. -/
private theorem hermiteB_deriv_eval {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (t : ℝ) : (derivative (X - C (y i))).eval t = 1 := by
  simp only [derivative_sub, derivative_X, derivative_C, eval_one, sub_zero]

/-- The derivative of a value-matching summand vanishes at the other nodes, since the squared
basis factor and its derivative both vanish there. -/
private theorem valTerm_deriv_eval_ne {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (i j : Fin (n + 1)) (h : i ≠ j) :
    (derivative (hermiteValTerm y f i)).eval (y j) = 0 := by
  have hL : (Lagrange.basis Finset.univ y i).eval (y j) = 0 := basis_eval_ne y i j h
  simp [hermiteValTerm, derivative_mul, derivative_C, derivative_pow, eval_add,
    eval_mul, eval_C, eval_pow, hL]

/-- The derivative of a value-matching summand vanishes at its own node: the two product-rule
terms cancel. The nodes need not be distinct: the basis value `e` at its own node is a product of
factors `(y j - y k)⁻¹ * (y j - y k) ∈ {0, 1}`, so `e ^ 2 = e`, which is all the cancellation
needs. -/
private theorem valTerm_deriv_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (j : Fin (n + 1)) :
    (derivative (hermiteValTerm y f j)).eval (y j) = 0 := by
  classical
  have hI : ((Lagrange.basis Finset.univ y j).eval (y j)) ^ 2 =
      (Lagrange.basis Finset.univ y j).eval (y j) := by
    unfold Lagrange.basis
    rw [eval_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold Lagrange.basisDivisor
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    by_cases h : y j - y k = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]; norm_num
  have hLd : (derivative (Lagrange.basis Finset.univ y j)).eval (y j) =
      Lagrange.evalBasisDeriv y j (y j) := rfl
  simp only [hermiteValTerm, derivative_mul, derivative_C, derivative_pow, eval_add, eval_mul,
    eval_C, eval_pow, eval_one, eval_sub, eval_X, sub_self, zero_mul, zero_add, mul_zero,
    add_zero, hLd, hermiteA_deriv_eval]
  set e := (Lagrange.basis Finset.univ y j).eval (y j)
  have he : e * e = e := by rw [← sq]; exact hI
  simp only [Nat.cast_ofNat]
  linear_combination (-2 * f (y j) * Lagrange.evalBasisDeriv y j (y j)) * he

/-- The derivative of a derivative-matching summand vanishes at the other nodes. -/
private theorem derivTerm_deriv_eval_ne {n : ℕ} (y : Fin (n + 1) → ℝ)
    (fp : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (h : i ≠ j) :
    (derivative (hermiteDerivTerm y fp i)).eval (y j) = 0 := by
  have hL : (Lagrange.basis Finset.univ y i).eval (y j) = 0 := basis_eval_ne y i j h
  simp [hermiteDerivTerm, derivative_mul, derivative_C, derivative_pow, eval_add,
    eval_mul, eval_C, eval_pow, hL]

/-- The derivative of a derivative-matching summand takes the prescribed derivative value at
its own node. -/
private theorem derivTerm_deriv_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ)
    (hy : Function.Injective y) (fp : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (derivative (hermiteDerivTerm y fp j)).eval (y j) = fp j := by
  have hL : (Lagrange.basis Finset.univ y j).eval (y j) = 1 := basis_eval_self y hy j
  have hLd : (derivative (Lagrange.basis Finset.univ y j)).eval (y j) =
      Lagrange.evalBasisDeriv y j (y j) := rfl
  simp only [hermiteDerivTerm, derivative_mul, derivative_C, derivative_pow, eval_add,
    eval_mul, eval_C, eval_pow, zero_mul, zero_add, hL, hLd, hermiteB_eval,
    hermiteB_deriv_eval, sub_self]
  ring

/-- The derivative of the interpolating polynomial matches the prescribed derivative value at
each node. -/
private theorem hermitePoly_deriv_eval_self {n : ℕ} (y : Fin (n + 1) → ℝ)
    (hy : Function.Injective y) (f : ℝ → ℝ) (fp : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (derivative (hermitePoly y f fp)).eval (y j) = fp j := by
  classical
  simp only [hermitePoly, derivative_add, derivative_sum, eval_add, eval_finsetSum]
  rw [Finset.sum_eq_single j (fun i _ hij => valTerm_deriv_eval_ne y f i j hij)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [Finset.sum_eq_single j (fun i _ hij => derivTerm_deriv_eval_ne y fp i j hij)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [valTerm_deriv_eval_self y f j, derivTerm_deriv_eval_self y hy fp j, zero_add]

/-- The linear factor of a value-matching summand has degree at most one. -/
private theorem hermiteA_natDegree_le {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  rw [natDegree_one]
  refine max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans ?_)
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_C, natDegree_X]
  exact max_le (Nat.zero_le _) le_rfl

/-- The linear factor of a derivative-matching summand has degree at most one. -/
private theorem hermiteB_natDegree_le {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (X - C (y i)).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_X, natDegree_C]
  exact max_le le_rfl (Nat.zero_le _)

/-- A value-matching summand has degree at most `2 * n + 1`. -/
private theorem valTerm_natDegree_le {n : ℕ} (y : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (i : Fin (n + 1)) :
    (hermiteValTerm y f i).natDegree ≤ 2 * n + 1 := by
  have hL : ((Lagrange.basis Finset.univ y i) ^ 2).natDegree ≤ 2 * n := by
    rw [natDegree_pow]
    have hb := basis_natDegree_le y i
    omega
  have hA := hermiteA_natDegree_le y i
  unfold hermiteValTerm
  calc (C (f (y i)) * (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)) *
        (Lagrange.basis Finset.univ y i) ^ 2).natDegree
      ≤ (C (f (y i)) * (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X))).natDegree
        + ((Lagrange.basis Finset.univ y i) ^ 2).natDegree := natDegree_mul_le
    _ ≤ (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)).natDegree + 2 * n :=
        add_le_add (natDegree_C_mul_le _ _) hL
    _ ≤ 2 * n + 1 := by omega

/-- A derivative-matching summand has degree at most `2 * n + 1`. -/
private theorem derivTerm_natDegree_le {n : ℕ} (y : Fin (n + 1) → ℝ)
    (fp : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (hermiteDerivTerm y fp i).natDegree ≤ 2 * n + 1 := by
  have hL : ((Lagrange.basis Finset.univ y i) ^ 2).natDegree ≤ 2 * n := by
    rw [natDegree_pow]
    have hb := basis_natDegree_le y i
    omega
  have hB := hermiteB_natDegree_le y i
  unfold hermiteDerivTerm
  calc (C (fp i) * (X - C (y i)) * (Lagrange.basis Finset.univ y i) ^ 2).natDegree
      ≤ (C (fp i) * (X - C (y i))).natDegree
        + ((Lagrange.basis Finset.univ y i) ^ 2).natDegree := natDegree_mul_le
    _ ≤ (X - C (y i)).natDegree + 2 * n := add_le_add (natDegree_C_mul_le _ _) hL
    _ ≤ 2 * n + 1 := by omega

/-- The interpolating polynomial has degree at most `2 * n + 1`. -/
private theorem hermitePoly_natDegree_le {n : ℕ} (y : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (fp : Fin (n + 1) → ℝ) :
    (hermitePoly y f fp).natDegree ≤ 2 * n + 1 := by
  classical
  unfold hermitePoly
  refine (natDegree_add_le _ _).trans ?_
  exact max_le
    (Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => valTerm_natDegree_le y f i))
    (Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => derivTerm_natDegree_le y fp i))

/-- Evaluating the interpolating polynomial gives the Hermite-Lagrange formula. -/
private theorem hermitePoly_eval_eq {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (fp : Fin (n + 1) → ℝ) (t : ℝ) :
    (hermitePoly y f fp).eval t = evalHermiteInterpolant y f fp t := by
  classical
  simp only [hermitePoly, hermiteValTerm, hermiteDerivTerm, evalHermiteInterpolant,
    Lagrange.evalBasis, Lagrange.evalBasisDeriv, eval_add, eval_finsetSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_sub, eval_X, eval_pow]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]

/-! ## Uniqueness of the Hermite interpolant -/

/-- A polynomial vanishing in value and derivative at a point is divisible by the squared
linear factor there. -/
private theorem sq_dvd_of_eval_deriv_eval_eq_zero {r : ℝ[X]} {a : ℝ}
    (hev : r.eval a = 0) (hdr : r.derivative.eval a = 0) : (X - C a) ^ 2 ∣ r := by
  by_cases hr : r = 0
  · rw [hr]
    exact dvd_zero _
  · have hlt : 1 < r.rootMultiplicity a :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hr).mpr ⟨hev, hdr⟩
    exact (Polynomial.le_rootMultiplicity_iff hr).mp (by omega)

/-- Any two degree-bounded polynomials matching in value and derivative at the nodes agree. -/
private theorem hermite_unique {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} (y : Fin (n + 1) → ℝ)
    (hy : Function.Injective y) (p q : ℝ[X]) (hp : p.natDegree ≤ 2 * n + 1)
    (hq : q.natDegree ≤ 2 * n + 1) (hpv : ∀ i, p.eval (y i) = f (y i))
    (hqv : ∀ i, q.eval (y i) = f (y i))
    (hpd : ∀ i, p.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i))
    (hqd : ∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) :
    q = p := by
  classical
  suffices h0 : q - p = 0 by exact sub_eq_zero.mp h0
  by_contra hr
  have hdiv : ∀ i, (X - C (y i)) ^ 2 ∣ q - p := by
    intro i
    apply sq_dvd_of_eval_deriv_eval_eq_zero
    · rw [eval_sub, hqv i, hpv i, sub_self]
    · rw [derivative_sub, eval_sub, hqd i, hpd i, sub_self]
  have hprod : (Lagrange.nodal Finset.univ y) ^ 2 ∣ q - p := by
    have h : (∏ i, (X - C (y i)) ^ 2) ∣ q - p := by
      refine Finset.prod_dvd_of_coprime ?_ (fun i _ => hdiv i)
      intro i _ j _ hij
      exact (Polynomial.pairwise_coprime_X_sub_C hy hij).pow
    have hnod : (Lagrange.nodal Finset.univ y) ^ 2 = ∏ i, (X - C (y i)) ^ 2 := by
      rw [Lagrange.nodal_eq]
      exact (Finset.prod_pow _ _ _).symm
    rwa [hnod]
  have hdeg := natDegree_le_of_dvd hprod hr
  have hr_le : (q - p).natDegree ≤ 2 * n + 1 :=
    (natDegree_sub_le _ _).trans (max_le hq hp)
  have hnat : ((Lagrange.nodal Finset.univ y) ^ 2).natDegree = 2 * (n + 1) := by
    rw [natDegree_pow, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  rw [hnat] at hdeg
  omega

/-! ## The error formula -/

/-- The error formula for any degree-bounded interpolant matching `f` in value and first
derivative at the nodes. -/
private theorem hermite_error {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n + 2 : ℕ) f (Set.Icc a b))
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) (hyn : ∀ i, y i ∈ Set.Icc a b)
    (q : ℝ[X]) (hq : q.natDegree ≤ 2 * n + 1)
    (hqv : ∀ i, q.eval (y i) = f (y i))
    (hqd : ∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b, f x - q.eval x =
      (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
        ∏ i, (x - y i) ^ 2 := by
  classical
  let V : ℝ[X] := Lagrange.nodal Finset.univ y
  have hV (z : ℝ) : V.eval z = ∏ i, (z - y i) := by
    change (Lagrange.nodal Finset.univ y).eval z = _
    exact Lagrange.eval_nodal
  have hVroot (i : Fin (n + 1)) : V.eval (y i) = 0 := by
    rw [hV]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hVdeg : V.natDegree = n + 1 := by
    change (Lagrange.nodal Finset.univ y).natDegree = _
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  let W : ℝ[X] := V ^ 2
  have hW (z : ℝ) : W.eval z = ∏ i, (z - y i) ^ 2 := by
    simp only [W, eval_pow, hV, ← Finset.prod_pow]
  have hWroot (i : Fin (n + 1)) : W.eval (y i) = 0 := by
    rw [hW]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hWder (i : Fin (n + 1)) : W.derivative.eval (y i) = 0 := by
    simp only [W, derivative_pow, eval_mul, eval_C, eval_pow, hVroot i]
    simp
  have hWdeg : W.natDegree = 2 * n + 2 := by
    simp only [W, natDegree_pow, hVdeg]
    omega
  have hWcoeff : W.coeff (2 * n + 2) = 1 := by
    have hVmonic : V.Monic := by
      change (Lagrange.nodal Finset.univ y).Monic
      exact Lagrange.nodal_monic
    have hWmonic : W.Monic := by
      simp only [W]
      exact hVmonic.pow 2
    rw [← hWdeg, coeff_natDegree]
    exact hWmonic
  let nodes := Finset.univ.image y
  by_cases hnode : x ∈ nodes
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hnode
    obtain ⟨ξ, hξ⟩ := nonempty_Ioo.mpr hab
    refine ⟨ξ, hξ, ?_⟩
    rw [hqv, sub_self]
    have hprod : ∏ j, ((y i : ℝ) - y j) ^ 2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hprod, mul_zero]
  have hwx : W.eval x ≠ 0 := by
    rw [hW]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (sub_ne_zero.mpr fun hi =>
      hnode (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩))
  let c := (f x - q.eval x) / W.eval x
  let Q := q + C c * W
  let g : ℝ → ℝ := fun z => f z - Q.eval z
  have hQc (m : ℕ∞ω) : ContDiff ℝ m Q.eval := by
    simpa only [fun t : ℝ => congrFun (coe_aeval_eq_eval t) Q] using
      Q.contDiff_aeval (𝕜 := ℝ) m
  have hxc : c * W.eval x = f x - q.eval x := div_mul_cancel₀ _ hwx
  have hxz : g x = 0 := by
    simp only [g, Q, eval_add, eval_mul, eval_C, hxc]
    ring
  have hyz (i : Fin (n + 1)) : g (y i) = 0 := by
    simp [g, Q, hWroot, hqv]
  have hQmatch_der (i : Fin (n + 1)) :
      Q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i) := by
    simp only [Q, derivative_add, derivative_mul, derivative_C, eval_add, eval_mul, eval_C,
      zero_mul, zero_add, hWder i, mul_zero, add_zero, hqd i]
  have hg : ContDiffOn ℝ (2 * n + 2 : ℕ) g (Set.Icc a b) :=
    hf.sub ((hQc _).contDiffOn)
  have huD := uniqueDiffOn_Icc hab
  have hfdiff : ∀ t ∈ Set.Icc a b, DifferentiableWithinAt ℝ f (Set.Icc a b) t := by
    have hne : ((2 * n + 2 : ℕ) : ℕ∞ω) ≠ 0 := by
      have h : 2 * n + 2 ≠ 0 := by omega
      exact_mod_cast h
    exact fun t ht => hf.differentiableOn hne t ht
  have hQdiff : ∀ t ∈ Set.Icc a b, DifferentiableWithinAt ℝ Q.eval (Set.Icc a b) t :=
    fun t _ => (Q.hasDerivAt t).differentiableAt.differentiableWithinAt
  let G : ℝ → ℝ := derivWithin g (Set.Icc a b)
  have hGy (i : Fin (n + 1)) : G (y i) = 0 := by
    have hsub : derivWithin g (Set.Icc a b) (y i)
        = derivWithin f (Set.Icc a b) (y i) - derivWithin Q.eval (Set.Icc a b) (y i) := by
      rw [show g = f - Q.eval from rfl]
      exact derivWithin_sub (hfdiff (y i) (hyn i)) (hQdiff (y i) (hyn i))
    have hQe : derivWithin Q.eval (Set.Icc a b) (y i) = Q.derivative.eval (y i) :=
      ((Q.hasDerivAt (y i)).hasDerivWithinAt).derivWithin (huD _ (hyn i))
    simp only [G, hsub, hQe, hQmatch_der i, sub_self]
  let allNodes := insert x nodes
  have hcard : allNodes.card = n + 2 := by
    dsimp only [allNodes]
    rw [Finset.card_insert_of_notMem hnode, Finset.card_image_of_injective _ hy]
    simp
  let u := allNodes.orderEmbOfFin hcard
  have hu (i : Fin (n + 2)) : u i ∈ allNodes := Finset.orderEmbOfFin_mem _ _ _
  have huI (i : Fin (n + 2)) : u i ∈ Set.Icc a b := by
    rcases Finset.mem_insert.mp (hu i) with hi | hi
    · rwa [hi]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact hj ▸ hyn j
  have hu0 (i : Fin (n + 2)) : g (u i) = 0 := by
    rcases Finset.mem_insert.mp (hu i) with hi | hi
    · rwa [hi]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact hj ▸ hyz j
  have hR (j : Fin (n + 1)) : ∃ w ∈ Ioo (u j.castSucc) (u j.succ), deriv g w = 0 := by
    have hs : Icc (u j.castSucc) (u j.succ) ⊆ Icc a b :=
      Icc_subset_Icc (huI j.castSucc).1 (huI j.succ).2
    exact exists_deriv_eq_zero (u.strictMono Fin.castSucc_lt_succ)
      (hg.continuousOn.mono hs) ((hu0 _).trans (hu0 _).symm)
  choose w hw hw0 using hR
  have hwI (j : Fin (n + 1)) : w j ∈ Ioo a b :=
    ⟨(huI j.castSucc).1.trans_lt (hw j).1, (hw j).2.trans_le (huI j.succ).2⟩
  have hwmono : StrictMono w := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hij
    exact (hw i).2.trans ((u.strictMono.monotone hij').trans_lt (hw j).1)
  have hGw (j : Fin (n + 1)) : G (w j) = 0 := by
    have hnW : Set.Icc a b ∈ 𝓝 (w j) := Icc_mem_nhds (hwI j).1 (hwI j).2
    have hGw' : derivWithin g (Set.Icc a b) (w j) = deriv g (w j) :=
      derivWithin_of_mem_nhds hnW
    simp only [G, hGw']
    exact hw0 j
  have hG : ContDiffOn ℝ ((2 * n + 1 : ℕ) : ℕ∞ω) G (Set.Icc a b) := by
    have hm : ((2 * n + 1 : ℕ) : ℕ∞ω) + 1 ≤ ((2 * n + 2 : ℕ) : ℕ∞ω) := by
      have h : 2 * n + 1 + 1 ≤ 2 * n + 2 := by omega
      exact_mod_cast h
    exact ContDiffOn.derivWithin hg huD hm
  let S1 := Finset.univ.image w
  have hdisj : Disjoint S1 nodes := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at hz1
    obtain ⟨j, rfl⟩ := hz1
    have hmem : w j ∈ (↑allNodes : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz2)
    rw [← Finset.range_orderEmbOfFin allNodes hcard] at hmem
    obtain ⟨k, hk⟩ := hmem
    have h1 : u j.castSucc < u k := by rw [hk]; exact (hw j).1
    have h2 : u k < u j.succ := by rw [hk]; exact (hw j).2
    have h1' : j.castSucc < k := u.strictMono.lt_iff_lt.mp h1
    have h2' : k < j.succ := u.strictMono.lt_iff_lt.mp h2
    rw [Fin.lt_def] at h1' h2'
    simp [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega
  have hS1card : S1.card = n + 1 := by
    rw [show S1 = Finset.univ.image w from rfl,
      Finset.card_image_of_injective _ hwmono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hncard : nodes.card = n + 1 := by
    rw [show nodes = Finset.univ.image y from rfl,
      Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]
  have hScard : (S1 ∪ nodes).card = 2 * n + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hS1card, hncard]
    omega
  let v := (S1 ∪ nodes).orderEmbOfFin hScard
  have hv (k : Fin (2 * n + 2)) : v k ∈ S1 ∪ nodes := Finset.orderEmbOfFin_mem _ _ _
  have hvI (k : Fin (2 * n + 2)) : v k ∈ Set.Icc a b := by
    rcases Finset.mem_union.mp (hv k) with h | h
    · simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at h
      obtain ⟨j, hj⟩ := h
      rw [← hj]
      exact Ioo_subset_Icc_self (hwI j)
    · obtain ⟨i, _, hj⟩ := Finset.mem_image.mp h
      rw [← hj]
      exact hyn i
  have hv0 (k : Fin (2 * n + 2)) : G (v k) = 0 := by
    rcases Finset.mem_union.mp (hv k) with h | h
    · simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at h
      obtain ⟨j, hj⟩ := h
      rw [← hj]
      exact hGw j
    · obtain ⟨i, _, hj⟩ := Finset.mem_image.mp h
      rw [← hj]
      exact hGy i
  have rolleCascade : ∀ (m : ℕ) (F : ℕ → ℝ → ℝ),
      (∀ j ≤ m, ContinuousOn (F j) (Set.Icc a b)) →
      (∀ j < m, ∀ x ∈ Set.Ioo a b, F (j + 1) x = deriv (F j) x) →
      ∀ (t : Fin (m + 1) → ℝ), StrictMono t →
      (∀ k, t k ∈ Set.Icc a b) → (∀ k, F 0 (t k) = 0) →
      (m = 0 → t 0 ∈ Set.Ioo a b) → ∃ ξ ∈ Set.Ioo a b, F m ξ = 0 := by
    intro m
    induction m with
    | zero => intro F _ _ t _ _ htz hfirst; exact ⟨t 0, hfirst rfl, htz 0⟩
    | succ m ih =>
      intro F hc hd t htm htmI htz _
      have hR' (i : Fin (m + 1)) :
          ∃ z ∈ Ioo (t i.castSucc) (t i.succ), deriv (F 0) z = 0 := by
        have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b :=
          Icc_subset_Icc (htmI i.castSucc).1 (htmI i.succ).2
        exact exists_deriv_eq_zero (htm Fin.castSucc_lt_succ)
          ((hc 0 (Nat.zero_le _)).mono hsub) ((htz _).trans (htz _).symm)
      choose s hsmem hszero using hR'
      have hsmemI (i : Fin (m + 1)) : s i ∈ Ioo a b :=
        ⟨(htmI i.castSucc).1.trans_lt (hsmem i).1, (hsmem i).2.trans_le (htmI i.succ).2⟩
      have hsmono : StrictMono s := by
        intro i j hij
        have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hij
        exact (hsmem i).2.trans ((htm.monotone hij').trans_lt (hsmem j).1)
      obtain ⟨ξ, hξ, h0⟩ := ih (fun j => F (j + 1))
        (fun j hj => hc (j + 1) (Nat.succ_le_succ hj))
        (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj)) s hsmono
        (fun i => Ioo_subset_Icc_self (hsmemI i))
        (fun i => (hd 0 (Nat.zero_lt_succ _) _ (hsmemI i)).trans (hszero i))
        (fun _ => hsmemI 0)
      exact ⟨ξ, hξ, h0⟩
  obtain ⟨ξ, hξ, hzero⟩ := rolleCascade (2 * n + 1)
    (fun j => iteratedDerivWithin j G (Set.Icc a b))
    (fun j hj => hG.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) huD)
    (fun j _ z hz => by
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)])
    v v.strictMono hvI (by simpa only [iteratedDerivWithin_zero] using hv0) (by omega)
  have hpeel : ∀ k : ℕ, iteratedDerivWithin k G (Set.Icc a b)
      = iteratedDerivWithin (k + 1) g (Set.Icc a b) := by
    intro k
    induction k with
    | zero => simp only [G, iteratedDerivWithin_zero, iteratedDerivWithin_succ]
    | succ k ih => rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, ih]
  change iteratedDerivWithin (2 * n + 1) G (Set.Icc a b) ξ = 0 at hzero
  rw [hpeel] at hzero
  have h2eq : 2 * n + 1 + 1 = 2 * n + 2 := by omega
  rw [h2eq] at hzero
  have hnξ : Set.Icc a b ∈ 𝓝 ξ := Icc_mem_nhds hξ.1 hξ.2
  have hgc := (hg ξ (Ioo_subset_Icc_self hξ)).contDiffAt hnξ
  have hfc := (hf ξ (Ioo_subset_Icc_self hξ)).contDiffAt hnξ
  rw [iteratedDerivWithin_eq_iteratedDeriv huD hgc (Ioo_subset_Icc_self hξ)] at hzero
  have hQdeg : Q.natDegree ≤ 2 * n + 2 :=
    (natDegree_add_le _ _).trans
      (max_le (hq.trans (by omega)) ((natDegree_C_mul_le _ _).trans hWdeg.le))
  have hcoeff : q.coeff (2 * n + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hQcoeff : Q.coeff (2 * n + 2) = c := by
    simp only [Q, coeff_add, coeff_C_mul, hcoeff, hWcoeff, mul_one, zero_add]
  have polyIterDeriv : ∀ (P : ℝ[X]) (k : ℕ),
      iteratedDeriv k P.eval = (Polynomial.derivative^[k] P).eval := by
    intro P k
    induction k generalizing P with
    | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
    | succ k ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      rw [show deriv P.eval = P.derivative.eval from
        funext fun x => (P.hasDerivAt x).deriv]
      exact ih P.derivative
  have topIterDeriv : iteratedDeriv (2 * n + 2) Q.eval ξ
      = ((2 * n + 2).factorial : ℝ) * Q.coeff (2 * n + 2) := by
    rw [polyIterDeriv]
    have heqQ : Polynomial.derivative^[2 * n + 2] Q
        = C (((2 * n + 2).factorial : ℝ) * Q.coeff (2 * n + 2)) := by
      ext jj
      rw [coeff_iterate_derivative]
      cases jj with
      | zero =>
        simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_C_zero]
      | succ jj =>
        rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega)]
        simp
    rw [heqQ]
    exact eval_C
  have hder : iteratedDeriv (2 * n + 2) f ξ = ((2 * n + 2).factorial : ℝ) * c := by
    rw [show g = fun t => f t - Q.eval t from rfl,
      iteratedDeriv_fun_sub hfc (hQc _).contDiffAt,
      topIterDeriv, hQcoeff] at hzero
    exact sub_eq_zero.mp hzero
  have hfac : ((2 * n + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  refine ⟨ξ, hξ, ?_⟩
  rw [← hW, hder, mul_comm ((2 * n + 2).factorial : ℝ) c, mul_div_cancel_right₀ _ hfac]
  exact hxc.symm

/-! ## Existence, uniqueness and error of Hermite interpolation -/

/-- **Error of Hermite interpolation.** Let `a < b` and let `f` have `2 * n + 2` continuous
derivatives on `[a, b]`. Given `n + 1` distinct nodes `y` in that interval, there exists a
polynomial `p` of degree at most `2 * n + 1` matching `f` in value and in first derivative at each
node, unique among such degree-bounded polynomials, whose evaluation is the Hermite-Lagrange
formula `evalHermiteInterpolant` built from `Lagrange.evalBasis`. Moreover, for every such
interpolant `q` and each `x ∈ [a, b]`, the error `f x - q.eval x` is the product of the squared
differences `(x - y i) ^ 2` times the `(2 * n + 2)`-nd derivative of `f` at some interior point,
divided by `(2 * n + 2)! `.

The derivative matching uses the polynomial derivative `p.derivative.eval` for `p'` and the
derivative within the interval `derivWithin f (Set.Icc a b)` for `f'`; at an endpoint this is the
one-sided derivative, and inside it agrees with `deriv f`. The ordinary iterated derivative in the
conclusion is appropriate because `ξ` is interior.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics,
University of Maryland, version of 4 January 2021, Section 3.9.2, the Lagrange form (3.50), and
Theorem 3.20 with its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem exists_hermite_interpolation_error_eq {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n + 2 : ℕ) f (Set.Icc a b))
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) (hyn : ∀ i, y i ∈ Set.Icc a b) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * n + 1 ∧
      (∀ i, p.eval (y i) = f (y i)) ∧
      (∀ i, p.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) ∧
      (∀ t : ℝ, p.eval t = evalHermiteInterpolant y f
        (fun i => derivWithin f (Set.Icc a b) (y i)) t) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
        (∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) → q = p) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
        (∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) →
        ∀ x ∈ Set.Icc a b, ∃ ξ ∈ Set.Ioo a b, f x - q.eval x =
          (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
            ∏ i, (x - y i) ^ 2) := by
  classical
  refine ⟨hermitePoly y f (fun i => derivWithin f (Set.Icc a b) (y i)),
    hermitePoly_natDegree_le y f _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hermitePoly_eval_self y hy f _ i
  · intro i
    exact hermitePoly_deriv_eval_self y hy f _ i
  · intro t
    exact hermitePoly_eval_eq y f _ t
  · intro q hq hqv hqd
    exact hermite_unique y hy _ _ (hermitePoly_natDegree_le y f _) hq
      (fun i => hermitePoly_eval_self y hy f _ i) hqv
      (fun i => hermitePoly_deriv_eval_self y hy f _ i) hqd
  · intro q hq hqv hqd x hx
    exact hermite_error hab hf y hy hyn q hq hqv hqd hx

end MathlibExt.Analysis.Numerical
