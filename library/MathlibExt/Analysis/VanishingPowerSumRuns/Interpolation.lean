/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.VanishingPowerSumRuns.Euler
public import MathlibExt.Analysis.VanishingPowerSumRuns.Moments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Interpolating the quotient at the nodes and the origin

Let `P` be the monic polynomial with the entries of the tuple as roots, and
write `D` for the Euler derivative. The identity for the squared derivatives
at the distinct roots shows that `P` divides `(D P) ^ 2 - C c * X ^ N`.

Differentiating this factorization gives the value of the quotient at every
root. The quotient has degree at most `N`, so one further value suffices.
At the origin the quotient vanishes since the roots are all nonzero.
This gives the second polynomial identity for `TuranRuns.shape`.
-/

open Finset Polynomial

namespace MathlibExt.Analysis.TuranRuns

variable {n k N : ℕ} {z : Fin (n + 1) → ℂ} {P Q : ℂ[X]} {c : ℂ}

/-- Monic polynomial with one linear factor for each entry of the tuple. -/
@[expose] public noncomputable def nodes (z : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∏ i, (X - C (z i))

private lemma eval_nodes (z : Fin (n + 1) → ℂ) (x : ℂ) :
    (nodes z).eval x = ∏ i, (x - z i) := by
  simp only [nodes, eval_prod, eval_sub, eval_X, eval_C]

/-- The zero set of the polynomial is the range of the tuple. -/
public lemma nodes_zero_iff (z : Fin (n + 1) → ℂ) (x : ℂ) :
    (nodes z).eval x = 0 ↔ x ∈ Set.range z := by
  rw [eval_nodes, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, mem_univ _, sub_self _⟩

/-- At an entry only the derivative of its own linear factor contributes. -/
public lemma nodes_D (z : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (D (nodes z)).eval (z i) = z i * cofactor z i := by
  rw [D, eval_mul, eval_X, nodes, ← mul_prod_erase _ _ (mem_univ i), derivative_mul,
    derivative_X_sub_C]
  simp [eval_prod, cofactor]

/-- The constant term has unit norm when every entry does. -/
public lemma nodes_norm (hu : ∀ i, ‖z i‖ = 1) : ‖(nodes z).eval 0‖ = 1 := by
  rw [eval_nodes, Complex.norm_prod]
  simp [hu]

private lemma quotient_degree (hne : P ≠ 0) (hd : P.natDegree = N)
    (hP : P * Q = (D P) ^ 2 - C c * X ^ N) : Q.natDegree ≤ N := by
  by_cases hq : Q = 0
  · simp [hq]
  have hd' := (natDegree_D_le P).trans hd.le
  have h : (P * Q).natDegree ≤ N + N := by
    rw [hP, sq]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hd' hd')
      ((natDegree_C_mul_X_pow_le c N).trans (Nat.le_add_right N N)))
  rw [natDegree_mul hne hq, hd] at h
  exact Nat.le_of_add_le_add_left h

private lemma candidate_degree (hd : P.natDegree = N) :
    (2 * D (D P) - C (N : ℂ) * D P).natDegree ≤ N := by
  have hd' := (natDegree_D_le P).trans hd.le
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hd'))
  exact natDegree_mul_le.trans (by
    rw [natDegree_ofNat, zero_add]
    exact (natDegree_D_le _).trans hd')

private lemma at_root (hP : P * Q = (D P) ^ 2 - C c * X ^ N)
    {x : ℂ} (hx : P.eval x = 0) (hD : (D P).eval x ≠ 0)
    (hsq : (D P).eval x ^ 2 = c * x ^ N) :
    Q.eval x = (2 * D (D P) - C (N : ℂ) * D P).eval x := by
  have he := congrArg D hP
  rw [D_mul, D_sub, sq, D_mul, D_mul (C c), D_C, D_X_pow] at he
  have h := congrArg (Polynomial.eval x) he
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, hx,
    zero_mul, add_zero, zero_add] at h
  rw [eval_sub, eval_mul, eval_ofNat, eval_mul, eval_C]
  apply mul_left_cancel₀ hD
  linear_combination h + (N : ℂ) * hsq

private lemma at_zero (hP : P * Q = (D P) ^ 2 - C c * X ^ N) (hN : 0 < N)
    (hp : P.eval 0 ≠ 0) :
    Q.eval 0 = (2 * D (D P) - C (N : ℂ) * D P).eval 0 := by
  have he := congrArg (Polynomial.eval 0) hP
  have hq : P.eval 0 * Q.eval 0 = 0 := by simpa [D, hN.ne'] using he
  simp [D, (mul_eq_zero.mp hq).resolve_left hp]

private lemma interpolate (hinj : Function.Injective z) (hp : (nodes z).eval 0 ≠ 0)
    (hD : ∀ i, (D (nodes z)).eval (z i) ≠ 0)
    (hsq : ∀ i, (D (nodes z)).eval (z i) ^ 2 = c * z i ^ (n + 1))
    (hP : nodes z * Q = (D (nodes z)) ^ 2 - C c * X ^ (n + 1)) :
    Q = 2 * D (D (nodes z)) - C ((n + 1 : ℕ) : ℂ) * D (nodes z) := by
  classical
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 (univ.image z))
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact at_zero hP (Nat.succ_pos _) hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact at_root hP ((nodes_zero_iff z _).mpr ⟨i, rfl⟩) (hD i) (hsq i)
  · have hz : (0 : ℂ) ∉ univ.image z := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact hp ((nodes_zero_iff z _).mpr ⟨i, hi⟩)
    rw [card_insert_of_notMem hz, card_image_of_injective _ hinj, card_fin]
    have hd : (nodes z).natDegree = n + 1 := by
      rw [nodes, natDegree_finsetProd_X_sub_C_eq_card, card_fin]
    exact Nat.lt_succ_of_le (max_le
      (quotient_degree (monic_prod_X_sub_C z univ).ne_zero hd hP) (candidate_degree hd))

/-- One positive run on the unit circle forces the odd or even factorization. -/
public lemma nodes_shape (h0 : z 0 = 1) (hk : Run z k) (hk' : 0 < k)
    (hu : ∀ i, ‖z i‖ = 1) :
    (Odd (n + 1) → nodes z = X ^ (n + 1) - 1) ∧
      (Even (n + 1) → nodes z = (X ^ ((n + 1) / 2) - 1) *
        (X ^ ((n + 1) / 2) - C ((nodes z).eval 0))) := by
  have hinj := injective_of_run h0 hk
  have hp : (nodes z).eval 0 ≠ 0 := by
    intro h
    exact one_ne_zero ((nodes_norm hu).symm.trans (Complex.norm_eq_zero_iff.mpr h))
  have hD (i) : (D (nodes z)).eval (z i) ≠ 0 := by
    rw [nodes_D]
    apply mul_ne_zero _ (cofactor_ne h0 hk i)
    exact fun h => hp ((nodes_zero_iff z _).mpr ⟨i, h⟩)
  let c := cofactor z 0 ^ 2
  have hsq (i) : (D (nodes z)).eval (z i) ^ 2 = c * z i ^ (n + 1) := by
    rw [nodes_D]
    exact square_identity h0 hk hk' hu i
  have hdvd : nodes z ∣ (D (nodes z)) ^ 2 - C c * X ^ (n + 1) := by
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj) fun i => ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_mul, eval_C, eval_pow, eval_X,
      hsq, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  refine shape (Nat.succ_pos _) hQ.symm (interpolate hinj hp hD hsq hQ.symm)
    (monic_prod_X_sub_C z univ) ?_ ((nodes_zero_iff z _).mpr ⟨0, h0⟩)
  rw [nodes, natDegree_finsetProd_X_sub_C_eq_card, card_fin]

end MathlibExt.Analysis.TuranRuns
