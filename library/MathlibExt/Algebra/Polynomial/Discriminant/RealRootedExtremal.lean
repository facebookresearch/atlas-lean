/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Matrix

/-!
# Discriminants of pseudo-Jacobi polynomials

For monic real polynomials that split and have prescribed norm at `a * I`, the pseudo-Jacobi
family gives the unique discriminant maximizer in the stated range. The discriminant of this
family over `ℂ` also has a product formula away from the excluded parameters.

Copied from this repository's formalization of Artūras Dubickas and Igor Pritsker's paper
*Extremal problems for polynomials with real roots*, arXiv:1901.07324v2, Theorem 5 and
equations (11), (14), and (15) (PDF p. 3).
The legacy producer of
`FormalizedPapers/Analysis/DubickasPritsker2019/RealRootedExtremal/Main.lean` is unverified.
-/

@[expose] public noncomputable section

open scoped BigOperators Topology
open Finset Set Filter

namespace Polynomial

/-- The pseudo-Jacobi weight `C(d, 2k) (2k − 1)!! / ∏_{j=1}^{k} (λ − 2d + 2j + 1)`.
For `k ≤ d / 2`, it gives the coefficient of `x^(d - 2k)` after multiplying by
`(-1)^k * a^(2*k)`. The products at `k = 0` are empty, and division is total. -/
noncomputable def pseudoJacobiWeight {K : Type*} [Field K] (d : ℕ) (l : K) (k : ℕ) : K :=
  (d.choose (2 * k) : K) * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : K)) /
    (∏ j ∈ Finset.range k, (l - 2 * (d : K) + 2 * (j : K) + 3))

/-- The scaled pseudo-Jacobi polynomial
`G_{a,λ}(x) = Σ_{k=0}^{⌊d/2⌋} (−1)^k a^{2k} w_k(λ) x^{d−2k}`,
where `w_k(λ)` is `pseudoJacobiWeight d λ k`. -/
noncomputable def pseudoJacobi {K : Type*} [Field K] (d : ℕ) (a l : K) : K[X] :=
  ∑ k ∈ Finset.range (d / 2 + 1),
    C ((-1) ^ k * a ^ (2 * k) * pseudoJacobiWeight d l k) * X ^ (d - 2 * k)

/-- The sum of the real pseudo-Jacobi weights through `⌊d/2⌋`, including the constant weight
`w_0(λ) = 1`. At the maximizing parameter this is the prescribed norm divided by `a ^ d`. -/
noncomputable def pseudoJacobiWeightSum (d : ℕ) (l : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d / 2 + 1), pseudoJacobiWeight d l k

/-- The product expression for the discriminant of the complex pseudo-Jacobi polynomial.

`a^{d(d−1)} ∏_{k=1}^d k^k ∏_{k=1}^{⌊d/2⌋−1} (λ − 2k)^{2k} /
∏_{k=⌈d/2⌉}^{d−1} (λ − 2k + 1)^{2k−1}`.

See `discr_pseudoJacobi` for the degree and parameter hypotheses under which this product
is the discriminant. -/
noncomputable def pseudoJacobiDiscrFormula (d : ℕ) (a l : ℂ) : ℂ :=
  a ^ (d * (d - 1)) *
    ((∏ k ∈ Finset.Icc 1 d, (k : ℂ) ^ k) *
      ∏ k ∈ Finset.Icc 1 (d / 2 - 1), (l - 2 * (k : ℂ)) ^ (2 * k)) /
    ∏ k ∈ Finset.Icc ((d + 1) / 2) (d - 1),
      (l - 2 * (k : ℂ) + 1) ^ (2 * k - 1)

end Polynomial

end

noncomputable section

open scoped BigOperators Topology
open Finset Set Filter

namespace Polynomial

private lemma weight_zero {K : Type*} [Field K] (d : ℕ) (l : K) :
    pseudoJacobiWeight d l 0 = 1 := by
  simp [pseudoJacobiWeight]

private lemma extremal_degree_le {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d a l).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private lemma extremal_coeff {K : Type*} [Field K] (d : ℕ) (a l : K)
    (k : ℕ) (hk : k ≤ d / 2) :
    (pseudoJacobi d a l).coeff (d - 2 * k) =
      (-1) ^ k * a ^ (2 * k) * pseudoJacobiWeight d l k := by
  classical
  simp only [pseudoJacobi, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hj' : j ≤ d / 2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    have hne : d - 2 * j ≠ d - 2 * k := by omega
    simp [Ne.symm hne]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private lemma extremal_coeff_zero {K : Type*} [Field K] (d : ℕ) (a l : K)
    (n : ℕ) (hn : ∀ k ≤ d / 2, d - 2 * k ≠ n) :
    (pseudoJacobi d a l).coeff n = 0 := by
  classical
  simp only [pseudoJacobi, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro k hk
  have h := hn k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)
  simp [Ne.symm h]

private lemma extremal_top {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d a l).coeff d = 1 := by
  simpa [weight_zero] using extremal_coeff d a l 0 (Nat.zero_le _)

private lemma extremal_degree {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d a l).natDegree = d := by
  exact le_antisymm (extremal_degree_le d a l)
    (le_natDegree_of_ne_zero (by rw [extremal_top]; exact one_ne_zero))

private lemma extremal_monic {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d a l).Monic := by
  rw [Monic, leadingCoeff, extremal_degree, extremal_top]

private lemma extremal_next {K : Type*} [Field K] (d : ℕ) (a l : K) (hd : 0 < d) :
    (pseudoJacobi d a l).coeff (d - 1) = 0 := by
  apply extremal_coeff_zero
  omega

private lemma extremal_scale {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d 1 l).scaleRoots a = pseudoJacobi d a l := by
  classical
  ext n
  rw [coeff_scaleRoots, extremal_degree]
  simp only [pseudoJacobi, finsetSum_coeff, coeff_C_mul_X_pow, one_pow, mul_one]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ d := by
    have : k ≤ d / 2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    omega
  by_cases hn : d - 2 * k = n
  · subst n
    simp [Nat.sub_sub_self hk']
    ring
  · simp [Ne.symm hn]

private lemma weight_recurrence {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (l : K) (k : ℕ)
    (hl : l - 2 * (d : K) + 2 * (k : K) + 3 ≠ 0) :
    ((2 * k + 2 : ℕ) : K) * (l - 2 * (d : K) + 2 * (k : K) + 3) *
        pseudoJacobiWeight d l (k + 1) =
      ((d - 2 * k : ℕ) : K) * ((d - 2 * k - 1 : ℕ) : K) *
        pseudoJacobiWeight d l k := by
  have hchoose : (d.choose (2 * k + 2) : K) * ((2 * k + 2 : ℕ) : K) *
      ((2 * k + 1 : ℕ) : K) =
      (d.choose (2 * k) : K) * ((d - 2 * k : ℕ) : K) *
      ((d - 2 * k - 1 : ℕ) : K) := by
    have h₁ := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq d (2 * k))
    have h₂ := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq d (2 * k + 1))
    push_cast at h₁ h₂
    rw [show d - (2 * k + 1) = d - 2 * k - 1 by omega] at h₂
    calc
      _ = (d.choose (2 * k + 1) : K) * ((d - 2 * k - 1 : ℕ) : K) *
          ((2 * k + 1 : ℕ) : K) := by
        convert congrArg (fun x : K => x * ((2 * k + 1 : ℕ) : K)) h₂ using 1
        push_cast
        ring
      _ = _ := by
        calc
          _ = ((d.choose (2 * k + 1) : K) * ((2 * k + 1 : ℕ) : K)) *
            ((d - 2 * k - 1 : ℕ) : K) := by ring
          _ = _ := by rw [show (d.choose (2 * k + 1) : K) * ((2 * k + 1 : ℕ) : K) =
              (d.choose (2 * k) : K) * ((d - 2 * k : ℕ) : K) by simpa using h₁]
  simp only [pseudoJacobiWeight, Finset.prod_range_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
  rw [div_mul_eq_div_mul_one_div]
  calc
    _ = ((d.choose (2 * k + 2) : K) * ((2 * k + 2 : ℕ) : K) *
          ((2 * k + 1 : ℕ) : K)) *
        (∏ j ∈ range k, ((2 * j + 1 : ℕ) : K)) /
        (∏ j ∈ range k, (l - 2 * (d : K) + 2 * (j : K) + 3)) := by
      field_simp [hl]
    _ = _ := by rw [hchoose]; ring

private noncomputable def rootPolynomial {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → K) : K[X] := ∏ i, (X - C (x i))

private noncomputable def rootProduct {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, (1 + x i ^ 2)

private noncomputable def rootObjective {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2

private lemma rootPolynomial_monic {K : Type*} [CommRing K] {d : ℕ} (x : Fin d → K) :
    (rootPolynomial x).Monic := by
  exact monic_prod_of_monic _ _ (fun i hi => monic_X_sub_C _)

private lemma rootPolynomial_degree {K : Type*} [CommRing K] [Nontrivial K]
    {d : ℕ} (x : Fin d → K) : (rootPolynomial x).natDegree = d := by
  simp [rootPolynomial]

private lemma rootPolynomial_splits {K : Type*} [Field K] {d : ℕ} (x : Fin d → K) :
    (rootPolynomial x).Splits := by
  exact Splits.prod (fun i hi => Splits.X_sub_C _)

private lemma rootPolynomial_eval {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → K) (z : K) : (rootPolynomial x).eval z = ∏ i, (z - x i) := by
  simp [rootPolynomial, eval_prod]

private lemma rootPolynomial_root {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → K) (i : Fin d) : (rootPolynomial x).eval (x i) = 0 := by
  rw [rootPolynomial_eval]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

private lemma rootPolynomial_factor {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → K) (i : Fin d) :
    rootPolynomial x = (X - C (x i)) * ∏ j ∈ Finset.univ.erase i, (X - C (x j)) := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private lemma rootPolynomial_deriv_root {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → K) (i : Fin d) :
    (rootPolynomial x).derivative.eval (x i) = ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  rw [rootPolynomial_factor x i, derivative_mul]
  simp [eval_prod]

private lemma rootProduct_one_le {d : ℕ} (x : Fin d → ℝ) : 1 ≤ rootProduct x := by
  exact Finset.one_le_prod₀ (fun i hi => by nlinarith [sq_nonneg (x i)])

private lemma rootProduct_pos {d : ℕ} (x : Fin d → ℝ) : 0 < rootProduct x :=
  lt_of_lt_of_le zero_lt_one (rootProduct_one_le x)

private lemma rootProduct_coord_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    1 + x i ^ 2 ≤ rootProduct x := by
  unfold rootProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod₀ (by intro j hj; nlinarith [sq_nonneg (x j)]))

private lemma rootObjective_pos {d : ℕ} (x : Fin d → ℝ) (hx : Function.Injective x) :
    0 < rootObjective x := by
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm))

private lemma rootObjective_injective {d : ℕ} (x : Fin d → ℝ)
    (hx : 0 < rootObjective x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have heq : rootObjective x = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
    simp [hij]
  linarith

private lemma rootProduct_continuous (d : ℕ) : Continuous (@rootProduct d) := by
  unfold rootProduct
  fun_prop

private lemma rootObjective_continuous (d : ℕ) : Continuous (@rootObjective d) := by
  unfold rootObjective
  fun_prop

private lemma rootProduct_compact (d : ℕ) (m : ℝ) (hm : 1 < m) :
    IsCompact {x : Fin d → ℝ | rootProduct x = m ^ 2} := by
  have hc : IsClosed {x : Fin d → ℝ | rootProduct x = m ^ 2} :=
    isClosed_eq (rootProduct_continuous d) continuous_const
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin d => -m) (fun _ => m))).of_isClosed_subset hc
  intro x hx
  constructor
  · intro i
    have h := rootProduct_coord_le x i
    rw [hx] at h
    nlinarith [sq_nonneg (x i + m)]
  · intro i
    have h := rootProduct_coord_le x i
    rw [hx] at h
    nlinarith [sq_nonneg (x i - m)]

private lemma exists_distinct_roots (d : ℕ) (hd : 0 < d) (m : ℝ) (hm : 1 < m) :
    ∃ x : Fin d → ℝ, rootProduct x = m ^ 2 ∧ Function.Injective x := by
  let v : ℝ → Fin d → ℝ := fun t i => t * ((i : ℕ) + 1 : ℝ)
  have hc : Continuous (fun t => rootProduct (v t)) := by
    unfold rootProduct v
    fun_prop
  have h₀ : rootProduct (v 0) = 1 := by simp [rootProduct, v]
  have hb : m ^ 2 ≤ rootProduct (v m) := by
    have h := rootProduct_coord_le (v m) ⟨0, hd⟩
    have h' : 1 + m ^ 2 ≤ rootProduct (v m) := by simpa [v] using h
    linarith
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ m by linarith)
    hc.continuousOn ⟨by rw [h₀]; nlinarith, hb⟩
  have ht0 : t ≠ 0 := by
    intro h
    change rootProduct (v t) = m ^ 2 at heq
    rw [h, h₀] at heq
    nlinarith
  refine ⟨v t, heq, ?_⟩
  intro i j hij
  apply Fin.ext
  have h : ((i : ℕ) : ℝ) + 1 = ((j : ℕ) : ℝ) + 1 := mul_left_cancel₀ ht0 hij
  exact_mod_cast (add_right_cancel h)

private lemma exists_rootMaximum (d : ℕ) (hd : 0 < d) (m : ℝ) (hm : 1 < m) :
    ∃ x : Fin d → ℝ, rootProduct x = m ^ 2 ∧ Function.Injective x ∧
      ∀ y : Fin d → ℝ, rootProduct y = m ^ 2 → rootObjective y ≤ rootObjective x := by
  obtain ⟨z, hz, hzinj⟩ := exists_distinct_roots d hd m hm
  obtain ⟨x, hx, hmax⟩ := (rootProduct_compact d m hm).exists_isMaxOn ⟨z, hz⟩
    (rootObjective_continuous d).continuousOn
  exact ⟨x, hx, rootObjective_injective x ((rootObjective_pos z hzinj).trans_le (hmax hz)),
    fun y hy => hmax hy⟩

private noncomputable def constraintLog {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i, Real.log (1 + x i ^ 2)

private noncomputable def objectiveLog {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log ((x i - x j) ^ 2)

private noncomputable def constraintGrad {d : ℕ} (x : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * x i / (1 + x i ^ 2)) • ContinuousLinearMap.proj i

private noncomputable def objectiveGrad {d : ℕ} (x : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (2 / (x i - x j)) •
      ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j)

private lemma constraintLog_eq {d : ℕ} (x : Fin d → ℝ) :
    constraintLog x = Real.log (rootProduct x) := by
  symm
  exact Real.log_prod (by intros; positivity)

private lemma objectiveLog_eq {d : ℕ} (x : Fin d → ℝ) (hx : Function.Injective x) :
    objectiveLog x = Real.log (rootObjective x) := by
  unfold objectiveLog rootObjective
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_prod]
    intro j hj
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm))
  · intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm))

private lemma constraintLog_deriv {d : ℕ} (x : Fin d → ℝ) :
    HasStrictFDerivAt constraintLog (constraintGrad x) x := by
  apply HasStrictFDerivAt.fun_sum
  intro i hi
  have h := (((hasStrictFDerivAt_apply (𝕜 := ℝ) i x).pow 2).const_add 1).log
    (show 1 + x i ^ 2 ≠ 0 by positivity)
  convert h using 1
  ext v
  simp
  ring

private lemma objectiveLog_deriv {d : ℕ} (x : Fin d → ℝ) (hx : Function.Injective x) :
    HasStrictFDerivAt objectiveLog (objectiveGrad x) x := by
  apply HasStrictFDerivAt.fun_sum
  intro i hi
  apply HasStrictFDerivAt.fun_sum
  intro j hj
  have hne : x i - x j ≠ 0 :=
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm)
  have h := (((hasStrictFDerivAt_apply (𝕜 := ℝ) i x).sub
    (hasStrictFDerivAt_apply (𝕜 := ℝ) j x)).pow 2).log (pow_ne_zero _ hne)
  convert h using 1
  ext v
  simp
  field_simp

private lemma constraintGrad_apply {d : ℕ} (x v : Fin d → ℝ) :
    constraintGrad x v = ∑ i, (2 * x i / (1 + x i ^ 2)) * v i := by
  simp [constraintGrad]

private lemma objectiveGrad_apply {d : ℕ} (x v : Fin d → ℝ) :
    objectiveGrad x v = ∑ i, (4 * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) * v i := by
  simp only [objectiveGrad, _root_.sum_apply, smul_apply,
    sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have hs : (∑ i, ∑ j ∈ Finset.univ.erase i, 2 / (x i - x j) * v j) =
      -(∑ i, ∑ j ∈ Finset.univ.erase i, 2 / (x i - x j) * v i) := by
    trans ∑ i, ∑ j ∈ Finset.univ.erase i, 2 / (x j - x i) * v i
    · apply Finset.sum_comm'
      intro i j
      simp [ne_comm]
    · simp only [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [show x j - x i = -(x i - x j) by ring]
      rw [div_neg, neg_mul]
  rw [hs, sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma constraintGrad_single {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    constraintGrad x (Pi.single i 1) = 2 * x i / (1 + x i ^ 2) := by
  rw [constraintGrad_apply]
  simp [Pi.single_apply]

private lemma objectiveGrad_single {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    objectiveGrad x (Pi.single i 1) = 4 * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
  rw [objectiveGrad_apply]
  simp [Pi.single_apply]

private lemma multiplier_equations {d : ℕ} (x : Fin d → ℝ)
    (hx : Function.Injective x) (hm : 1 < rootProduct x)
    (hmax : ∀ y : Fin d → ℝ, rootProduct y = rootProduct x → rootObjective y ≤ rootObjective x) :
    ∃ l : ℝ, ∀ i,
      2 * (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) = l * x i / (1 + x i ^ 2) := by
  have hp : ∀ᶠ y in 𝓝 x, 0 < rootObjective y :=
    (rootObjective_continuous d).continuousAt.eventually (lt_mem_nhds (rootObjective_pos x hx))
  have he : IsLocalMaxOn objectiveLog {y | constraintLog y = constraintLog x} x := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hp,
      self_mem_nhdsWithin] with y hy hye
    have heq : rootProduct y = rootProduct x :=
      (Real.log_injOn_pos (rootProduct_pos y) (rootProduct_pos x))
        (by simpa only [constraintLog_eq] using hye)
    rw [objectiveLog_eq y (rootObjective_injective y hy), objectiveLog_eq x hx]
    exact Real.log_le_log hy (hmax y heq)
  obtain ⟨u, v, huv, heq⟩ := (show IsLocalExtrOn _ _ _ from Or.inr he).exists_multipliers_of_hasStrictFDerivAt_1d
    (constraintLog_deriv x) (objectiveLog_deriv x hx)
  have hnonzero : ∃ i, x i ≠ 0 := by
    by_contra! h
    have : rootProduct x = 1 := by simp [rootProduct, h]
    linarith
  have hv : v ≠ 0 := by
    intro hv
    obtain ⟨i, hi⟩ := hnonzero
    have e := congrArg (fun f : (Fin d → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) heq
    simp only [add_apply, smul_apply,
      zero_apply, smul_eq_mul, constraintGrad_single, hv,
      zero_mul, add_zero] at e
    have hu : u = 0 := (mul_eq_zero.mp e).resolve_right
      (div_ne_zero (mul_ne_zero (by norm_num) hi) (by positivity))
    exact huv (by simp [hu, hv])
  refine ⟨-u / v, fun i => ?_⟩
  have e := congrArg (fun f : (Fin d → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) heq
  simp only [add_apply, smul_apply,
    zero_apply, smul_eq_mul, constraintGrad_single,
    objectiveGrad_single] at e
  have hi : 1 + x i ^ 2 ≠ 0 := by positivity
  field_simp [hv, hi] at e ⊢
  nlinarith

private lemma offdiag_sum_swap {d : ℕ} (g : Fin d → Fin d → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, g j i := by
  apply Finset.sum_comm'
  intro i j
  simp [ne_comm]

private lemma multiplier_lower {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ)
    (hx : Function.Injective x) (l : ℝ)
    (he : ∀ i, 2 * (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
      l * x i / (1 + x i ^ 2)) : 2 * (d : ℝ) - 3 < l := by
  let t : Fin d → ℝ := fun i => x i * (1 + x i ^ 2)
  have h₁ : 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, t i / (x i - x j)) =
      l * ∑ i, x i ^ 2 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := he i
    have hi0 : 1 + x i ^ 2 ≠ 0 := by positivity
    rw [← Finset.mul_sum]
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    dsimp [t]
    field_simp [hi0] at h
    simp only [one_div] at h
    linear_combination x i * h
  have h₂ : 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, t i / (x i - x j)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (1 + x i ^ 2 + x i * x j + x j ^ 2) := by
    rw [two_mul]
    nth_rw 2 [offdiag_sum_swap]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : x i - x j ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm)
    rw [show x j - x i = -(x i - x j) by ring]
    dsimp [t]
    field_simp
    ring
  have h₃ : (∑ i, ∑ j ∈ Finset.univ.erase i, (1 + x i ^ 2 + x i * x j + x j ^ 2)) =
      (d : ℝ) * (d - 1) + (2 * (d : ℝ) - 3) * (∑ i, x i ^ 2) + (∑ i, x i) ^ 2 := by
    have hs (i : Fin d) (g : Fin d → ℝ) :
        ∑ j ∈ Finset.univ.erase i, g j = (∑ j, g j) - g i :=
      Finset.sum_erase_eq_sub (Finset.mem_univ i)
    simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← pow_two,
      Fintype.card_fin]
    ring
  have h := h₁.symm.trans (h₂.trans h₃)
  have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (by intros; positivity)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_contra! hl
  have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hs
  nlinarith [sq_nonneg (∑ i, x i)]

private noncomputable def spectralOp {K : Type*} [CommRing K]
    (d : ℕ) (a l : K) (f : K[X]) : K[X] :=
  (X ^ 2 + C (a ^ 2)) * f.derivative.derivative -
    C l * X * f.derivative + C ((d : K) * (l - d + 1)) * f

private lemma spectral_coeff {K : Type*} [CommRing K] (d : ℕ) (a l : K)
    (f : K[X]) (n : ℕ) :
    (spectralOp d a l f).coeff n =
      a ^ 2 * (((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K)) * f.coeff (n + 2) +
        ((n : K) - d) * ((n : K) + d - 1 - l) * f.coeff n := by
  simp only [spectralOp, add_mul, coeff_add, coeff_sub, coeff_C_mul,
    mul_assoc, coeff_X_pow_mul', coeff_derivative]
  rcases n with _ | _ | n
  · simp
    ring
  · simp [coeff_derivative]
    ring
  · simp [show n + 1 + 1 - 2 = n by omega, show 2 ≤ n + 1 + 1 by omega,
      Nat.cast_add, Nat.cast_one, coeff_derivative]
    ring

private lemma spectral_degree {K : Type*} [Field K] (d : ℕ) (hd : 0 < d)
    (a l : K) (f : K[X]) (hf : f.natDegree ≤ d) :
    (spectralOp d a l f).natDegree < d := by
  by_cases h : spectralOp d a l f = 0
  · simpa [h] using hd
  apply (natDegree_lt_iff_degree_lt h).mpr
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  rw [spectral_coeff]
  have h₁ : f.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases heq : n = d
  · subst n
    simp [h₁]
  · have h₂ : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h₁, h₂]

private lemma rootPolynomial_deriv2_root {d : ℕ} (x : Fin d → ℝ)
    (hx : Function.Injective x) (i : Fin d) :
    (rootPolynomial x).derivative.derivative.eval (x i) =
      2 * (rootPolynomial x).derivative.eval (x i) *
        ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
  let p : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  have hf : rootPolynomial x = (X - C (x i)) * p := rootPolynomial_factor x i
  have hp : p.derivative.eval (x i) =
      p.eval (x i) * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
    simp only [p, derivative_prod_finset, derivative_X_sub_C, mul_one,
      eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : x i - x j ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm)
    rw [← Finset.mul_prod_erase _ _ hj]
    field_simp
  rw [hf]
  simp only [derivative_mul, derivative_add, derivative_X_sub_C,
    zero_mul, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, hp]
  ring

private lemma multiplier_spectral {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ)
    (hx : Function.Injective x) (l : ℝ)
    (he : ∀ i, 2 * (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
      l * x i / (1 + x i ^ 2)) : spectralOp d 1 l (rootPolynomial x) = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i
    simp only [spectralOp, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      rootPolynomial_root, mul_zero, add_zero, one_pow, rootPolynomial_deriv2_root x hx]
    have h := he i
    have hi0 : 1 + x i ^ 2 ≠ 0 := by positivity
    field_simp [hi0] at h
    simp only [one_div] at h
    linear_combination (rootPolynomial x).derivative.eval (x i) * h
  · simpa using spectral_degree d (by omega) 1 l (rootPolynomial x)
      (by rw [rootPolynomial_degree])

private lemma spectral_recurrence {K : Type*} [Field K] (d : ℕ) (a l : K)
    (f : K[X]) (hf : spectralOp d a l f = 0) (n : ℕ) :
    a ^ 2 * (((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K)) * f.coeff (n + 2) =
      ((d : K) - n) * ((n : K) + d - 1 - l) * f.coeff n := by
  have h := congrArg (fun p : K[X] => p.coeff n) hf
  rw [spectral_coeff, coeff_zero] at h
  linear_combination h

private lemma spectral_next {K : Type*} [Field K] (d : ℕ) (hd : 0 < d)
    (a l : K) (f : K[X]) (hf : f.natDegree ≤ d) (he : spectralOp d a l f = 0) :
    (l - 2 * d + 2) * f.coeff (d - 1) = 0 := by
  have h := spectral_recurrence d a l f he (d - 1)
  have hc : f.coeff (d - 1 + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hc, mul_zero, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
  linear_combination h

private lemma spectral_unique {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (a l : K) (f g : K[X])
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hef : spectralOp d a l f = 0) (heg : spectralOp d a l g = 0)
    (htop : f.coeff d = g.coeff d) (hnext : f.coeff (d - 1) = g.coeff (d - 1))
    (hl : ∀ n, n + 2 ≤ d → (n : K) + d - 1 - l ≠ 0) : f = g := by
  have hc : ∀ n, n ≤ d → ∀ k, n ≤ k → f.coeff k = g.coeff k := by
    intro n hn
    induction hn using Nat.decreasingInduction with
    | self =>
      intro k hk
      by_cases h : k = d
      · simpa [h] using htop
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k),
          coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k)]
    | of_succ n hn ih =>
      intro k hk
      by_cases h : n + 1 ≤ k
      · exact ih k h
      have hkn : k = n := by omega
      subst k
      by_cases hnext' : n + 1 = d
      · simpa [show d - 1 = n by omega] using hnext
      have hn' : n + 2 ≤ d := by omega
      have hf' := spectral_recurrence d a l f hef n
      have hg' := spectral_recurrence d a l g heg n
      rw [ih (n + 2) (by omega)] at hf'
      have hnd : (d : K) - n ≠ 0 := by
        apply sub_ne_zero.mpr
        exact_mod_cast (show d ≠ n by omega)
      exact mul_left_cancel₀ (mul_ne_zero hnd (hl n hn')) (hf'.symm.trans hg')
  ext n
  exact hc 0 (Nat.zero_le _) n (Nat.zero_le _)

private lemma extremal_spectral {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (a l : K)
    (hl : ∀ j < d / 2, l - 2 * (d : K) + 2 * (j : K) + 3 ≠ 0) :
    spectralOp d a l (pseudoJacobi d a l) = 0 := by
  ext n
  rw [spectral_coeff, coeff_zero]
  by_cases hnd : d < n
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [extremal_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [extremal_degree]; omega)]
    ring
  have hnd : n ≤ d := by omega
  by_cases htop : n = d
  · subst n
    rw [coeff_eq_zero_of_natDegree_lt (by rw [extremal_degree]; omega)]
    simp
  by_cases hnext : n + 1 = d
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [extremal_degree]; omega),
      show n = d - 1 by omega, extremal_next d a l (by omega)]
    ring
  have hn : n + 2 ≤ d := by omega
  by_cases hpar : (d - n) % 2 = 0
  · let k := (d - n) / 2 - 1
    have hk : 2 * (k + 1) ≤ d := by dsimp [k]; omega
    have hn₀ : n = d - 2 * (k + 1) := by dsimp [k]; omega
    have hn₂ : n + 2 = d - 2 * k := by dsimp [k]; omega
    rw [hn₂, extremal_coeff d a l k (by omega), hn₀,
      extremal_coeff d a l (k + 1) (by omega)]
    have hrec := weight_recurrence d l k (hl k (by omega))
    have hncast : ((d - 2 * (k + 1) : ℕ) : K) = (d : K) - (2 * (k : K) + 2) := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    have hc₁ : ((d - 2 * k : ℕ) : K) = (d : K) - 2 * (k : K) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ d)]
      push_cast
      rfl
    have hc₂ : ((d - 2 * k - 1 : ℕ) : K) = (d : K) - 2 * (k : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d - 2 * k), hc₁, Nat.cast_one]
    rw [hc₁, hc₂] at hrec
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hrec
    rw [← hn₂, ← hn₀]
    have hncast' : (n : K) = (d : K) - (2 * (k : K) + 2) := by rw [hn₀]; exact hncast
    simp only [Nat.cast_add, Nat.cast_ofNat, hncast', pow_succ,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    linear_combination -((-1 : K) ^ k * a ^ (2 * k) * a ^ 2) * hrec
  · have hnzero : (pseudoJacobi d a l).coeff n = 0 := by
      apply extremal_coeff_zero
      intro k hk
      omega
    have hnzero₂ : (pseudoJacobi d a l).coeff (n + 2) = 0 := by
      apply extremal_coeff_zero
      intro k hk
      omega
    rw [hnzero, hnzero₂]
    ring

private lemma spectral_classify {d : ℕ} (hd : 2 ≤ d) (l : ℝ)
    (hl : 2 * (d : ℝ) - 3 < l) (hne : l ≠ 2 * d - 2)
    (f : ℝ[X]) (hf : f.Monic) (hdeg : f.natDegree = d)
    (he : spectralOp d 1 l f = 0) : f = pseudoJacobi d 1 l := by
  apply spectral_unique d 1 l f (pseudoJacobi d 1 l) hdeg.le (extremal_degree_le _ _ _) he
  · apply extremal_spectral
    intro j hj
    have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  · rw [extremal_top, ← hdeg]
    exact hf.coeff_natDegree
  · rw [extremal_next d 1 l (by omega)]
    exact (mul_eq_zero.mp (spectral_next d (by omega) 1 l f hdeg.le he)).resolve_left
      (by intro h; apply hne; linarith)
  · intro n hn
    have hn' : (n : ℝ) + 2 ≤ d := by exact_mod_cast hn
    linarith

private lemma rootPolynomial_eval_I {d : ℕ} (x : Fin d → ℝ) :
    ‖(rootPolynomial x).eval₂ Complex.ofRealHom Complex.I‖ ^ 2 = rootProduct x := by
  simp only [rootPolynomial, eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C,
    Complex.ofRealHom, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private lemma extremal_eval_I (d : ℕ) (l : ℝ) :
    (pseudoJacobi d (1 : ℝ) l).eval₂ Complex.ofRealHom Complex.I =
      Complex.I ^ d * (pseudoJacobiWeightSum d l : ℂ) := by
  simp only [pseudoJacobi, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_X, Complex.ofRealHom, one_pow, mul_one, pseudoJacobiWeightSum,
    Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ d := by
    have : k < d / 2 + 1 := Finset.mem_range.mp hk
    omega
  change (((-1 : ℝ) ^ k * pseudoJacobiWeight d l k : ℝ) : ℂ) * Complex.I ^ (d - 2 * k) = _
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  have h : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by rw [pow_mul, Complex.I_sq]
  calc
    _ = (Complex.I ^ (2 * k) * Complex.I ^ (d - 2 * k)) * ((pseudoJacobiWeight d l k : ℝ) : ℂ) := by
      rw [h]
      ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk']

private lemma weight_pos (d : ℕ) (l : ℝ) (hl : 2 * (d : ℝ) - 3 < l)
    (k : ℕ) (hk : k ≤ d / 2) : 0 < pseudoJacobiWeight d l k := by
  unfold pseudoJacobiWeight
  apply div_pos
  · apply mul_pos
    · exact_mod_cast Nat.choose_pos (show 2 * k ≤ d by omega)
    · apply Finset.prod_pos
      intro j hj
      positivity
  · apply Finset.prod_pos
    intro j hj
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith

private lemma value_pos (d : ℕ) (l : ℝ) (hl : 2 * (d : ℝ) - 3 < l) :
    0 < pseudoJacobiWeightSum d l := by
  apply Finset.sum_pos
  · intro k hk
    exact weight_pos d l hl k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private lemma extremal_norm_eval_I (d : ℕ) (l : ℝ) (hl : 2 * (d : ℝ) - 3 < l) :
    ‖(pseudoJacobi d (1 : ℝ) l).eval₂ Complex.ofRealHom Complex.I‖ =
      pseudoJacobiWeightSum d l := by
  rw [extremal_eval_I, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (value_pos d l hl)]

private lemma spectral_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (d : ℕ) (a l : K) (f : K[X]) :
    (spectralOp d a l f).map φ = spectralOp d (φ a) (φ l) (f.map φ) := by
  simp [spectralOp, derivative_map]

private lemma spectral_add {K : Type*} [Field K] (d : ℕ) (a l : K) (f g : K[X]) :
    spectralOp d a l (f + g) = spectralOp d a l f + spectralOp d a l g := by
  simp only [spectralOp, derivative_add]
  ring

private lemma spectral_C_mul {K : Type*} [Field K] (d : ℕ) (a l c : K) (f : K[X]) :
    spectralOp d a l (C c * f) = C c * spectralOp d a l f := by
  simp only [spectralOp, derivative_C_mul]
  ring

private lemma endpoint_power (d : ℕ) (hd : 2 ≤ d) (z : ℂ) (hz : z ^ 2 = -1) :
    spectralOp d 1 (2 * (d : ℂ) - 2) ((X + C z) ^ d) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hn₁ : 2 + n - 1 = n + 1 := by omega
  have hn₂ : 2 + n - 1 - 1 = n := by omega
  simp only [spectralOp, derivative_X_add_C_pow, derivative_C_mul, hn₁,
    derivative_X_add_C_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, one_pow]
  have hz' : (C z : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, hz]; simp
  rw [show 2 + n = n + 2 by omega, pow_add]
  simp only [pow_succ]
  simp only [map_add, map_mul, map_sub, map_ofNat, map_one, map_natCast]
  linear_combination ((n : ℂ[X]) + 2) * ((n : ℂ[X]) + 1) * (X + C z) ^ n * hz'

private noncomputable def endpointPolynomial (d : ℕ) (b : ℝ) : ℂ[X] :=
  C ((1 - Complex.I * (b : ℂ) / (d : ℂ)) / 2) * (X + C Complex.I) ^ d +
  C ((1 + Complex.I * (b : ℂ) / (d : ℂ)) / 2) * (X + C (-Complex.I)) ^ d

private lemma endpoint_degree_le (d : ℕ) (b : ℝ) : (endpointPolynomial d b).natDegree ≤ d := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by rw [natDegree_X_add_C]; omega))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by rw [natDegree_X_add_C]; omega))

private lemma endpoint_top (d : ℕ) (b : ℝ) : (endpointPolynomial d b).coeff d = 1 := by
  simp only [endpointPolynomial, coeff_add, coeff_C_mul, coeff_X_add_C_pow,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  ring

private lemma endpoint_next (d : ℕ) (hd : 0 < d) (b : ℝ) :
    (endpointPolynomial d b).coeff (d - 1) = b := by
  have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : d.choose (d - 1) = d := by
    rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  simp only [endpointPolynomial, coeff_add, coeff_C_mul, coeff_X_add_C_pow,
    Nat.sub_sub_self (by omega : 1 ≤ d), pow_one, hc]
  field_simp
  linear_combination -2 * (b : ℂ) * Complex.I_sq

private lemma endpoint_spectral (d : ℕ) (hd : 2 ≤ d) (b : ℝ) :
    spectralOp d 1 (2 * (d : ℂ) - 2) (endpointPolynomial d b) = 0 := by
  rw [endpointPolynomial, spectral_add, spectral_C_mul, spectral_C_mul,
    endpoint_power d hd Complex.I Complex.I_sq,
    endpoint_power d hd (-Complex.I) (by simp)]
  simp

private lemma endpoint_classify (d : ℕ) (hd : 2 ≤ d) (f : ℝ[X]) (hf : f.Monic)
    (hdeg : f.natDegree = d) (he : spectralOp d 1 (2 * (d : ℝ) - 2) f = 0) :
    f.map Complex.ofRealHom = endpointPolynomial d (f.coeff (d - 1)) := by
  apply spectral_unique d 1 (2 * (d : ℂ) - 2) _ _
    (by simpa using hdeg.le) (endpoint_degree_le _ _)
  · have h := congrArg (Polynomial.map Complex.ofRealHom) he
    simpa [spectral_map, map_ofNat] using h
  · exact endpoint_spectral d hd _
  · rw [coeff_map, endpoint_top, ← hdeg, hf.coeff_natDegree]
    rfl
  · rw [coeff_map, endpoint_next d (by omega)]
    rfl
  · intro n hn
    have h : (n : ℂ) + d - 1 - (2 * d - 2) = -((d - n - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d - n), Nat.cast_sub (by omega : n ≤ d)]
      push_cast
      ring
    rw [h]
    exact neg_ne_zero.mpr (by exact_mod_cast (show d - n - 1 ≠ 0 by omega))

private lemma endpoint_zero_eq (d : ℕ) (hd : 2 ≤ d) :
    endpointPolynomial d 0 = (pseudoJacobi d (1 : ℝ) (2 * d - 2)).map Complex.ofRealHom := by
  have h := endpoint_classify d hd (pseudoJacobi d 1 (2 * d - 2))
    (extremal_monic _ _ _) (extremal_degree _ _ _) (extremal_spectral d 1 (2 * (d : ℝ) - 2) (by
      intro j hj
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith))
  rw [extremal_next d 1 (2 * (d : ℝ) - 2) (by omega)] at h
  exact h.symm

private lemma endpoint_eval (d : ℕ) (hd : 0 < d) (b : ℝ) :
    (endpointPolynomial d b).eval Complex.I =
      Complex.I ^ d * (2 : ℂ) ^ (d - 1) * (1 - Complex.I * (b : ℂ) / d) := by
  simp only [endpointPolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    add_neg_cancel, zero_pow hd.ne', mul_zero, add_zero]
  rw [← two_mul, mul_pow]
  have ht : (2 : ℂ) ^ d = 2 ^ (d - 1) * 2 := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [ht]
  ring

private lemma endpoint_norm_sq (d : ℕ) (hd : 0 < d) (b : ℝ) :
    ‖(endpointPolynomial d b).eval Complex.I‖ ^ 2 =
      ((2 : ℝ) ^ (d - 1)) ^ 2 * (1 + (b / (d : ℝ)) ^ 2) := by
  rw [endpoint_eval d hd, norm_mul, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul, mul_pow]
  norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.normSq_natCast]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private lemma value_endpoint (d : ℕ) (hd : 2 ≤ d) :
    pseudoJacobiWeightSum d (2 * d - 2) = (2 : ℝ) ^ (d - 1) := by
  have h := endpoint_norm_sq d (by omega) 0
  rw [endpoint_zero_eq d hd, eval_map, extremal_norm_eval_I d _ (by linarith)] at h
  simp only [zero_div, zero_pow (by omega : 2 ≠ 0), add_zero, mul_one] at h
  nlinarith [value_pos d (2 * d - 2) (by linarith), pow_pos (by norm_num : (0 : ℝ) < 2) (d - 1)]

private lemma endpoint_small (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ)
    (hm : rootProduct x ≤ ((2 : ℝ) ^ (d - 1)) ^ 2)
    (he : spectralOp d 1 (2 * (d : ℝ) - 2) (rootPolynomial x) = 0) :
    rootPolynomial x = pseudoJacobi d 1 (2 * (d : ℝ) - 2) := by
  have h := endpoint_classify d hd (rootPolynomial x) (rootPolynomial_monic x)
    (rootPolynomial_degree x) he
  have hn := endpoint_norm_sq d (by omega) ((rootPolynomial x).coeff (d - 1))
  rw [← h, eval_map, rootPolynomial_eval_I] at hn
  have hp : 0 < ((2 : ℝ) ^ (d - 1)) ^ 2 := by positivity
  have hb : (rootPolynomial x).coeff (d - 1) = 0 := by
    have hz : ((rootPolynomial x).coeff (d - 1) / (d : ℝ)) ^ 2 = 0 := by
      have := sq_nonneg ((rootPolynomial x).coeff (d - 1) / (d : ℝ))
      nlinarith
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hz)).resolve_right hd0
  rw [hb, endpoint_zero_eq d hd] at h
  exact (Polynomial.map_injective _ Complex.ofReal_injective) h

private lemma value_strictAnti (d : ℕ) (hd : 2 ≤ d) :
    StrictAntiOn (pseudoJacobiWeightSum d) (Set.Ioi (2 * (d : ℝ) - 3)) := by
  intro l hl r hr hlr
  change 2 * (d : ℝ) - 3 < l at hl
  change 2 * (d : ℝ) - 3 < r at hr
  apply Finset.sum_lt_sum
  · intro k hk
    by_cases hk0 : k = 0
    · simp [hk0, weight_zero]
    have hk' : k ≤ d / 2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    apply le_of_lt
    unfold pseudoJacobiWeight
    apply div_lt_div_of_pos_left
    · apply mul_pos
      · exact_mod_cast Nat.choose_pos (show 2 * k ≤ d by omega)
      · exact Finset.prod_pos (by intro j hj; positivity)
    · exact Finset.prod_pos (by intro j hj; have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith)
    · apply Finset.prod_lt_prod_of_nonempty₀
      · intro j hj
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      · intro j hj
        linarith
      · exact ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pseudoJacobiWeight, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_zero, mul_zero, add_zero, Nat.reduceAdd, Nat.cast_one,
      mul_one, one_mul]
    apply div_lt_div_of_pos_left
    · exact_mod_cast Nat.choose_pos hd
    · linarith
    · linarith

private lemma normalized_extremal (d : ℕ) (hd : 2 ≤ d) (m : ℝ)
    (hm : 1 < m) (hm' : m ≤ (2 : ℝ) ^ (d - 1)) :
    ∃ l : ℝ, 2 * d - 2 ≤ l ∧ pseudoJacobiWeightSum d l = m ∧
      (∀ r : ℝ, 2 * d - 2 ≤ r → pseudoJacobiWeightSum d r = m → r = l) ∧
      ∃ x : Fin d → ℝ, rootProduct x = m ^ 2 ∧ Function.Injective x ∧
        rootPolynomial x = pseudoJacobi d 1 l ∧
        ∀ y : Fin d → ℝ, rootProduct y = m ^ 2 →
          rootObjective y ≤ rootObjective x ∧
          (rootObjective y = rootObjective x ↔ rootPolynomial y = pseudoJacobi d 1 l) := by
  have classify (x : Fin d → ℝ) (hxv : rootProduct x = m ^ 2) (hxi : Function.Injective x)
      (hmax : ∀ y : Fin d → ℝ, rootProduct y = m ^ 2 → rootObjective y ≤ rootObjective x) :
      ∃ l : ℝ, 2 * d - 2 ≤ l ∧ pseudoJacobiWeightSum d l = m ∧
        rootPolynomial x = pseudoJacobi d 1 l := by
    obtain ⟨l, he⟩ := multiplier_equations x hxi (by rw [hxv]; nlinarith)
      (fun y hy => hmax y (hy.trans hxv))
    have hl := multiplier_lower hd x hxi l he
    have hs := multiplier_spectral hd x hxi l he
    by_cases heq : l = 2 * d - 2
    · subst l
      have hf := endpoint_small d hd x (by rw [hxv]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (d - 1)]) hs
      have hv : pseudoJacobiWeightSum d (2 * d - 2) = m := by
        have h := rootPolynomial_eval_I x
        rw [hxv, hf, extremal_norm_eval_I d _ hl] at h
        nlinarith [value_pos d _ hl]
      exact ⟨_, le_rfl, hv, hf⟩
    · have hf := spectral_classify hd l hl heq (rootPolynomial x)
        (rootPolynomial_monic x) (rootPolynomial_degree x) hs
      have hv : pseudoJacobiWeightSum d l = m := by
        have h := rootPolynomial_eval_I x
        rw [hxv, hf, extremal_norm_eval_I d l hl] at h
        nlinarith [value_pos d l hl]
      have hbound : 2 * (d : ℝ) - 2 ≤ l := by
        by_contra! hb
        have h := value_strictAnti d hd hl (by change 2 * (d : ℝ) - 3 < 2 * d - 2; linarith) hb
        rw [value_endpoint d hd, hv] at h
        linarith
      exact ⟨l, hbound, hv, hf⟩
  obtain ⟨x, hx, hxi, hmax⟩ := exists_rootMaximum d (by omega) m hm
  obtain ⟨l, hl, hv, hf⟩ := classify x hx hxi hmax
  have unique (r : ℝ) (hr : 2 * d - 2 ≤ r) (hrv : pseudoJacobiWeightSum d r = m) : r = l :=
    (value_strictAnti d hd).injOn (by change 2 * (d : ℝ) - 3 < r; linarith)
      (by change 2 * (d : ℝ) - 3 < l; linarith) (hrv.trans hv.symm)
  refine ⟨l, hl, hv, unique, x, hx, hxi, hf, fun y hy => ⟨hmax y hy, ?_⟩⟩
  constructor
  · intro heq
    have hyi := rootObjective_injective y (by rw [heq]; exact rootObjective_pos x hxi)
    obtain ⟨r, hr, hrv, hrf⟩ := classify y hy hyi (fun z hz => (hmax z hz).trans_eq heq.symm)
    rwa [unique r hr hrv] at hrf
  · intro h
    have hpoly : rootPolynomial y = rootPolynomial x := h.trans hf.symm
    have hres (z : Fin d → ℝ) :
        rootObjective z = ((rootPolynomial z).resultant (rootPolynomial z).derivative d (d - 1)) ^ 2 := by
      have hdeg : (rootPolynomial z).derivative.natDegree ≤ d - 1 := by
        simpa only [rootPolynomial_degree] using natDegree_derivative_le (rootPolynomial z)
      have hr := resultant_prod_left Finset.univ (fun i => X - C (z i))
        (rootPolynomial z).derivative (d - 1) (by simp) hdeg
      change (rootPolynomial z).resultant _ (rootPolynomial z).natDegree _ = _ at hr
      rw [rootPolynomial_degree] at hr
      rw [hr]
      simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg,
        rootPolynomial_deriv_root, rootObjective, Finset.prod_pow]
    rw [hres, hres, hpoly]

private noncomputable def pairDiscriminant {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → K) : K := ∏ i, ∏ j ∈ Finset.Iio i, (x i - x j) ^ 2

private lemma offdiag_product {K : Type*} [CommRing K] {d : ℕ} (x : Fin d → K) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (x i - x j)) =
      (-1) ^ (d * (d - 1) / 2) * pairDiscriminant x := by
  have herase (i : Fin d) : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    omega
  have hdis (i : Fin d) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (Finset.mem_Iio.mp hj).not_gt (Finset.mem_Ioi.mp hj')
  simp only [herase, Finset.prod_union (hdis _), Finset.prod_mul_distrib]
  have hswap : (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
      ∏ i, ∏ j ∈ Finset.Iio i, (x j - x i) := by
    apply Finset.prod_comm'
    intro i j
    simp
  rw [hswap]
  have hn (i : Fin d) : (∏ j ∈ Finset.Iio i, (x j - x i)) =
      (-1 : K) ^ (i : ℕ) * ∏ j ∈ Finset.Iio i, (x i - x j) := by
    calc
      _ = ∏ j ∈ Finset.Iio i, ((-1 : K) * (x i - x j)) := by
        apply Finset.prod_congr rfl
        intros
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  simp_rw [hn, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i : Fin d, (i : ℕ)) = d * (d - 1) / 2 := by
    convert Finset.sum_range_id d using 1
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d
  rw [hsum]
  simp only [pairDiscriminant, Finset.prod_pow]
  ring

private lemma root_discriminant {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 0 < d) (x : Fin d → K) :
    (rootPolynomial x).discr = pairDiscriminant x := by
  have hp := rootPolynomial_monic x
  have hdeg : (rootPolynomial x).derivative.natDegree ≤ d - 1 := by
    simpa only [rootPolynomial_degree] using natDegree_derivative_le (rootPolynomial x)
  have hr := resultant_prod_left Finset.univ (fun i => X - C (x i))
    (rootPolynomial x).derivative (d - 1) (by simp) hdeg
  change (rootPolynomial x).resultant _ (rootPolynomial x).natDegree _ = _ at hr
  have he := resultant_deriv (f := rootPolynomial x) (by
    rw [← natDegree_pos_iff_degree_pos, rootPolynomial_degree]
    exact hd)
  rw [rootPolynomial_degree] at hr he
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg,
    rootPolynomial_deriv_root, offdiag_product] at hr
  rw [he, hp.leadingCoeff, mul_one] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hr

private lemma root_discriminant_nonneg {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    0 ≤ (rootPolynomial x).discr := by
  rw [root_discriminant hd]
  exact Finset.prod_nonneg (by intro i hi; exact Finset.prod_nonneg (by intros; positivity))

private lemma root_discriminant_square {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (rootPolynomial x).discr ^ 2 = rootObjective x := by
  have he := resultant_deriv (f := rootPolynomial x) (by
    rw [← natDegree_pos_iff_degree_pos, rootPolynomial_degree]
    exact hd)
  have hdeg : (rootPolynomial x).derivative.natDegree ≤ d - 1 := by
    simpa only [rootPolynomial_degree] using natDegree_derivative_le (rootPolynomial x)
  have hr := resultant_prod_left Finset.univ (fun i => X - C (x i))
    (rootPolynomial x).derivative (d - 1) (by simp) hdeg
  change (rootPolynomial x).resultant _ (rootPolynomial x).natDegree _ = _ at hr
  rw [rootPolynomial_degree] at hr he
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg,
    rootPolynomial_deriv_root] at hr
  rw [he, (rootPolynomial_monic x).leadingCoeff, mul_one] at hr
  have h := congrArg (fun r : ℝ => r ^ 2) hr
  simpa [rootObjective, Finset.prod_pow, mul_pow, ← pow_mul,
    mul_comm (d * (d - 1) / 2) 2] using h

private lemma derivative_scale {K : Type*} [Field K] [CharZero K] (f : K[X]) (a : K) :
    (f.scaleRoots a).derivative = f.derivative.scaleRoots a := by
  ext n
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative]
  rw [show f.natDegree - 1 - n = f.natDegree - (n + 1) by omega]
  ring

private lemma monic_discr_scale {K : Type*} [Field K] [CharZero K]
    (f : K[X]) (hf : f.Monic) (hd : 0 < f.natDegree) (a : K) :
    (f.scaleRoots a).discr = a ^ (f.natDegree * (f.natDegree - 1)) * f.discr := by
  have h₁ := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hd)
  have h₂ := resultant_deriv (f := f.scaleRoots a) (by
    rw [← natDegree_pos_iff_degree_pos, natDegree_scaleRoots]
    exact hd)
  have hr := resultant_scaleRoots f f.derivative a
  rw [derivative_scale, natDegree_scaleRoots, (monic_scaleRoots_iff a).mpr hf |>.leadingCoeff,
    mul_one] at h₂
  simp only [natDegree_scaleRoots, natDegree_derivative] at hr
  rw [hr, h₁, hf.leadingCoeff, mul_one] at h₂
  apply mul_left_cancel₀ (a := (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [← h₂]
  ring

private lemma split_root_representation {K : Type*} [Field K] (f : K[X]) (hf : f.Monic)
    (hs : f.Splits) {d : ℕ} (hd : f.natDegree = d) :
    ∃ x : Fin d → K, f = rootPolynomial x := by
  classical
  have hc : Fintype.card f.roots = d := by rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots, hd]
  let e : Fin d ≃ f.roots := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => ((e i : f.roots) : K), ?_⟩
  calc
    f = (f.roots.map (fun z => X - C z)).prod := hs.eq_prod_roots_of_monic hf
    _ = ∏ z : f.roots, (X - C (z : K)) := by
      exact congrArg Multiset.prod (Multiset.map_univ_comp_coe f.roots (fun z : K => X - C z)).symm
    _ = rootPolynomial (fun i => ((e i : f.roots) : K)) := by
      exact (e.prod_comp (fun z : f.roots => X - C (z : K))).symm

private lemma rootPolynomial_scale {K : Type*} [Field K] {d : ℕ}
    (x : Fin d → K) (a : K) :
    (rootPolynomial x).scaleRoots a = rootPolynomial (fun i => a * x i) := by
  classical
  unfold rootPolynomial
  have hprod (s : Finset (Fin d)) :
      (∏ i ∈ s, (X - C (x i))).scaleRoots a = ∏ i ∈ s, (X - C (a * x i)) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, mul_scaleRoots_of_noZeroDivisors, ih,
        X_sub_C_scaleRoots, Finset.prod_insert hi, mul_comm (x i) a]
  exact hprod _

private lemma real_extremal (d : ℕ) (hd : 2 ≤ d) (a m : ℝ) (ha : 0 < a)
    (hm : a ^ d < m) (hm' : m ≤ (2 : ℝ) ^ (d - 1) * a ^ d) :
    ∃ l : ℝ, 2 * d - 2 ≤ l ∧ pseudoJacobiWeightSum d l = m / a ^ d ∧
      (∀ r : ℝ, 2 * d - 2 ≤ r → pseudoJacobiWeightSum d r = m / a ^ d → r = l) ∧
      (pseudoJacobi d a l).Splits ∧
      ‖(pseudoJacobi d a l).eval₂ Complex.ofRealHom ((a : ℂ) * Complex.I)‖ = m ∧
      ∀ f : ℝ[X], f.Monic → f.natDegree = d → f.Splits →
        ‖f.eval₂ Complex.ofRealHom ((a : ℂ) * Complex.I)‖ = m →
          f.discr ≤ (pseudoJacobi d a l).discr ∧
          (f.discr = (pseudoJacobi d a l).discr ↔ f = pseudoJacobi d a l) := by
  have had : 0 < a ^ d := pow_pos ha _
  obtain ⟨l, hl, hv, hu, x, hx, hxi, hxf, hmax⟩ := normalized_extremal d hd (m / a ^ d)
    ((lt_div_iff₀ had).mpr (by simpa using hm))
    ((div_le_iff₀ had).mpr hm')
  have hg : (rootPolynomial x).scaleRoots a = pseudoJacobi d a l := by
    rw [hxf, extremal_scale]
  have hgeval : ‖(pseudoJacobi d a l).eval₂ Complex.ofRealHom ((a : ℂ) * Complex.I)‖ = m := by
    rw [← hg]
    change ‖(rootPolynomial x).scaleRoots a |>.eval₂ Complex.ofRealHom (Complex.ofRealHom a * Complex.I)‖ = m
    rw [scaleRoots_eval₂_mul, rootPolynomial_degree]
    change ‖(a : ℂ) ^ d * (rootPolynomial x).eval₂ Complex.ofRealHom Complex.I‖ = m
    rw [norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hxf,
      extremal_norm_eval_I d l (by linarith), hv]
    exact mul_div_cancel₀ m had.ne'
  refine ⟨l, hl, hv, hu, ?_, hgeval, ?_⟩
  · rw [← hg]
    exact (rootPolynomial_splits x).scaleRoots a
  · intro f hf hdeg hs heval
    obtain ⟨z, rfl⟩ := split_root_representation f hf hs hdeg
    let y : Fin d → ℝ := fun i => z i / a
    have hyf : (rootPolynomial y).scaleRoots a = rootPolynomial z := by
      rw [rootPolynomial_scale]
      congr 1
      funext i
      exact mul_div_cancel₀ _ ha.ne'
    have hyn : ‖(rootPolynomial y).eval₂ Complex.ofRealHom Complex.I‖ = m / a ^ d := by
      rw [← hyf] at heval
      change ‖(rootPolynomial y).scaleRoots a |>.eval₂ Complex.ofRealHom (Complex.ofRealHom a * Complex.I)‖ = m at heval
      rw [scaleRoots_eval₂_mul, rootPolynomial_degree] at heval
      change ‖(a : ℂ) ^ d * (rootPolynomial y).eval₂ Complex.ofRealHom Complex.I‖ = m at heval
      rw [norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at heval
      exact (eq_div_iff had.ne').mpr (by nlinarith [heval])
    have hyv : rootProduct y = (m / a ^ d) ^ 2 := by rw [← rootPolynomial_eval_I y, hyn]
    obtain ⟨hle, heq⟩ := hmax y hyv
    have hd0 : 0 < d := by omega
    have hxnon := root_discriminant_nonneg hd0 x
    have hynon := root_discriminant_nonneg hd0 y
    have hdisc : (rootPolynomial y).discr ≤ (rootPolynomial x).discr := by
      rw [← root_discriminant_square hd0 y, ← root_discriminant_square hd0 x] at hle
      nlinarith
    have hscale : 0 < a ^ (d * (d - 1)) := pow_pos ha _
    have hdY := monic_discr_scale (rootPolynomial y) (rootPolynomial_monic y)
      (by rw [rootPolynomial_degree]; exact hd0) a
    have hdX := monic_discr_scale (rootPolynomial x) (rootPolynomial_monic x)
      (by rw [rootPolynomial_degree]; exact hd0) a
    rw [rootPolynomial_degree, hyf] at hdY
    rw [rootPolynomial_degree, hg] at hdX
    refine ⟨?_, ?_⟩
    · rw [hdY, hdX]
      exact mul_le_mul_of_nonneg_left hdisc hscale.le
    · constructor
      · intro h
        rw [hdY, hdX] at h
        have hdEq := mul_left_cancel₀ hscale.ne' h
        have hoEq : rootObjective y = rootObjective x := by
          rw [← root_discriminant_square hd0 y, ← root_discriminant_square hd0 x, hdEq]
        have hp := heq.mp hoEq
        rw [← hyf, hp, extremal_scale]
      · intro h
        rw [h]

private lemma spectral_derivative {K : Type*} [Field K]
    (d : ℕ) (hd : 0 < d) (a l : K) (f : K[X]) (hf : spectralOp d a l f = 0) :
    spectralOp (d - 1) a (l - 2) f.derivative = 0 := by
  have h := congrArg derivative hf
  simp only [spectralOp, derivative_add, derivative_sub, derivative_mul, derivative_X_sq,
    derivative_C, add_zero, zero_mul, zero_add, derivative_X, mul_one, derivative_zero] at h ⊢
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, map_one]
  simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, map_one] at h
  linear_combination h

private lemma extremal_derivative (d : ℕ) (hd : 2 ≤ d) (l : ℂ)
    (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    (pseudoJacobi d 1 l).derivative = C (d : ℂ) * pseudoJacobi (d - 1) 1 (l - 2) := by
  have hden : ∀ j < d / 2, l - 2 * (d : ℂ) + 2 * (j : ℂ) + 3 ≠ 0 := by
    intro j hj h
    apply hl (2 * d - 2 * j - 3)
    push_cast
    linear_combination h
  have hden' : ∀ j < (d - 1) / 2,
      l - 2 - 2 * ((d - 1 : ℕ) : ℂ) + 2 * (j : ℂ) + 3 ≠ 0 := by
    intro j hj
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    convert hden j (by omega) using 1
    ring
  apply spectral_unique (d - 1) 1 (l - 2)
  · rw [natDegree_derivative, extremal_degree]
  · exact (natDegree_C_mul_le _ _).trans (extremal_degree_le _ _ _)
  · exact spectral_derivative d (by omega) 1 l _ (extremal_spectral d 1 l hden)
  · rw [spectral_C_mul, extremal_spectral (d - 1) 1 (l - 2) hden', mul_zero]
  · rw [coeff_derivative, show d - 1 + 1 = d by omega, extremal_top, one_mul,
      coeff_C_mul, extremal_top, mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  · rw [coeff_derivative, show d - 1 - 1 + 1 = d - 1 by omega,
      extremal_next d 1 l (by omega), zero_mul, coeff_C_mul,
      extremal_next (d - 1) 1 (l - 2) (by omega), mul_zero]
  · intro n hn he
    apply hl ((n : ℤ) + d)
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at he
    push_cast
    linear_combination -he

private lemma extremal_parity {K : Type*} [Field K] (d : ℕ) (a l z : K) :
    (pseudoJacobi d a l).eval (-z) = (-1) ^ d * (pseudoJacobi d a l).eval z := by
  simp only [pseudoJacobi, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ d := by
    have := Finset.mem_range.mp hk
    omega
  have hsign : (-1 : K) ^ d = (-1 : K) ^ (d - 2 * k) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk', pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign]
  rw [neg_pow z]
  ring

private lemma extremal_one {K : Type*} [Field K] (a l : K) :
    pseudoJacobi 1 a l = X := by
  simp [pseudoJacobi, weight_zero]

private lemma extremal_zero {K : Type*} [Field K] (a l : K) :
    pseudoJacobi 0 a l = 1 := by
  simp [pseudoJacobi, weight_zero]

private noncomputable def rawValue (d : ℕ) (l : ℂ) : ℂ :=
  ∏ j ∈ Finset.range d, (l - 2 * (j : ℂ)) / (l - d + 1 - (j : ℂ))

private noncomputable def rawDisc (d : ℕ) (l : ℂ) : ℂ :=
  (∏ k ∈ Finset.Icc 1 d, (k : ℂ) ^ k) *
    (∏ j ∈ Finset.range d, (l - 2 * (j : ℂ)) ^ (2 * j)) /
    ∏ j ∈ Finset.range d, (l - d + 1 - (j : ℂ)) ^ (d + j - 1)

private lemma generic_shift (l : ℂ) (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    ∀ r : ℤ, l - 2 ≠ (r : ℂ) := by
  intro r hr
  apply hl (r + 2)
  push_cast
  linear_combination hr

private lemma generic_sub (l : ℂ) (hl : ∀ r : ℤ, l ≠ (r : ℂ)) (d j : ℕ) :
    l - d + 1 - j ≠ 0 := by
  intro h
  apply hl ((d : ℤ) - 1 + j)
  push_cast
  linear_combination h

private lemma generic_even_sub (l : ℂ) (hl : ∀ r : ℤ, l ≠ (r : ℂ)) (j : ℕ) :
    l - 2 * (j : ℂ) ≠ 0 := by
  intro h
  apply hl (2 * (j : ℤ))
  push_cast
  linear_combination h

private lemma generic_den (d : ℕ) (l : ℂ) (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    ∀ j < d / 2, l - 2 * d + 2 * (j : ℂ) + 3 ≠ 0 := by
  intro j hj h
  apply hl (2 * (d : ℤ) - 2 * j - 3)
  push_cast
  linear_combination h

private lemma rawValue_recurrence (d : ℕ) (l : ℂ) :
    rawValue (d + 1) l = l / (l - d) * rawValue d (l - 2) := by
  rw [rawValue, Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  have h : l - ((d : ℂ) + 1) + 1 = l - d := by ring
  rw [h, mul_comm]
  congr 1
  unfold rawValue
  apply Finset.prod_congr rfl
  intro j hj
  congr 1 <;> ring

private lemma extremal_eval_generic (d : ℕ) (l : ℂ) (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    (pseudoJacobi d 1 l).eval Complex.I = Complex.I ^ d * rawValue d l := by
  induction d generalizing l with
  | zero => simp [extremal_zero, rawValue]
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      have hl0 : l ≠ 0 := by simpa using hl 0
      simp [extremal_one, rawValue, hl0]
    have hd' : 2 ≤ d + 1 := by omega
    have h := congrArg (fun p : ℂ[X] => p.eval Complex.I)
      (extremal_spectral (d + 1) 1 l (generic_den (d + 1) l hl))
    simp only [spectralOp, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      Complex.I_sq, one_pow, neg_add_cancel, zero_mul, eval_zero] at h
    rw [extremal_derivative (d + 1) hd' l hl, Nat.add_sub_cancel,
      eval_mul, eval_C, ih (l - 2) (generic_shift l hl)] at h
    have hd0 : ((d + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    have hs0 : l - (d : ℂ) ≠ 0 := by
      convert generic_sub l hl (d + 1) 0 using 1
      push_cast
      ring
    have heq : (l - (d : ℂ)) * (pseudoJacobi (d + 1) 1 l).eval Complex.I =
        l * Complex.I * (Complex.I ^ d * rawValue d (l - 2)) := by
      apply mul_left_cancel₀ (a := ((d + 1 : ℕ) : ℂ)) hd0
      push_cast at h ⊢
      linear_combination h
    rw [rawValue_recurrence, pow_succ]
    apply (mul_left_cancel₀ (a := l - d) hs0)
    field_simp
    linear_combination heq

private lemma extremal_discr_recurrence (d : ℕ) (hd : 2 ≤ d) (l : ℂ)
    (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    (pseudoJacobi d 1 l).discr =
      (d : ℂ) ^ d * (rawValue (d - 1) (l - 2)) ^ 2 /
        (l - d + 1) ^ (d - 1) * (pseudoJacobi (d - 1) 1 (l - 2)).discr := by
  let f : ℂ[X] := pseudoJacobi d 1 l
  let q : ℂ[X] := pseudoJacobi (d - 1) 1 (l - 2)
  have hf : f.Monic := extremal_monic _ _ _
  have hq : q.Monic := extremal_monic _ _ _
  have hfd : f.natDegree = d := extremal_degree _ _ _
  have hqd : q.natDegree = d - 1 := extremal_degree _ _ _
  have hqdd : q.derivative.natDegree = d - 2 := by rw [natDegree_derivative, hqd]; omega
  have hder : f.derivative = C (d : ℂ) * q := extremal_derivative d hd l hl
  have hsp : spectralOp d 1 l f = 0 := extremal_spectral d 1 l (generic_den d l hl)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hs0 : l - d + 1 ≠ 0 := by simpa using generic_sub l hl d 0
  have hpoly : C (l - d + 1) * f =
      -(X ^ 2 + 1) * q.derivative + q * (C l * X) := by
    unfold spectralOp at hsp
    rw [hder, derivative_C_mul] at hsp
    simp only [one_pow, C_1, map_mul] at hsp
    apply mul_left_cancel₀ (a := C (d : ℂ)) (by simpa using hd0)
    linear_combination hsp
  have hres := resultant_add_mul_right q (-(X ^ 2 + 1) * q.derivative) (C l * X)
    (d - 1) d (by
      have h : (C l * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le l 1
      omega) hqd.le
  rw [← hpoly, resultant_C_mul_right] at hres
  have hquad : (-(X ^ 2 + 1) : ℂ[X]) = C (-1) * ((X - C Complex.I) * (X - C (-Complex.I))) := by
    have hh : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq]; simp
    simp only [map_neg, map_one]
    linear_combination -hh
  have hdegquad : (-(X ^ 2 + 1) : ℂ[X]).natDegree = 2 := by
    rw [natDegree_neg]
    compute_degree
    norm_num
  have hrprod := resultant_mul_right q (-(X ^ 2 + 1)) q.derivative (d - 1) hqd.le
  rw [hdegquad, hqdd, show 2 + (d - 2) = d by omega] at hrprod
  rw [hrprod] at hres
  have hquadres : q.resultant (-(X ^ 2 + 1)) (d - 1) 2 = q.eval Complex.I ^ 2 := by
    rw [hquad, resultant_C_mul_right]
    have hqprod := resultant_mul_right q (X - C Complex.I) (X - C (-Complex.I)) (d - 1) hqd.le
    simp only [natDegree_X_sub_C, one_add_one_eq_two,
      resultant_X_sub_C_right _ _ _ hqd.le] at hqprod
    rw [hqprod, extremal_parity (d - 1) 1 (l - 2) Complex.I]
    have hh : ((-1 : ℂ) ^ (d - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (d - 1) 2, pow_mul, neg_one_sq, one_pow]
    linear_combination (q.eval Complex.I ^ 2) *
      (((-1 : ℂ) ^ (d - 1)) ^ 2 + 1) * hh
  rw [hquadres] at hres
  have hqr := resultant_deriv (f := q) (by
    rw [← natDegree_pos_iff_degree_pos, hqd]; omega)
  rw [hqd, hq.leadingCoeff, mul_one] at hqr
  have hfr := resultant_deriv (f := f) (by
    rw [← natDegree_pos_iff_degree_pos, hfd]; omega)
  rw [hder, hfd, hf.leadingCoeff, mul_one, resultant_C_mul_right] at hfr
  have hcomm := resultant_comm f q d (d - 1)
  have hsign : (-1 : ℂ) ^ (d * (d - 1)) = 1 := by
    exact (Nat.even_mul_pred_self d).neg_one_pow
  rw [hsign, one_mul] at hcomm
  rw [hcomm] at hfr
  rw [show d - 1 - 1 = d - 2 by omega] at hqr
  rw [hqr, extremal_eval_generic (d - 1) (l - 2) (generic_shift l hl)] at hres
  have hI : (Complex.I ^ (d - 1)) ^ 2 = (-1 : ℂ) ^ (d - 1) := by
    rw [← pow_mul, mul_comm (d - 1) 2, pow_mul, Complex.I_sq]
  rw [mul_pow, hI] at hres
  have hexp : d * (d - 1) / 2 = (d - 1) * (d - 2) / 2 + (d - 1) := by
    have h := Nat.triangle_succ (d - 1)
    rw [show d - 1 + 1 = d by omega, show d - 1 - 1 = d - 2 by omega] at h
    exact h
  have hs : (-1 : ℂ) ^ (d * (d - 1) / 2) =
      (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) := by
    rw [hexp, pow_add, mul_comm]
  have hsne : (-1 : ℂ) ^ (d * (d - 1) / 2) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  change f.discr = _ * q.discr
  apply mul_left_cancel₀ (a := (-1 : ℂ) ^ (d * (d - 1) / 2)) hsne
  apply mul_left_cancel₀ (a := (l - d + 1) ^ (d - 1)) (pow_ne_zero _ hs0)
  rw [← hfr]
  field_simp
  rw [hs]
  linear_combination hres

private lemma rawDisc_recurrence (d : ℕ) (hd : 1 ≤ d) (l : ℂ)
    (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    rawDisc (d + 1) l = (d + 1 : ℂ) ^ (d + 1) * rawValue d (l - 2) ^ 2 /
      (l - d) ^ d * rawDisc d (l - 2) := by
  have hnum : (∏ j ∈ Finset.range (d + 1), (l - 2 * (j : ℂ)) ^ (2 * j)) =
      (∏ j ∈ Finset.range d, (l - 2 - 2 * (j : ℂ)) ^ (2 * j)) *
      (∏ j ∈ Finset.range d, (l - 2 - 2 * (j : ℂ))) ^ 2 := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← pow_add]
    congr 1
    push_cast
    ring
  have hden : (∏ j ∈ Finset.range (d + 1),
      (l - ((d + 1 : ℕ) : ℂ) + 1 - j) ^ (d + 1 + j - 1)) =
      (l - d) ^ d *
      ((∏ j ∈ Finset.range d, (l - 2 - d + 1 - j) ^ (d + j - 1)) *
      (∏ j ∈ Finset.range d, (l - 2 - d + 1 - j)) ^ 2) := by
    rw [Finset.prod_range_succ']
    have hzero : (l - ((d + 1 : ℕ) : ℂ) + 1 - (0 : ℕ)) ^ (d + 1 + 0 - 1) =
        (l - d) ^ d := by
      congr 1
      push_cast
      ring
    rw [hzero, mul_comm]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← pow_add]
    congr 1
    · push_cast
      ring
    · omega
  have hbase : (∏ j ∈ Finset.range d, (l - 2 - d + 1 - j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact generic_sub (l - 2) (generic_shift l hl) d j
  have hpower : (∏ j ∈ Finset.range d, (l - 2 - d + 1 - j) ^ (d + j - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact pow_ne_zero _ (generic_sub (l - 2) (generic_shift l hl) d j)
  have hz : l - (d : ℂ) ≠ 0 := by
    intro h
    apply hl (d : ℤ)
    simpa using sub_eq_zero.mp h
  unfold rawDisc
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1), hnum, hden]
  simp only [rawValue, Finset.prod_div_distrib]
  field_simp
  push_cast
  ring

private lemma generic_discriminant (d : ℕ) (l : ℂ) (hl : ∀ r : ℤ, l ≠ (r : ℂ)) :
    (pseudoJacobi d 1 l).discr = rawDisc d l := by
  induction d generalizing l with
  | zero =>
    rw [extremal_zero, ← C_1, discr_C]
    simp [rawDisc]
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      rw [extremal_one, discr_of_degree_eq_one (by simp)]
      simp [rawDisc]
    have hd' : 2 ≤ d + 1 := by omega
    rw [extremal_discr_recurrence (d + 1) hd' l hl, Nat.add_sub_cancel,
      ih (l - 2) (generic_shift l hl), rawDisc_recurrence d (by omega) l hl]
    push_cast
    have h : l - ((d : ℂ) + 1) + 1 = l - d := by ring
    rw [h]

private lemma consecutive_product_parity {M : Type*} [CommMonoid M]
    (d : ℕ) (hd : 0 < d) (u : ℕ → M) :
    (∏ j ∈ Finset.range d, u (d + j - 1)) =
      (∏ k ∈ Finset.Ico (d / 2) d, u (2 * k)) *
      ∏ k ∈ Finset.Ico ((d + 1) / 2) d, u (2 * k - 1) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range d)
    (fun j => (d + j - 1) % 2 = 0)]
  congr 1
  · apply Finset.prod_bij (fun j _ => (d + j - 1) / 2)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    · intro j hj k hk he
      simp only [Finset.mem_filter, Finset.mem_range] at hj hk
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨2 * k + 1 - d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      congr 1
      omega
  · apply Finset.prod_bij (fun j _ => (d + j) / 2)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    · intro j hj k hk he
      simp only [Finset.mem_filter, Finset.mem_range] at hj hk
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨2 * k - d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      congr 1
      omega

private lemma range_product_from_one {M : Type*} [CommMonoid M] (n : ℕ) (u : ℕ → M)
    (h : u 0 = 1) : (∏ j ∈ Finset.range n, u j) = ∏ j ∈ Finset.Icc 1 (n - 1), u j := by
  symm
  apply Finset.prod_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro j hj hn
    simp only [Finset.mem_Icc, not_and, Finset.mem_range] at hj hn
    have : j = 0 := by omega
    simpa [this] using h

private lemma rawDisc_simplify (d : ℕ) (hd : 2 ≤ d) (l : ℂ)
    (hl : ∀ r : ℤ, l ≠ (r : ℂ)) : rawDisc d l = pseudoJacobiDiscrFormula d 1 l := by
  have hden : (∏ j ∈ Finset.range d, (l - d + 1 - j) ^ (d + j - 1)) =
      (∏ k ∈ Finset.Ico (d / 2) d, (l - 2 * (k : ℂ)) ^ (2 * k)) *
      ∏ k ∈ Finset.Ico ((d + 1) / 2) d, (l - 2 * (k : ℂ) + 1) ^ (2 * k - 1) := by
    calc
      _ = ∏ j ∈ Finset.range d, (l - ((d + j - 1 : ℕ) : ℂ)) ^ (d + j - 1) := by
        apply Finset.prod_congr rfl
        intro j hj
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ d + j)]
        push_cast
        ring
      _ = _ := by
        rw [consecutive_product_parity d (by omega) (fun n => (l - (n : ℂ)) ^ n)]
        congr 1
        · apply Finset.prod_congr rfl
          intro k hk
          push_cast
          rfl
        · apply Finset.prod_congr rfl
          intro k hk
          have hk' : 1 ≤ 2 * k := by
            simp only [Finset.mem_Ico] at hk
            omega
          rw [Nat.cast_sub hk']
          push_cast
          congr 1
          ring
  have hnum := Finset.prod_range_mul_prod_Ico
    (fun k => (l - 2 * (k : ℂ)) ^ (2 * k)) (show d / 2 ≤ d by omega)
  have htail : (∏ k ∈ Finset.Ico (d / 2) d, (l - 2 * (k : ℂ)) ^ (2 * k)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun k hk => pow_ne_zero _ (generic_even_sub l hl k))
  have hrange := range_product_from_one (d / 2)
    (fun k => (l - 2 * (k : ℂ)) ^ (2 * k)) (by simp)
  have hinterval : Finset.Ico ((d + 1) / 2) d = Finset.Icc ((d + 1) / 2) (d - 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  unfold rawDisc pseudoJacobiDiscrFormula
  rw [← hnum, hden, hrange, hinterval]
  simp only [one_pow, one_mul]
  field_simp

private lemma admissible_den (d : ℕ) (l : ℂ)
    (hl : ∀ j ∈ Finset.Icc 1 (d / 2), l ≠ 2 * (d : ℂ) - 2 * (j : ℂ) - 1) :
    ∀ j < d / 2, l - 2 * (d : ℂ) + 2 * (j : ℂ) + 3 ≠ 0 := by
  intro j hj h
  apply hl (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  push_cast
  linear_combination h

private lemma admissible_disc_den (d : ℕ) (hd : 2 ≤ d) (l : ℂ)
    (hl : ∀ j ∈ Finset.Icc 1 (d / 2), l ≠ 2 * (d : ℂ) - 2 * (j : ℂ) - 1) :
    ∀ k ∈ Finset.Icc ((d + 1) / 2) (d - 1), l - 2 * (k : ℂ) + 1 ≠ 0 := by
  intro k hk h
  have hk' := Finset.mem_Icc.mp hk
  have hj : d - k ∈ Finset.Icc 1 (d / 2) := by
    apply Finset.mem_Icc.mpr
    omega
  apply hl (d - k) hj
  rw [Nat.cast_sub (by omega : k ≤ d)]
  linear_combination h

private lemma weight_continuousAt (d : ℕ) (l : ℂ)
    (hl : ∀ j < d / 2, l - 2 * (d : ℂ) + 2 * (j : ℂ) + 3 ≠ 0)
    (k : ℕ) (hk : k ≤ d / 2) : ContinuousAt (fun r : ℂ => pseudoJacobiWeight d r k) l := by
  unfold pseudoJacobiWeight
  apply ContinuousAt.div
  · fun_prop
  · apply tendsto_finsetProd
    intro j hj
    change ContinuousAt (fun r : ℂ => r - 2 * (d : ℂ) + 2 * (j : ℂ) + 3) l
    fun_prop
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact hl j (by have := Finset.mem_range.mp hj; omega)

private lemma extremal_coeff_continuousAt (d : ℕ) (a l : ℂ)
    (hl : ∀ j < d / 2, l - 2 * (d : ℂ) + 2 * (j : ℂ) + 3 ≠ 0) (n : ℕ) :
    ContinuousAt (fun r => (pseudoJacobi d a r).coeff n) l := by
  classical
  simp only [pseudoJacobi, finsetSum_coeff, coeff_C_mul_X_pow]
  apply tendsto_finsetSum
  intro k hk
  split_ifs
  · exact continuousAt_const.mul (weight_continuousAt d l hl k
      (by have := Finset.mem_range.mp hk; omega))
  · exact continuousAt_const

private lemma resultant_continuousAt (f g : ℂ → ℂ[X]) (m n : ℕ) (l : ℂ)
    (hf : ∀ k, ContinuousAt (fun r => (f r).coeff k) l)
    (hg : ∀ k, ContinuousAt (fun r => (g r).coeff k) l) :
    ContinuousAt (fun r => (f r).resultant (g r) m n) l := by
  unfold resultant
  apply (continuous_id.matrix_det.continuousAt).comp
    (f := fun r => (f r).sylvester (g r) m n)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · exact continuousAt_const
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact continuousAt_const

private lemma extremal_discr_continuousAt (d : ℕ) (hd : 0 < d) (a l : ℂ)
    (hl : ∀ j < d / 2, l - 2 * (d : ℂ) + 2 * (j : ℂ) + 3 ≠ 0) :
    ContinuousAt (fun r => (pseudoJacobi d a r).discr) l := by
  have heq (r : ℂ) : (pseudoJacobi d a r).discr =
      (-1 : ℂ) ^ (d * (d - 1) / 2) *
      (pseudoJacobi d a r).resultant (pseudoJacobi d a r).derivative d (d - 1) := by
    have h := resultant_deriv (f := pseudoJacobi d a r) (by
      rw [← natDegree_pos_iff_degree_pos, extremal_degree]
      exact hd)
    rw [extremal_degree, (extremal_monic d a r).leadingCoeff, mul_one] at h
    rw [h]
    have hs : ((-1 : ℂ) ^ (d * (d - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (d * (d - 1) / 2) 2, pow_mul, neg_one_sq, one_pow]
    linear_combination -(pseudoJacobi d a r).discr * hs
  simp_rw [heq]
  apply continuousAt_const.mul
  apply resultant_continuousAt
  · exact extremal_coeff_continuousAt d a l hl
  · intro n
    simp only [coeff_derivative]
    exact (extremal_coeff_continuousAt d a l hl (n + 1)).mul continuousAt_const

private lemma formula_continuousAt (d : ℕ) (hd : 2 ≤ d) (a l : ℂ)
    (hl : ∀ j ∈ Finset.Icc 1 (d / 2), l ≠ 2 * (d : ℂ) - 2 * (j : ℂ) - 1) :
    ContinuousAt (fun r => pseudoJacobiDiscrFormula d a r) l := by
  unfold pseudoJacobiDiscrFormula
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact Finset.prod_ne_zero_iff.mpr (fun k hk =>
      pow_ne_zero _ (admissible_disc_den d hd l hl k hk))

private lemma complex_discriminant (d : ℕ) (hd : 2 ≤ d) (a l : ℂ)
    (hl : ∀ j ∈ Finset.Icc 1 (d / 2), l ≠ 2 * (d : ℂ) - 2 * (j : ℂ) - 1) :
    (pseudoJacobi d a l).discr = pseudoJacobiDiscrFormula d a l := by
  have hdense : Dense (Set.range (fun r : ℤ => (r : ℂ)))ᶜ :=
    (Set.countable_range _).dense_compl ℂ
  have hfreq : ∃ᶠ r in 𝓝 l, r ∈ (Set.range (fun r : ℤ => (r : ℂ)))ᶜ :=
    mem_closure_iff_frequently.mp (hdense l)
  apply tendsto_nhds_unique_of_frequently_eq
    (extremal_discr_continuousAt d (by omega) a l (admissible_den d l hl))
    (formula_continuousAt d hd a l hl)
  apply hfreq.mono
  intro r hr
  have hgeneric : ∀ k : ℤ, r ≠ (k : ℂ) := by
    intro k he
    exact hr ⟨k, he.symm⟩
  rw [← extremal_scale, monic_discr_scale _ (extremal_monic d 1 r)
    (by rw [extremal_degree]; omega), extremal_degree,
    generic_discriminant d r hgeneric, rawDisc_simplify d hd r hgeneric]
  unfold pseudoJacobiDiscrFormula
  simp only [one_pow, one_mul]
  ring

end Polynomial

end

@[expose] public section

open scoped BigOperators Topology
open Finset Set Filter

namespace Polynomial

/-- The coefficients of `G_{a,λ}` (11): `[x^{d-2k}] G_{a,λ} = (-1)^k a^{2k} w_k(λ)` for `k ≤ d/2`. -/
theorem coeff_pseudoJacobi {K : Type*} [Field K] (d : ℕ) (a l : K) (k : ℕ) (hk : k ≤ d / 2) :
    (pseudoJacobi d a l).coeff (d - 2 * k) =
      (-1) ^ k * a ^ (2 * k) * pseudoJacobiWeight d l k :=
  extremal_coeff d a l k hk

/-- The natural degree of `G_{a,λ}` is `d`. -/
theorem natDegree_pseudoJacobi {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d a l).natDegree = d :=
  extremal_degree d a l

/-- `G_{a,λ}` is monic. -/
theorem monic_pseudoJacobi {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d a l).Monic :=
  extremal_monic d a l

/-- For positive `d`, the coefficient of `x^(d - 1)` in `G_{a,λ}` vanishes. -/
theorem coeff_pseudoJacobi_sub_one {K : Type*} [Field K] (d : ℕ) (a l : K) (hd : 0 < d) :
    (pseudoJacobi d a l).coeff (d - 1) = 0 :=
  extremal_next d a l hd

/-- Applying `scaleRoots a` to `G_{1,λ}` yields `G_{a,λ}`. -/
theorem scaleRoots_pseudoJacobi {K : Type*} [Field K] (d : ℕ) (a l : K) :
    (pseudoJacobi d 1 l).scaleRoots a = pseudoJacobi d a l :=
  extremal_scale d a l

/-- Suppose `d ≥ 2`, `a > 0`, and `a ^ d < m ≤ 2 ^ (d - 1) * a ^ d`.
There is a unique parameter `l ≥ 2 * d - 2` whose pseudo-Jacobi weight sum equals `m / a ^ d`.
The corresponding pseudo-Jacobi polynomial splits over `ℝ` and has norm `m` at `a * I`.
Every monic real polynomial of degree `d` that splits and has the same norm there has
discriminant at most that of the pseudo-Jacobi polynomial, with equality exactly for that
polynomial. -/
theorem exists_pseudoJacobi_max_discr (d : ℕ) (hd : 2 ≤ d) (a m : ℝ) (ha : 0 < a)
    (hm : a ^ d < m) (hm' : m ≤ (2 : ℝ) ^ (d - 1) * a ^ d) :
    ∃ l : ℝ, 2 * (d : ℝ) - 2 ≤ l ∧ pseudoJacobiWeightSum d l = m / a ^ d ∧
      (∀ r : ℝ, 2 * (d : ℝ) - 2 ≤ r → pseudoJacobiWeightSum d r = m / a ^ d → r = l) ∧
      (pseudoJacobi d a l).Splits ∧
      ‖(pseudoJacobi d a l).eval₂ Complex.ofRealHom ((a : ℂ) * Complex.I)‖ = m ∧
      ∀ f : ℝ[X], f.Monic → f.natDegree = d → f.Splits →
        ‖f.eval₂ Complex.ofRealHom ((a : ℂ) * Complex.I)‖ = m →
          f.discr ≤ (pseudoJacobi d a l).discr ∧
          (f.discr = (pseudoJacobi d a l).discr ↔ f = pseudoJacobi d a l) :=
  real_extremal d hd a m ha hm hm'

/-- For `d ≥ 2` and any complex scale `a`, the discriminant of the pseudo-Jacobi
polynomial agrees with the product formula when `l ≠ 2 * d - 2 * j - 1` for every
natural index `j` from `1` through `⌊d/2⌋`. -/
theorem discr_pseudoJacobi (d : ℕ) (hd : 2 ≤ d) (a l : ℂ)
    (hl : ∀ j ∈ Finset.Icc 1 (d / 2), l ≠ 2 * (d : ℂ) - 2 * (j : ℂ) - 1) :
    (pseudoJacobi d a l).discr = pseudoJacobiDiscrFormula d a l :=
  complex_discriminant d hd a l hl

end Polynomial

end
