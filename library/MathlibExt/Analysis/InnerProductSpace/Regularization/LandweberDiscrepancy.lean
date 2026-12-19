/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Preconditioned Landweber iteration and the discrepancy principle

A preconditioned Landweber iteration for a continuous linear operator on a real inner product
space can be stopped when the residual first falls to the discrepancy threshold. Under all the
hypotheses of the convergence theorem — finite rank, the kernel condition `ker (P ∘ A) = ker A`,
positivity, step-size bounds, the discrepancy factor range, the noise bound, and a strictly
above-threshold initial residual — the discrepancy index is unique and the stopped iterates
converge to the exact solution orthogonal to the kernel as the noise bound tends to zero from
above.

Adapted from a prior formalization of N. S. Hoang and A. G. Ramm's paper
*Dynamical systems method for solving linear finite-rank operator equations*,
arXiv:0803.4022v1, Theorem 5 and equations (41)–(43), in
`FormalizedPapers/Analysis/HoangRamm2008/DiscreteDSMDiscrepancy/Main.lean`.
The legacy Lean producer is unverified.
-/

public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- The preconditioned Landweber iterates for `A u = g` with preconditioner `P`,
step size `h`, and initial point `u₀`. Each update subtracts `h • P (A u - g)`. -/
@[expose] def preconditionedLandweber {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h : ℝ) (u₀ g : H) : ℕ → H :=
  Nat.rec u₀ (fun _ u => u - h • P (A u - g))

/-- Morozov's discrepancy criterion for preconditioned Landweber iteration.
The index is positive, the current residual norm is at most `C * δ`, and the preceding
residual norm is strictly greater than `C * δ`. -/
@[expose] def IsLandweberDiscrepancy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h C δ : ℝ) (u₀ g : H) (n : ℕ) : Prop :=
  0 < n ∧ ‖A (preconditionedLandweber A P h u₀ g n) - g‖ ≤ C * δ ∧
    C * δ < ‖A (preconditionedLandweber A P h u₀ g (n - 1)) - g‖

/-- At index zero the preconditioned Landweber iteration returns its initial point. -/
@[simp]
theorem preconditionedLandweber_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h : ℝ) (u₀ g : H) :
    A.preconditionedLandweber P h u₀ g 0 = u₀ := rfl

/-- A preconditioned Landweber step subtracts the scaled preconditioned residual. -/
theorem preconditionedLandweber_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h : ℝ) (u₀ g : H) (n : ℕ) :
    A.preconditionedLandweber P h u₀ g (n + 1) =
      A.preconditionedLandweber P h u₀ g n - h • P (A (A.preconditionedLandweber P h u₀ g n) - g) :=
  rfl

/-- At a successor index the discrepancy criterion compares the current and preceding residuals. -/
theorem isLandweberDiscrepancy_succ_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h C δ : ℝ) (u₀ g : H) (n : ℕ) :
    A.IsLandweberDiscrepancy P h C δ u₀ g (n + 1) ↔
      ‖A (A.preconditionedLandweber P h u₀ g (n + 1)) - g‖ ≤ C * δ ∧
        C * δ < ‖A (A.preconditionedLandweber P h u₀ g n) - g‖ := by
  simp [IsLandweberDiscrepancy]

private lemma step_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT : T.IsPositive)
    {h : ℝ} (hh : 0 < h) (hbound : h * ‖T‖ < 2) :
    ‖ContinuousLinearMap.id ℝ H - h • T‖ ≤ 1 := by
  let B := ContinuousLinearMap.id ℝ H - h • T
  have hB : B.IsSymmetric := by
    intro x y
    change inner ℝ (x - h • T x) y = inner ℝ x (y - h • T y)
    simp only [inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hT.inner_left_eq_inner_right x y]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient B hB]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hp : 0 ≤ inner ℝ (T x) x := hT.inner_nonneg_left x
  have hb : inner ℝ (T x) x ≤ ‖T‖ * ‖x‖ ^ 2 := by
    calc
      inner ℝ (T x) x ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
      _ = _ := by ring
  change |(inner ℝ (B x) x) / ‖x‖ ^ 2| ≤ 1
  rw [abs_le]
  have he : inner ℝ (B x) x = ‖x‖ ^ 2 - h * inner ℝ (T x) x := by
    simp [B, inner_sub_left, real_inner_smul_left]
  rw [he]
  constructor
  · apply (le_div_iff₀ hx2).mpr
    have h1 := mul_le_mul_of_nonneg_left hb hh.le
    have h2 := mul_le_mul_of_nonneg_right hbound.le hx2.le
    nlinarith
  · apply (div_le_iff₀ hx2).mpr
    nlinarith [mul_nonneg hh.le hp]

private lemma range_eq_orthogonal_ker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H)
    (hT : T.IsPositive) [FiniteDimensional ℝ T.range] :
    T.range = T.kerᗮ := by
  rw [← hT.isSymmetric.orthogonal_range, Submodule.orthogonal_orthogonal]

private lemma mem_range_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (h : ℝ) {x : H} (hx : x ∈ T.range) :
    (ContinuousLinearMap.id ℝ H - h • T) x ∈ T.range := by
  exact T.range.sub_mem hx (T.range.smul_mem h ⟨x, rfl⟩)

private lemma mem_range_pow_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (h : ℝ) {x : H} (hx : x ∈ T.range)
    (n : ℕ) : ((ContinuousLinearMap.id ℝ H - h • T) ^ n) x ∈ T.range := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact mem_range_step T h ih

private lemma norm_le_image_on_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A T : H →L[ℝ] H)
    (hT : T.IsPositive) [FiniteDimensional ℝ T.range] (hker : T.ker = A.ker) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ T.range, ‖x‖ ≤ K * ‖A x‖ := by
  let F : T.range →ₗ[ℝ] H := A.toLinearMap.comp T.range.subtype
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx0 : A (x : H) = 0 := hx
    have hxker : (x : H) ∈ T.ker := by rw [hker]; exact hx0
    have hxorth : (x : H) ∈ T.kerᗮ := by
      rw [← range_eq_orthogonal_ker T hT]; exact x.property
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hxorth (x : H) hxker)
  obtain ⟨K, hK, hKF⟩ := F.injective_iff_antilipschitz.mp hF
  refine ⟨K, hK, fun x hx => ?_⟩
  simpa [F, dist_eq_norm] using hKF.le_mul_dist (⟨x, hx⟩ : T.range) 0

private lemma decay_on_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT : T.IsPositive)
    [FiniteDimensional ℝ T.range] {h : ℝ} (hh : 0 < h) (hbound : h * ‖T‖ < 2)
    {x : H} (hx : x ∈ T.range) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k •
      ((ContinuousLinearMap.id ℝ H - h • T) ^ n) x) atTop (𝓝 0) := by
  let R : T.range →ₗ[ℝ] T.range :=
    T.toLinearMap.restrict (fun z _ => (show T z ∈ T.range from ⟨z, rfl⟩))
  have hR : R.IsPositive := by
    refine ⟨hT.isSymmetric.restrict_invariant _, fun z => ?_⟩
    exact hT.re_inner_nonneg_left z
  let b := hR.isSymmetric.eigenvectorBasis (n := Module.finrank ℝ T.range) rfl
  let μ := hR.isSymmetric.eigenvalues (n := Module.finrank ℝ T.range) rfl
  have heig (i : Fin (Module.finrank ℝ T.range)) :
      T ((b i : T.range) : H) = μ i • ((b i : T.range) : H) := by
    exact congrArg Subtype.val (hR.isSymmetric.apply_eigenvectorBasis rfl i)
  have hμ (i : Fin (Module.finrank ℝ T.range)) : |1 - h * μ i| < 1 := by
    have hμ0 : 0 ≤ μ i := hR.nonneg_eigenvalues rfl i
    have hμne : μ i ≠ 0 := by
      intro hz
      have hbi : ((b i : T.range) : H) ∈ T.ker := by
        change T ((b i : T.range) : H) = 0
        rw [heig i, hz, zero_smul]
      have hbo : ((b i : T.range) : H) ∈ T.kerᗮ := by
        rw [← range_eq_orthogonal_ker T hT]; exact (b i).property
      have hz' : ((b i : T.range) : H) = 0 :=
        (inner_self_eq_zero (𝕜 := ℝ)).mp (hbo _ hbi)
      have hbn : ‖((b i : T.range) : H)‖ = 1 := b.norm_eq_one i
      rw [hz', norm_zero] at hbn
      exact zero_ne_one hbn
    have hμpos : 0 < μ i := lt_of_le_of_ne hμ0 (Ne.symm hμne)
    have hμnorm : μ i ≤ ‖T‖ := by
      have hb := T.le_opNorm ((b i : T.range) : H)
      rw [heig i, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0] at hb
      have hbn : ‖((b i : T.range) : H)‖ = 1 := b.norm_eq_one i
      simpa only [hbn, mul_one] using hb
    apply abs_lt.mpr
    constructor
    · have := (mul_le_mul_of_nonneg_left hμnorm hh.le).trans_lt hbound
      linarith
    · linarith [mul_pos hh hμpos]
  let B := ContinuousLinearMap.id ℝ H - h • T
  have heigB (i : Fin (Module.finrank ℝ T.range)) :
      B ((b i : T.range) : H) = (1 - h * μ i) • ((b i : T.range) : H) := by
    change (b i : H) - h • T (b i : H) = _
    rw [heig i, smul_smul, sub_smul, one_smul]
  have hp (i : Fin (Module.finrank ℝ T.range)) (n : ℕ) :
      (B ^ n) (b i : H) = (1 - h * μ i) ^ n • (b i : H) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heigB, smul_smul,
        pow_succ]
  have hxsum : x = ∑ i, (b.repr (⟨x, hx⟩ : T.range) i) • (b i : H) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      (congrArg Subtype.val (b.sum_repr (⟨x, hx⟩ : T.range))).symm
  have hlim : Tendsto (fun n : ℕ => ∑ i, b.repr (⟨x, hx⟩ : T.range) i •
      (((n : ℝ) ^ k * (1 - h * μ i) ^ n) • (b i : H))) atTop
        (𝓝 (∑ i : Fin (Module.finrank ℝ T.range), (0 : H))) := by
    apply tendsto_finsetSum
    intro i _
    simpa using (((tendsto_pow_const_mul_const_pow_of_abs_lt_one k (hμ i)).smul_const
      (b i : H)).const_smul (b.repr (⟨x, hx⟩ : T.range) i))
  simp only [Finset.sum_const_zero] at hlim
  convert hlim using 1
  funext n
  conv_lhs => rw [hxsum]
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hp, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

private lemma residual_formula {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h : ℝ) (u₀ g : H) (n : ℕ) :
    A (A.preconditionedLandweber P h u₀ g n) - g =
      ((ContinuousLinearMap.id ℝ H - h • (A.comp P)) ^ n) (A u₀ - g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preconditionedLandweber_succ, map_sub, map_smul, pow_succ', mul_apply_eq_comp]
    rw [← ih]
    let u := A.preconditionedLandweber P h u₀ g n
    change A u - h • A (P (A u - g)) - g = A u - g - h • A (P (A u - g))
    abel

private lemma exact_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h : ℝ) (u₀ y f : H) (hy : A y = f)
    (n : ℕ) : A.preconditionedLandweber P h u₀ f n - y =
      ((ContinuousLinearMap.id ℝ H - h • (P.comp A)) ^ n) (u₀ - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preconditionedLandweber_succ, pow_succ', mul_apply_eq_comp, ← ih]
    let u := A.preconditionedLandweber P h u₀ f n
    change u - h • P (A u - f) - y = u - y - h • P (A (u - y))
    simp only [map_sub, hy]
    abel

private lemma residual_exact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (h : ℝ) (u₀ y f : H) (hy : A y = f)
    (n : ℕ) : A (A.preconditionedLandweber P h u₀ f n) - f =
      A (((ContinuousLinearMap.id ℝ H - h • (P.comp A)) ^ n) (u₀ - y)) := by
  rw [← exact_error A P h u₀ y f hy, map_sub, hy]

private lemma residual_comparison {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) {h : ℝ}
    (hQ : (A.comp P).IsPositive) (hh : 0 < h) (hq : h * ‖A.comp P‖ < 2)
    (u₀ f g : H) (n : ℕ) :
    ‖(A (A.preconditionedLandweber P h u₀ g n) - g) -
      (A (A.preconditionedLandweber P h u₀ f n) - f)‖ ≤ ‖f - g‖ := by
  rw [residual_formula, residual_formula, ← map_sub]
  have he : (A u₀ - g) - (A u₀ - f) = f - g := by abel
  rw [he]
  cases n with
  | zero => simp
  | succ n =>
    let B := ContinuousLinearMap.id ℝ H - h • A.comp P
    have hB : ‖B ^ (n + 1)‖ ≤ 1 :=
      (norm_pow_le' B n.succ_pos).trans
        (pow_le_one₀ (norm_nonneg B) (step_norm_le _ hQ hh hq))
    exact ((B ^ (n + 1)).le_opNorm (f - g)).trans
      (by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg (f - g)))

private lemma residual_norm_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) {h δ : ℝ}
    (hQ : (A.comp P).IsPositive) (hh : 0 < h) (hq : h * ‖A.comp P‖ < 2)
    (u₀ f g : H) (hnoise : ‖f - g‖ ≤ δ) (n : ℕ) :
    ‖A (A.preconditionedLandweber P h u₀ g n) - g‖ ≤
      ‖A (A.preconditionedLandweber P h u₀ f n) - f‖ + δ ∧
    ‖A (A.preconditionedLandweber P h u₀ f n) - f‖ ≤
      ‖A (A.preconditionedLandweber P h u₀ g n) - g‖ + δ := by
  have hc := (residual_comparison A P hQ hh hq u₀ f g n).trans hnoise
  constructor
  · exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right hc _)
  · have hc' := hc
    rw [norm_sub_rev] at hc'
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right hc' _)

private lemma residual_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) {h : ℝ}
    (hQ : (A.comp P).IsPositive) (hh : 0 < h) (hq : h * ‖A.comp P‖ < 2)
    (u₀ g : H) : Antitone (fun n => ‖A (A.preconditionedLandweber P h u₀ g n) - g‖) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [residual_formula, residual_formula, pow_succ', mul_apply_eq_comp]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (step_norm_le _ hQ hh hq) (norm_nonneg _))

private lemma iterate_comparison {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) {h δ : ℝ}
    (hT : (P.comp A).IsPositive) (hh : 0 < h) (ht : h * ‖P.comp A‖ < 2)
    (u₀ f g : H) (hnoise : ‖f - g‖ ≤ δ) (n : ℕ) :
    ‖A.preconditionedLandweber P h u₀ g n - A.preconditionedLandweber P h u₀ f n‖ ≤
      (n : ℝ) * h * ‖P‖ * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := A.preconditionedLandweber P h u₀ g n - A.preconditionedLandweber P h u₀ f n
    let B := ContinuousLinearMap.id ℝ H - h • P.comp A
    have he : A.preconditionedLandweber P h u₀ g (n + 1) -
        A.preconditionedLandweber P h u₀ f (n + 1) = B e + h • P (g - f) := by
      simp only [preconditionedLandweber_succ, B, e, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.comp_apply, map_sub]
      module
    have heB : ‖B e‖ ≤ ‖e‖ :=
      (B.le_opNorm e).trans (by
        simpa using mul_le_mul_of_nonneg_right (step_norm_le _ hT hh ht) (norm_nonneg e))
    have hen : ‖h • P (g - f)‖ ≤ h * ‖P‖ * δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      calc
        h * ‖P (g - f)‖ ≤ h * (‖P‖ * ‖g - f‖) :=
          mul_le_mul_of_nonneg_left (P.le_opNorm _) hh.le
        _ ≤ h * (‖P‖ * δ) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnoise (norm_nonneg P)) hh.le
        _ = _ := (mul_assoc _ _ _).symm
    calc
      ‖A.preconditionedLandweber P h u₀ g (n + 1) - A.preconditionedLandweber P h u₀ f (n + 1)‖ ≤
          ‖B e‖ + ‖h • P (g - f)‖ := he ▸ norm_add_le _ _
      _ ≤ (n : ℝ) * h * ‖P‖ * δ + h * ‖P‖ * δ := add_le_add (heB.trans ih) hen
      _ = _ := by push_cast; ring

private lemma exact_residual_decay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H)
    (hT : (P.comp A).IsPositive) [FiniteDimensional ℝ (P.comp A).range]
    {h : ℝ} (hh : 0 < h) (ht : h * ‖P.comp A‖ < 2)
    (u₀ y f : H) (hy : A y = f) (hw : u₀ - y ∈ (P.comp A).range) :
    Tendsto (fun n => ‖A (A.preconditionedLandweber P h u₀ f n) - f‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ‖A (A.preconditionedLandweber P h u₀ f n) - f‖)
      atTop (𝓝 0) := by
  have hd (k : ℕ) := decay_on_range (P.comp A) hT hh ht hw k
  have hA (k : ℕ) := (A.continuous.tendsto 0).comp (hd k)
  have h0 : Tendsto (fun n => ‖A (A.preconditionedLandweber P h u₀ f n) - f‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_zero, one_smul, map_zero, norm_zero,
      residual_exact A P h u₀ y f hy] using (hA 0).norm
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ‖A (A.preconditionedLandweber P h u₀ f n) - f‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, map_smul, map_zero, norm_smul, Real.norm_natCast,
      norm_zero, residual_exact A P h u₀ y f hy] using (hA 1).norm
  refine ⟨h0, ?_⟩
  simpa only [add_mul, one_mul, zero_add] using h1.add h0

private lemma exists_crossing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H)
    (hT : (P.comp A).IsPositive) (hQ : (A.comp P).IsPositive)
    [FiniteDimensional ℝ (P.comp A).range] {h C δ : ℝ}
    (hh : 0 < h) (ht : h * ‖P.comp A‖ < 2) (hq : h * ‖A.comp P‖ < 2)
    (hC : 1 < C) (hδ : 0 < δ) (u₀ y f g : H) (hy : A y = f)
    (hw : u₀ - y ∈ (P.comp A).range) (hnoise : ‖f - g‖ ≤ δ)
    (hinit : C * δ < ‖A u₀ - g‖) :
    ∃! n : ℕ, IsLandweberDiscrepancy A P h C δ u₀ g n := by
  have hlim := (exact_residual_decay A P hT hh ht u₀ y f hy hw).1
  have hpos : 0 < (C - 1) * δ := mul_pos (sub_pos.mpr hC) hδ
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  have hex : ∃ n, ‖A (A.preconditionedLandweber P h u₀ g n) - g‖ ≤ C * δ := by
    refine ⟨m, ?_⟩
    have hb := (residual_norm_bounds A P hQ hh hq u₀ f g hnoise m).1
    linarith
  classical
  let n := Nat.find hex
  have hn : ‖A (A.preconditionedLandweber P h u₀ g n) - g‖ ≤ C * δ := Nat.find_spec hex
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn0
    have := hn
    simp only [hn0, preconditionedLandweber_zero] at this
    exact (not_lt_of_ge this) hinit
  have hnprev : C * δ < ‖A (A.preconditionedLandweber P h u₀ g (n - 1)) - g‖ := by
    apply lt_of_not_ge
    exact Nat.find_min hex (Nat.sub_lt hnpos Nat.one_pos)
  refine ⟨n, ⟨hnpos, hn, hnprev⟩, fun m hm => ?_⟩
  apply ((Nat.find_eq_iff hex).mpr ⟨hm.2.1, ?_⟩).symm
  intro k hk hkres
  have hanti := residual_antitone A P hQ hh hq u₀ g
  exact (not_lt_of_ge ((hanti (Nat.le_sub_one_of_lt hk)).trans hkres)) hm.2.2

private lemma stopping_product_tendsto (r : ℕ → ℝ)
    (hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r n) atTop (𝓝 0))
    (s : ℝ → ℕ) {C : ℝ} (hC : 1 < C)
    (hstop : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < s δ ∧ (C - 1) * δ < r (s δ - 1)) :
    Tendsto (fun δ => (s δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < (C - 1) * ε := mul_pos (sub_pos.mpr hC) hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hp))
  have hNp : 0 < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε / ((N : ℝ) + 1) :=
    (gt_mem_nhds (div_pos hε hNp)).filter_mono nhdsWithin_le_nhds
  have hδpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hstop, hd, hδpos] with δ hstop hd hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
  by_cases hlarge : N ≤ s δ - 1
  · have htail := hN (s δ - 1) hlarge
    have hs : ((s δ - 1 : ℕ) : ℝ) + 1 = (s δ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hstop.1
    rw [hs] at htail
    have hsp : 0 < (s δ : ℝ) := Nat.cast_pos.mpr hstop.1
    have hmul := mul_lt_mul_of_pos_left hstop.2 hsp
    have hf : (C - 1) * ((s δ : ℝ) * δ) < (C - 1) * ε := by
      calc
        (C - 1) * ((s δ : ℝ) * δ) = (s δ : ℝ) * ((C - 1) * δ) := by ring
        _ < (s δ : ℝ) * r (s δ - 1) := hmul
        _ < (C - 1) * ε := htail
    exact (mul_lt_mul_iff_right₀ (sub_pos.mpr hC)).mp hf
  · have hs : s δ ≤ N := by
      by_contra hs
      exact hlarge (Nat.le_sub_one_of_lt (lt_of_not_ge hs))
    have hs' : (s δ : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hs
    calc
      (s δ : ℝ) * δ ≤ ((N : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hs' hδ.le
      _ < ε := by
        have := (lt_div_iff₀ hNp).mp hd
        simpa [mul_comm] using this

/-- Unique discrepancy stopping and convergence of preconditioned Landweber iterates.

Assume `P.comp A` has finite-dimensional range and the same kernel as `A`. Both `P.comp A`
and `A.comp P` are positive, and the positive step size `h` times either operator norm is
less than `2`. The discrepancy factor satisfies `1 < C < 2`. The exact solution `y` of
`A y = f` and the initial point `u₀` both lie in the orthogonal complement of the kernel.
The proof uses the lower bound on `C`. The upper bound is retained from the source statement.

For each `δ > 0` and datum `g` with `‖f - g‖ ≤ δ` and initial residual above `C * δ`, there
is a unique discrepancy index. For any families of data and indices satisfying the noise bound,
initial residual condition, and discrepancy criterion eventually as `δ → 0⁺`, the stopped
iterates converge in norm to `y`. The convergence proof uses the noise bound and the
discrepancy criterion. -/
theorem existsUnique_landweberDiscrepancy_and_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P : H →L[ℝ] H) (u₀ y f : H) (h C : ℝ)
    (hTfinite : FiniteDimensional ℝ (P.comp A).range)
    (hker : (P.comp A).ker = A.ker)
    (hT : (P.comp A).IsPositive) (hQ : (A.comp P).IsPositive)
    (hh : 0 < h) (ht : h * ‖P.comp A‖ < 2) (hq : h * ‖A.comp P‖ < 2)
    (hC : 1 < C ∧ C < 2) (hAy : A y = f)
    (hy : y ∈ A.kerᗮ) (hu₀ : u₀ ∈ A.kerᗮ) :
    (∀ (δ : ℝ) (g : H), 0 < δ → ‖f - g‖ ≤ δ → C * δ < ‖A u₀ - g‖ →
      ∃! n : ℕ, IsLandweberDiscrepancy A P h C δ u₀ g n) ∧
    (∀ (g : ℝ → H) (n : ℝ → ℕ),
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖f - g δ‖ ≤ δ ∧ C * δ < ‖A u₀ - g δ‖) →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), IsLandweberDiscrepancy A P h C δ u₀ (g δ) (n δ)) →
      Tendsto (fun δ => ‖A.preconditionedLandweber P h u₀ (g δ) (n δ) - y‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  let := hTfinite
  have hw : u₀ - y ∈ (P.comp A).range := by
    rw [range_eq_orthogonal_ker _ hT, hker]
    exact A.kerᗮ.sub_mem hu₀ hy
  constructor
  · intro δ g hδ hnoise hinit
    exact exists_crossing A P hT hQ hh ht hq hC.1 hδ u₀ y f g hAy hw hnoise hinit
  · intro g n hdata hstop
    have hdecay := (exact_residual_decay A P hT hh ht u₀ y f hAy hw).2
    have hprod : Tendsto (fun δ => (n δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply stopping_product_tendsto
        (fun k => ‖A (A.preconditionedLandweber P h u₀ f k) - f‖) hdecay n hC.1
      filter_upwards [hdata, hstop] with δ hd hs
      refine ⟨hs.1, ?_⟩
      have hb := (residual_norm_bounds A P hQ hh hq u₀ f (g δ) hd.1 (n δ - 1)).1
      have hc := hs.2.2
      linarith
    obtain ⟨K, hK, hKA⟩ := norm_le_image_on_range A (P.comp A) hT hker
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hboundlim : Tendsto (fun δ => ((n δ : ℝ) * δ) * (h * ‖P‖) +
        (K * (C + 1)) * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hprod.mul_const (h * ‖P‖)).add (hδ.const_mul (K * (C + 1)))
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hboundlim
    filter_upwards [hdata, hstop] with δ hd hs
    have hexactmem : A.preconditionedLandweber P h u₀ f (n δ) - y ∈ (P.comp A).range := by
      rw [exact_error A P h u₀ y f hAy]
      exact mem_range_pow_step _ h hw _
    have hexact : ‖A.preconditionedLandweber P h u₀ f (n δ) - y‖ ≤ K * (C + 1) * δ := by
      calc
        ‖A.preconditionedLandweber P h u₀ f (n δ) - y‖ ≤
            K * ‖A (A.preconditionedLandweber P h u₀ f (n δ) - y)‖ := hKA _ hexactmem
        _ = K * ‖A (A.preconditionedLandweber P h u₀ f (n δ)) - f‖ := by rw [map_sub, hAy]
        _ ≤ K * (‖A (A.preconditionedLandweber P h u₀ (g δ) (n δ)) - g δ‖ + δ) :=
          mul_le_mul_of_nonneg_left
            (residual_norm_bounds A P hQ hh hq u₀ f (g δ) hd.1 (n δ)).2 hK.le
        _ ≤ K * (C * δ + δ) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hs.2.1 δ) hK.le
        _ = K * (C + 1) * δ := by ring
    calc
      ‖A.preconditionedLandweber P h u₀ (g δ) (n δ) - y‖ ≤
          ‖A.preconditionedLandweber P h u₀ (g δ) (n δ) -
            A.preconditionedLandweber P h u₀ f (n δ)‖ +
          ‖A.preconditionedLandweber P h u₀ f (n δ) - y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (n δ : ℝ) * h * ‖P‖ * δ + K * (C + 1) * δ :=
        add_le_add (iterate_comparison A P hT hh ht u₀ f (g δ) hd.1 (n δ)) hexact
      _ = ((n δ : ℝ) * δ) * (h * ‖P‖) + (K * (C + 1)) * δ := by ring

end ContinuousLinearMap
