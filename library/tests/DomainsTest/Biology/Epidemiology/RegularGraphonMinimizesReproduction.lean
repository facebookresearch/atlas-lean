/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.RegularGraphonMinimizesReproduction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Tests for regular graphons minimizing the reproduction number

On the one-point Dirac space, the constant graphon `W ≡ 1/2` with
`β = 2`, `θ = 3`, `γ = 5` has constant degree `1/2` and mean `1/2`, so the
theorem gives `R₀ = 2 * 3 * (1/2) / 5 = 3/5`, checked against the independent
computation for the scalar operator `(3/5) • 1`. The constant graphon
`W ≡ 3/4` has mean `3/4`, strictly above `p = 1/2`, so the lower-bound half
gives `3/5 ≤ R₀`, while the independent computation gives `R₀ = 9/10`,
strictly above the bound; the regular graphon attains the minimum.

On uniformly weighted `Bool`, the graphon with matrix `[[1, 0], [0, 0]]`
in the order `true, false` has
degrees `1/2` and `0`, and mean degree `1/4`. The theorem gives the bound
`3/10 ≤ R₀`, while the independent projection calculation gives `R₀ = 3/5`.
The nonconstant off-diagonal graphon has constant degree `1/2`; the theorem
gives `R₀ = 3/5`, independently checked using the coordinate swap squared.

These examples test the corollary of Jean-François Delmas, Dylan Dronnier and
Pierre-André Zitt, "An Infinite-Dimensional SIS Model", arXiv (2020),
Corollary 1.8, https://doi.org/10.48550/arXiv.2006.08241. Published version:
Journal of Differential Equations 313 (2022), 1–53,
https://doi.org/10.1016/j.jde.2021.12.024; the locator refers to the arXiv version.
-/

open Filter MeasureTheory
open scoped ENNReal
open WantedExt.Biology.Epidemiology.RegularGraphonMinimizesReproductionWanted

namespace DomainsTest.Biology.Epidemiology.RegularGraphonMinimizesReproduction

private abbrev Point := PUnit.{1}

local notation "μ₁" => Measure.dirac (PUnit.unit : Point)

local notation "E" => Lp ℝ 2 μ₁

private theorem mem_half : ((1/2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [Set.mem_Icc]

private theorem mem_three_quarter : ((3/4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [Set.mem_Icc]

private theorem graphon_const (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsGraphon (fun _ _ : Point => c) :=
  ⟨measurable_const, fun _ _ => rfl, fun _ _ => hc⟩

private theorem deg_const (c : ℝ) (x : Point) :
    graphonDegree μ₁ (fun _ _ : Point => c) x = c := by
  simp only [graphonDegree, integral_dirac]

private theorem mean_const (c : ℝ) :
    meanDegree μ₁ (fun _ _ : Point => c) = c := by
  have e : (∫ x, graphonDegree μ₁ (fun _ _ : Point => c) x ∂μ₁)
      = ∫ _ : Point, c ∂μ₁ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => deg_const c x)
  calc meanDegree μ₁ (fun _ _ : Point => c)
      = ∫ x, graphonDegree μ₁ (fun _ _ : Point => c) x ∂μ₁ := rfl
    _ = ∫ _ : Point, c ∂μ₁ := e
    _ = c := integral_dirac _ _

private theorem action_const (c K0 : ℝ) (φ : E)
    (hK0 : ∀ x : Point, K0 * φ x = (2 * 3 / 5) * (c * φ x)) :
    ((((K0 : ℝ) • (1 : E →L[ℝ] E)) φ : E) : Point → ℝ) =ᵐ[μ₁]
      fun x => (2 * 3 / 5) * ∫ y, (fun _ _ : Point => c) x y * φ y ∂μ₁ := by
  have h := Lp.coeFn_smul K0 φ
  rw [ae_dirac_eq] at h ⊢
  simp only [Filter.EventuallyEq, Filter.eventually_pure, smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul, integral_dirac] at h ⊢
  rw [h]
  exact hK0 _

local notation "Khalf" => ((3/5 : ℝ) • (1 : E →L[ℝ] E))

private theorem hK_half : ∀ φ : E,
    (((Khalf) φ : E) : Point → ℝ) =ᵐ[μ₁]
      fun x => (2 * 3 / 5) * ∫ y, (fun _ _ : Point => (1/2 : ℝ)) x y * φ y ∂μ₁ :=
  fun φ => action_const (1/2) (3/5) φ (fun _ => by ring)

private theorem hmain_half :
    (meanDegree μ₁ (fun _ _ : Point => (1/2 : ℝ)) ≥ 1/2 →
      2 * 3 * (1/2) / 5 ≤ gelfandRadius Khalf) ∧
    ((∀ x, graphonDegree μ₁ (fun _ _ : Point => (1/2 : ℝ)) x = 1/2) →
      gelfandRadius Khalf = 2 * 3 * (1/2) / 5) :=
  minimizes_R0_of_constantDegree (μ := μ₁)
    (fun _ _ : Point => (1/2 : ℝ)) 2 3 5 (1/2) (by norm_num) (by norm_num)
    (by norm_num) mem_half (graphon_const (1/2) mem_half) Khalf hK_half

private theorem onePoint_nontrivial : Nontrivial E := by
  let h : MemLp (fun _ : Point => (1 : ℝ)) 2 μ₁ := memLp_const 1
  refine ⟨⟨h.toLp _, 0, ?_⟩⟩
  intro heq
  have he : (fun _ : Point => (1 : ℝ)) =ᵐ[μ₁] 0 :=
    h.coeFn_toLp.symm.trans (heq ▸ Lp.coeFn_zero ℝ 2 μ₁)
  simp [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure] at he

example : gelfandRadius Khalf = 3/5 := by
  have hval : gelfandRadius Khalf = 2 * 3 * (1/2) / 5 :=
    hmain_half.2 (fun x => deg_const (1/2) x)
  rw [hval]
  norm_num

example : gelfandRadius Khalf = 3/5 := by
  let : Nontrivial E := onePoint_nontrivial
  rw [gelfandRadius_smul, gelfandRadius_one]
  norm_num

local notation "Kthree" => ((9/10 : ℝ) • (1 : E →L[ℝ] E))

private theorem hK_three : ∀ φ : E,
    (((Kthree) φ : E) : Point → ℝ) =ᵐ[μ₁]
      fun x => (2 * 3 / 5) * ∫ y, (fun _ _ : Point => (3/4 : ℝ)) x y * φ y ∂μ₁ :=
  fun φ => action_const (3/4) (9/10) φ (fun _ => by ring)

private theorem hmain_three :
    (meanDegree μ₁ (fun _ _ : Point => (3/4 : ℝ)) ≥ 1/2 →
      2 * 3 * (1/2) / 5 ≤ gelfandRadius Kthree) ∧
    ((∀ x, graphonDegree μ₁ (fun _ _ : Point => (3/4 : ℝ)) x = 1/2) →
      gelfandRadius Kthree = 2 * 3 * (1/2) / 5) :=
  minimizes_R0_of_constantDegree (μ := μ₁)
    (fun _ _ : Point => (3/4 : ℝ)) 2 3 5 (1/2) (by norm_num) (by norm_num)
    (by norm_num) mem_half (graphon_const (3/4) mem_three_quarter) Kthree hK_three

private theorem hmean_three : meanDegree μ₁ (fun _ _ : Point => (3/4 : ℝ)) ≥ 1/2 := by
  rw [mean_const]
  norm_num

example : (3/5 : ℝ) ≤ gelfandRadius Kthree := by
  calc (3/5 : ℝ) = 2 * 3 * (1/2) / 5 := by norm_num
    _ ≤ gelfandRadius Kthree := hmain_three.1 hmean_three

example : (3/5 : ℝ) < gelfandRadius Kthree := by
  have hrad : gelfandRadius Kthree = 9/10 := by
    let : Nontrivial E := onePoint_nontrivial
    rw [gelfandRadius_smul, gelfandRadius_one]
    norm_num
  rw [hrad]
  norm_num

local instance : MeasurableSpace Bool := ⊤

local notation "μ₂" => ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false))

local notation "E₂" => Lp ℝ 2 μ₂

private instance : IsProbabilityMeasure μ₂ := by
  constructor
  norm_num [smul_apply, add_apply]
  rw [← mul_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private theorem integral_two (f : Bool → ℝ) :
    (∫ x, f x ∂μ₂) = (f true + f false) / 2 := by
  rw [integral_smul_measure, integral_add_measure]
  · simp [integral_dirac, smul_eq_mul]; ring
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)

private theorem ae_two (p : Bool → Prop) : (∀ᵐ x ∂μ₂, p x) ↔ ∀ x, p x := by
  simp only [Measure.ae_ennreal_smul_measure_iff
    (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0), ae_add_measure_iff, ae_dirac_eq, eventually_pure]
  constructor
  · rintro ⟨ht, hf⟩ x; cases x <;> assumption
  · intro h; exact ⟨h true, h false⟩

private def spike (x : Bool) : ℝ := if x then 1 else 0

private theorem spike_mem : MemLp spike 2 μ₂ :=
  MemLp.of_bound (measurable_of_finite spike).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by cases x <;> norm_num [spike])

private noncomputable def e₂ : E₂ := spike_mem.toLp spike

private theorem e₂_apply (x : Bool) : e₂ x = spike x :=
  (ae_two _).mp spike_mem.coeFn_toLp x

private theorem inner_spike (φ : E₂) : inner ℝ e₂ φ = φ true / 2 := by
  rw [L2.inner_def, integral_two]
  simp [e₂_apply, spike, RCLike.inner_apply]

private noncomputable def P₂ : E₂ →L[ℝ] E₂ :=
  (2 : ℝ) • InnerProductSpace.rankOne ℝ e₂ e₂

private theorem P₂_apply (φ : E₂) : P₂ φ = (φ true) • e₂ := by
  change (2 : ℝ) • (inner ℝ e₂ φ • e₂) = _
  rw [inner_spike, smul_smul]
  congr 1
  ring

private theorem e₂_norm_sq : ‖e₂‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_spike, e₂_apply]
  norm_num [spike]

private instance : Nontrivial E₂ := by
  refine ⟨⟨e₂, 0, ?_⟩⟩
  intro h
  have hs := e₂_norm_sq
  rw [h, norm_zero] at hs
  norm_num at hs

private theorem P₂_point (φ : E₂) (x : Bool) : P₂ φ x = φ true * spike x := by
  rw [P₂_apply]
  simpa only [Pi.smul_apply, smul_eq_mul, e₂_apply] using
    (ae_two _).mp (Lp.coeFn_smul (φ true) e₂) x

private theorem P₂_norm : ‖P₂‖ = 1 := by
  rw [P₂, norm_smul, InnerProductSpace.norm_rankOne, ← pow_two, e₂_norm_sq]
  norm_num

private theorem P₂_idempotent : IsIdempotentElem P₂ := by
  apply ContinuousLinearMap.ext
  intro φ
  change P₂ (P₂ φ) = P₂ φ
  calc P₂ (P₂ φ) = (P₂ φ true) • e₂ := P₂_apply _
    _ = (φ true) • e₂ := by rw [P₂_point]; simp [spike]
    _ = P₂ φ := (P₂_apply φ).symm

private theorem P₂_radius : gelfandRadius P₂ = 1 := by
  calc gelfandRadius P₂ = gelfandRadius (1 : E₂ →L[ℝ] E₂) := by
        apply gelfandRadius_eq_of_norm_pow_eq
        intro n
        cases n with
        | zero => simp
        | succ n => rw [P₂_idempotent.pow_succ_eq, P₂_norm]; simp
    _ = 1 := gelfandRadius_one

private def Wdiag (x y : Bool) : ℝ := spike x * spike y

private theorem Wdiag_graphon : IsGraphon Wdiag := by
  refine ⟨measurable_of_finite _, ?_, ?_⟩
  · intro x y; simp only [Wdiag, mul_comm]
  · intro x y; cases x <;> cases y <;> norm_num [Wdiag, spike, Set.mem_Icc]

private theorem Wdiag_degree (x : Bool) : graphonDegree μ₂ Wdiag x = spike x / 2 := by
  rw [graphonDegree, integral_two]
  simp [Wdiag, spike]

private theorem Wdiag_mean : meanDegree μ₂ Wdiag = 1 / 4 := by
  rw [meanDegree, integral_two, Wdiag_degree, Wdiag_degree]
  norm_num [spike]

private theorem Wdiag_nonconstant :
    graphonDegree μ₂ Wdiag true ≠ graphonDegree μ₂ Wdiag false := by
  rw [Wdiag_degree, Wdiag_degree]
  norm_num [spike]

local notation "Kdiag" => ((3 / 5 : ℝ) • P₂)

private theorem Kdiag_kernel (φ : E₂) :
    (Kdiag φ : Bool → ℝ) =ᵐ[μ₂]
      fun x => (2 * 3 / 5) * ∫ y, Wdiag x y * φ y ∂μ₂ := by
  filter_upwards [Lp.coeFn_smul (3 / 5 : ℝ) (P₂ φ)] with x hx
  rw [smul_apply, hx, Pi.smul_apply, smul_eq_mul,
    P₂_point, integral_two]
  cases x <;> simp [Wdiag, spike]
  ring

private theorem Kdiag_lower : (3 / 10 : ℝ) ≤ gelfandRadius Kdiag := by
  have h := (minimizes_R0_of_constantDegree (μ := μ₂) Wdiag 2 3 5 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Set.mem_Icc])
    Wdiag_graphon Kdiag Kdiag_kernel).1 (by rw [Wdiag_mean])
  norm_num at h ⊢
  exact h

private theorem Kdiag_radius : gelfandRadius Kdiag = 3 / 5 := by
  rw [gelfandRadius_smul, P₂_radius]
  norm_num

example : (3 / 10 : ℝ) ≤ gelfandRadius Kdiag ∧ gelfandRadius Kdiag = 3 / 5 ∧
    graphonDegree μ₂ Wdiag true ≠ graphonDegree μ₂ Wdiag false :=
  ⟨Kdiag_lower, Kdiag_radius, Wdiag_nonconstant⟩

private theorem not_preserving : MeasurePreserving Bool.not μ₂ μ₂ := by
  refine ⟨measurable_of_finite _, ?_⟩
  rw [Measure.map_smul (1 / 2 : ℝ≥0∞) (measurable_of_finite Bool.not).aemeasurable,
    Measure.map_add _ _ (measurable_of_finite Bool.not)]
  simp only [Measure.map_dirac, Bool.not_true, Bool.not_false]
  rw [add_comm]

private noncomputable def S₂ : E₂ →L[ℝ] E₂ :=
  (Lp.compMeasurePreservingₗᵢ ℝ Bool.not not_preserving).toContinuousLinearMap

private theorem S₂_point (φ : E₂) (x : Bool) : S₂ φ x = φ (!x) :=
  (ae_two _).mp (Lp.coeFn_compMeasurePreserving φ not_preserving) x

private theorem S₂_sq : S₂ ^ 2 = 1 := by
  apply ContinuousLinearMap.ext
  intro φ
  change S₂ (S₂ φ) = φ
  apply Lp.ext
  exact (ae_two _).mpr fun x => by rw [S₂_point, S₂_point]; simp

private theorem S₂_radius : gelfandRadius S₂ = 1 := by
  have h := gelfandRadius_pow S₂ 2
  rw [S₂_sq, gelfandRadius_one] at h
  nlinarith [gelfandRadius_nonneg S₂]

private def Woff (x y : Bool) : ℝ := if x = y then 0 else 1

private theorem Woff_graphon : IsGraphon Woff := by
  refine ⟨measurable_of_finite _, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y; cases x <;> cases y <;> norm_num [Woff, Set.mem_Icc]

private theorem Woff_degree (x : Bool) : graphonDegree μ₂ Woff x = 1 / 2 := by
  rw [graphonDegree, integral_two]
  cases x <;> norm_num [Woff]

private theorem Woff_nonconstant : Woff true true ≠ Woff true false := by
  norm_num [Woff]

local notation "Koff" => ((3 / 5 : ℝ) • S₂)

private theorem Koff_kernel (φ : E₂) :
    (Koff φ : Bool → ℝ) =ᵐ[μ₂]
      fun x => (2 * 3 / 5) * ∫ y, Woff x y * φ y ∂μ₂ := by
  filter_upwards [Lp.coeFn_smul (3 / 5 : ℝ) (S₂ φ)] with x hx
  rw [smul_apply, hx, Pi.smul_apply, smul_eq_mul,
    S₂_point, integral_two]
  cases x <;> simp [Woff] <;> ring

private theorem Koff_equality : gelfandRadius Koff = 3 / 5 := by
  have h := (minimizes_R0_of_constantDegree (μ := μ₂) Woff 2 3 5 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Set.mem_Icc])
    Woff_graphon Koff Koff_kernel).2 Woff_degree
  norm_num at h ⊢
  exact h

private theorem Koff_radius : gelfandRadius Koff = 3 / 5 := by
  rw [gelfandRadius_smul, S₂_radius]
  norm_num

example : gelfandRadius Koff = 3 / 5 ∧ (∀ x, graphonDegree μ₂ Woff x = 1 / 2) ∧
    Woff true true ≠ Woff true false :=
  ⟨Koff_equality, Woff_degree, Woff_nonconstant⟩

end DomainsTest.Biology.Epidemiology.RegularGraphonMinimizesReproduction
