/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Paths
public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Testing
import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Forms
import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Primitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# The injection path equation

Solve once in the four-component graph space. The result below accepts any terminal
primitive pair supported in a single component, before choosing the spatial test.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (surfaceMeasure)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] [IsFiniteMeasure (volume.restrict Ω)]
  [IsFiniteMeasure (surfaceMeasure Ω)]

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "μ" => volume.restrict Ω
local notation "σ" => surfaceMeasure Ω
local notation "𝓧" => Lp (Four V) 2 τ
local notation "𝓠" => Lp ℝ 2 (Measure.prod τ μ)
local notation "𝓢" => Lp ℝ 2 (Measure.prod τ σ)

variable (e : V →ₗᵢ[ℝ] Triple Ω)
  (U : Fin 4 → Lp (Four V) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
    Lp ℝ 2 (Measure.prod (volume.restrict (Ioo 0 T)) (volume.restrict Ω)))
  (D : Fin 4 → Fin n → Lp (Four V) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
    Lp ℝ 2 (Measure.prod (volume.restrict (Ioo 0 T)) (volume.restrict Ω)))
  (Z : Fin 4 → Lp (Four V) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
    Lp ℝ 2 (Measure.prod (volume.restrict (Ioo 0 T)) (surfaceMeasure Ω)))

omit [CompleteSpace V] [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure σ] in
private theorem proj_inner (hU : ∀ (x : 𝓧) i, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, U i x (t, y) = (e (x t i)).fst y)
    (u z : 𝓧) (i : Fin 4) (hz : ∀ᵐ t ∂τ, ∀ j, j ≠ i → z t j = 0) :
    (∫ t, ⟪project e (u t), project e (z t)⟫ ∂τ) = ⟪U i u, U i z⟫ := by
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hU u i, hU z i, hz] with t hu ht htz
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [project_apply, project_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, ht] with y h₁ h₂
    rw [h₁, h₂]
  · intro j _ hj
    simp [project_apply, htz j hj]
  · simp

omit [CompleteSpace V] in
private theorem sparse {i j : Fin 4} (hji : j ≠ i) (w : 𝓧)
    (hw : ∀ᵐ t ∂τ, ∀ k, k ≠ i → w t k = 0)
    (hU : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, U j w (t, y) = (e (w t j)).fst y)
    (hD : ∀ k, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, D j k w (t, y) = (e (w t j)).snd.fst k y)
    (hZ : ∀ᵐ t ∂τ, ∀ᵐ y ∂σ, Z j w (t, y) = (e (w t j)).snd.snd y) :
    U j w = 0 ∧ (∀ k, D j k w = 0) ∧ Z j w = 0 := by
  have h₀ {m : Measure (E n)} [IsFiniteMeasure m] (f : Lp ℝ 2 (Measure.prod τ m))
      (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂m, f (t, y) = (0 : Lp ℝ 2 m) y) : f = 0 := by
    apply Lp.ext
    refine (equal_slices (Lp.aestronglyMeasurable _).aemeasurable
      (aemeasurable_const (b := (0 : ℝ))) ?_).trans (Lp.coeFn_zero ℝ 2 _).symm
    filter_upwards [hf] with t ht
    filter_upwards [ht, Lp.coeFn_zero ℝ 2 m] with y hy hy'
    exact hy.trans hy'
  refine ⟨h₀ _ ?_, fun k => h₀ _ ?_, h₀ _ ?_⟩
  · filter_upwards [hw, hU] with t ht hu
    simpa only [ht j hji, map_zero, WithLp.zero_fst] using hu
  · filter_upwards [hw, hD k] with t ht hd
    simpa only [ht j hji, map_zero, WithLp.zero_snd, WithLp.zero_fst, PiLp.zero_apply] using hd
  · filter_upwards [hw, hZ] with t ht hz
    simpa only [ht j hji, map_zero, WithLp.zero_snd] using hz

set_option maxHeartbeats 400000 in
-- The adjoint identity is specialized to two cylinder measures and all four coordinate maps.
/-- On the injection graph embedded isometrically in the spatial triples, assume the
coordinate norm and trace estimates and almost everywhere slice identities below. A positive
diffusion lower bound, bounded reaction and feedback operators, and a square-integrable
lateral load give a shifted solution. The projected path is continuous and starts at zero.
Each pair consisting of a test path and its terminal
primitive supported in component `i` satisfies the shifted balance with load only for `i = 3`.
The time, volume and boundary measures are finite. -/
public theorem path_solution (A : Fin 4 → 𝓠 →L[ℝ] 𝓠) (R : Fin 4 → Fin 4 → 𝓠 →L[ℝ] 𝓠)
    (B : 𝓢 →L[ℝ] 𝓢) (g : ℝ × E n → ℝ) (hg : MemLp g 2 (Measure.prod τ σ))
    {a C δ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hA : ∀ i y, δ * ‖y‖ ^ 2 ≤ ⟪A i y, y⟫)
    (hU : ∀ (x : 𝓧) i, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, U i x (t, y) = (e (x t i)).fst y)
    (hD : ∀ (x : 𝓧) i k, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, D i k x (t, y) = (e (x t i)).snd.fst k y)
    (hZ : ∀ (x : 𝓧) i, ∀ᵐ t ∂τ, ∀ᵐ y ∂σ, Z i x (t, y) = (e (x t i)).snd.snd y)
    (hn : ∀ x, ‖x‖ ^ 2 = (∑ i, ‖U i x‖ ^ 2) + (∑ i, ∑ k, ‖D i k x‖ ^ 2) + ∑ i, ‖Z i x‖ ^ 2)
    (ht : ∀ x r, r ∈ Ioc 0 a → r * (∑ i, ‖Z i x‖ ^ 2) ≤ C *
      ((∑ i, ‖U i x‖ ^ 2) + r ^ 2 * ∑ i, ∑ k, ‖D i k x‖ ^ 2)) :
    ∃ (l : ℝ) (u : 𝓧) (p : ℝ → Values Ω) (G : 𝓢), Continuous p ∧ p 0 = 0 ∧
      (∀ᵐ t ∂τ, p t = project e (u t)) ∧
      (∀ᵐ z ∂Measure.prod τ σ, G z = Real.exp (-(l * z.1)) * g z) ∧
      ∀ (i : Fin 4) (z w : 𝓧), (∀ᵐ t ∂τ, w t = ∫ s in Ioi t, z s ∂τ) →
        (∀ᵐ t ∂τ, ∀ j, j ≠ i → z t j = 0) → (∀ᵐ t ∂τ, ∀ j, j ≠ i → w t j = 0) →
        ⟪U i u, U i z⟫ + ((∑ k, ⟪A i (D i k u), D i k w⟫) -
          ⟪∑ j, R i j (U j u), U i w⟫ + l * ⟪U i u, U i w⟫) =
            ⟪if i = 3 then G + B (Z 0 u) else 0, Z i w⟫ := by
  obtain ⟨l, L, hl, hL⟩ := shifted_form U D Z A R B ha hC hδ hA hn ht
  have hm : MemLp (fun z => Real.exp (-(l * z.1)) * g z) 2 (Measure.prod τ σ) :=
    ((time_bound (show Continuous (fun t => Real.exp (-(l * t))) by fun_prop) T).comp_fst
      σ).fun_mul hg
  let G := hm.toLp _
  let F := (Z 3).adjoint G
  obtain ⟨u, p, hp, hp₀, hp', h⟩ := evolution e L F (half_pos hδ) hl
  have hz₀ : (τ) (Iic 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic, disjoint_iff_inter_eq_empty.mp
      (Iic_disjoint_Ioi le_rfl |>.mono_right Ioo_subset_Ioi_self), measure_empty]
  refine ⟨l, u, p, G, hp, hp₀ _ hz₀, hp', hm.coeFn_toLp, ?_⟩
  intro i z w hw hz hw'
  have he : ⟪U i u, U i z⟫ = ⟪F - L u, w⟫ := by
    rw [← proj_inner e U hU u z i hz, h z, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with t ht'
    rw [ht']
  have hs (j : Fin 4) (hj : j ≠ i) :=
    sparse e U D Z hj w hw' (hU w j) (hD w j) (hZ w j)
  rw [inner_sub_left, hL, Finset.sum_eq_single i] at he
  · unfold F at he
    rw [ContinuousLinearMap.adjoint_inner_left] at he
    rw [sum_inner]
    split_ifs with hi
    · subst i; rw [inner_add_left]; linarith
    · rw [(hs 3 (Ne.symm hi)).2.2, inner_zero_right, inner_zero_right] at he
      rw [inner_zero_left]; linarith
  · intro j _ hj
    simp only [(hs j hj).1, (hs j hj).2.1, inner_zero_right, Finset.sum_const_zero,
      sub_zero, mul_zero, add_zero]
  · simp

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
