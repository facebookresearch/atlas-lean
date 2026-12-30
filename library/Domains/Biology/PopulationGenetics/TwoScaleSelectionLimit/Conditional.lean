/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Increments
import MathlibExt.Probability.Causality.AugmentedIPW.HahnVariance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Past multipliers in the generator formula

For finite measures, the pull-out property turns centering on every past event into
orthogonality against a measurable multiplier whenever the product is integrable.
-/

open MeasureTheory Set Filter
open MathlibExt.Probability.Causality.AugmentedIPW
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Apply `HahnVariance.integral_comp_mul_eq_zero_of_condExp` to the identity into the
coarser measurable space, after checking centering on its events. -/
private lemma integral_weight_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z W : Ω → ℝ}
    (hz : Integrable Z P) (hw : Measurable[m] W) (hp : Integrable (fun ω => W ω * Z ω) P)
    (he : ∀ A, MeasurableSet[m] A → (∫ ω in A, Z ω ∂P) = 0) :
    (∫ ω, W ω * Z ω ∂P) = 0 := by
  have hz' : (fun _ => (0 : ℝ)) =ᵐ[P] P[Z | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hz (fun _ _ _ => (integrable_const _).integrableOn)
      (fun A hA _ => by simp [he A hA]) stronglyMeasurable_const.aestronglyMeasurable
  have hid : Measurable[mΩ, m] (@id Ω) := measurable_id.mono hm le_rfl
  exact HahnVariance.integral_comp_mul_eq_zero_of_condExp
    hid hw hz hp (by rw [MeasurableSpace.comap_id]; exact hz'.symm)

/-- For a filtration under a finite measure, a strongly adapted integrable real process
whose increments integrate to zero over every event at the earlier time is a martingale. -/
public lemma martingale_of_increments {ι : Type*} [Preorder ι] {ℱ : Filtration ι mΩ}
    {M : ι → Ω → ℝ} (ha : StronglyAdapted ℱ M) (hi : ∀ t, Integrable (M t) P)
    (he : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A → (∫ ω in A, M t ω - M s ω ∂P) = 0) :
    Martingale M ℱ P := by
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm⟩
  intro A hA _
  have h := he s t hst A hA
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn, sub_eq_zero] at h
  exact h.symm

/-- A martingale increment integrates to zero against any multiplier measurable at the
earlier time, under a finite measure, provided the product is integrable. -/
public lemma martingale_weight {ι : Type*} [Preorder ι] {ℱ : Filtration ι mΩ}
    {M : ι → Ω → ℝ} (h : Martingale M ℱ P) {s t : ι} (hst : s ≤ t) {W : Ω → ℝ}
    (hw : Measurable[ℱ s] W) (hi : Integrable (fun ω => W ω * (M t ω - M s ω)) P) :
    (∫ ω, W ω * (M t ω - M s ω) ∂P) = 0 := by
  apply integral_weight_zero (ℱ.le s) (Z := fun ω => M t ω - M s ω)
    ((h.integrable t).sub (h.integrable s)) hw hi
  intro A hA
  rw [integral_sub (h.integrable t).integrableOn (h.integrable s).integrableOn,
    h.setIntegral_eq hst hA, sub_self]

variable {m n : ℕ+} {w σ ρ : ℝ} (e : Evolution m n w σ ρ P)

private lemma centered_dynamics (F : Configuration m n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[e.past s] A) :
    (∫ ω in A, F (e.X t ω) - F (e.X s ω) -
      (∫ u in Ioc s t, accelerated w σ ρ F (e.X u ω)) ∂P) = 0 := by
  have hi (u) := integrable_config (P := P.restrict A) (e.measurable_at u) F
  have hG : Integrable (Function.uncurry (fun u ω => accelerated w σ ρ F (e.X u ω)))
      ((volume.restrict (Ioc s t)).prod (P.restrict A)) :=
    integrable_config e.measurable (accelerated w σ ρ F)
  rw [integral_sub (f := fun ω => F (e.X t ω) - F (e.X s ω))
    (g := fun ω => ∫ u in Ioc s t, accelerated w σ ρ F (e.X u ω))
    ((hi t).sub (hi s)) hG.integral_prod_right, e.dynkin F hs ht ha,
    integral_integral_swap hG, sub_self]

/-- The conditional generator identity under a finite measure tested by a bounded multiplier
measurable at `s`, for any pair of real times `0 ≤ s ≤ t`. -/
public theorem Evolution.weighted (F : Configuration m n → ℝ) {W : Ω → ℝ} {s t K : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hw : Measurable[e.past s] W) (hb : ∀ ω, ‖W ω‖ ≤ K) :
    (∫ ω, W ω * F (e.X t ω) ∂P) - (∫ ω, W ω * F (e.X s ω) ∂P) =
      ∫ u in Ioc s t, ∫ ω, W ω * accelerated w σ ρ F (e.X u ω) ∂P := by
  let G := accelerated w σ ρ F
  have hw' := (hw.mono (e.past.le s) le_rfl).aestronglyMeasurable (μ := P)
  have hG := integrable_config (P := (volume.restrict (Ioc s t)).prod P) e.measurable G
  have hF (v : ℝ) := integrable_config (P := P) (e.measurable_at v) F
  have hZ : Integrable (fun ω => F (e.X t ω) - F (e.X s ω) -
      (∫ u in Ioc s t, G (e.X u ω))) P := ((hF t).sub (hF s)).sub hG.integral_prod_right
  have hU : Integrable (Function.uncurry (fun u ω => W ω * G (e.X u ω)))
      ((volume.restrict (Ioc s t)).prod P) :=
    hG.bdd_mul ((hw.mono (e.past.le s) le_rfl).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun u => hb u.2))
  have hp := integral_weight_zero (e.past.le s) hZ hw
    (hZ.bdd_mul hw' (Eventually.of_forall hb)) (fun _ ha => centered_dynamics e F hs ht ha)
  simp only [mul_sub, ← integral_const_mul] at hp
  have ht' := (hF t).bdd_mul hw' (Eventually.of_forall hb)
  have hs' := (hF s).bdd_mul hw' (Eventually.of_forall hb)
  change _ = ∫ u in Ioc s t, ∫ ω, W ω * G (e.X u ω) ∂P
  rw [← integral_sub ht' hs', ← sub_eq_zero, integral_integral_swap hU,
    ← integral_sub (f := fun ω => W ω * F (e.X t ω) - W ω * F (e.X s ω))
      (g := fun ω => ∫ u in Ioc s t, W ω * G (e.X u ω)) (ht'.sub hs') hU.integral_prod_right]
  exact hp

end Domains.Biology.PopulationGenetics.TwoScaleSelection
