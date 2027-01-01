/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Founder

/-!
# Distinct endpoint times

Resample a coordinate of maximal depth. Its potential lifetime end has a continuous law
conditional on all other cell coordinates. This applies even to potential cells never born.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal unitInterval

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0

variable {b d : ℝ}

private theorem clock_avoids (hg : 0 < b + d) (a : ℝ) :
    ∀ᵐ y ∂cellLaw 0, -Real.log (y.1 : ℝ) / (b + d) ≠ a := by
  have hn : expMeasure (b + d) {a} = 0 := by
    unfold expMeasure gammaMeasure
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  have he : ∀ᵐ v : I, -Real.log (v : ℝ) / (b + d) ≠ a := by
    rw [(hasLaw_negLog hg).ae_iff (p := fun x ↦ x ≠ a) (by fun_prop)]
    simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using hn
  unfold cellLaw
  exact measurePreserving_fst.quasiMeasurePreserving.ae he

private theorem measurable_finish (s : ℕ → ℝ≥0∞) (b d : ℝ) (c : Cell) :
    Measurable fun w ↦ finish s b d w c := by
  unfold finish start lifetime
  exact (measurable_const.add (measurable_birth b d c.1 c.2)).add (by fun_prop)

private theorem refresh_avoids (s : ℕ → ℝ≥0∞) (hg : 0 < b + d) (c : Cell) {f : Ω → ℝ}
    (hm : Measurable f) (h : ∀ w y, f (Function.update w c y) = f w) :
    ∀ᵐ w ∂P, finish s b d w c ≠ f w := by
  have hp : Measurable fun w ↦ finish s b d w c ≠ f w :=
    ((measurable_finish s b d c).eq hm).not
  apply ((refresh c).hasLaw.ae_iff hp).mp
  apply (Measure.ae_prod_iff_ae_ae (hp.comp (refresh c).measurable).setOf).mpr
  refine Eventually.of_forall fun w ↦ ?_
  filter_upwards [clock_avoids hg (f w - start s b d c w)] with y hy
  intro he
  rw [h w y, finish, (refresh_birth s b d c c w y le_rfl).2, add_comm] at he
  apply hy
  simp only [← he, add_sub_cancel_right, lifetime, Function.update_self]

/-- At positive total rate, all distinct potential cells of a fixed scheduled forest have
almost surely distinct lifetime endpoints. -/
public theorem finish_injective (s : ℕ → ℝ≥0∞) (hg : 0 < b + d) :
    ∀ᵐ w ∂P, Function.Injective (finish s b d w) := by
  have h (c a : Cell) (hne : c ≠ a) (hle : a.2.length ≤ c.2.length) :
      ∀ᵐ w ∂P, finish s b d w c ≠ finish s b d w a := by
    refine refresh_avoids s hg c (measurable_finish s b d a) fun w y ↦ ?_
    simp only [finish, (refresh_birth s b d a c w y hle).2, lifetime,
      Function.update_of_ne hne.symm]
  unfold Function.Injective
  refine ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun a ↦ ?_
  by_cases hn : c = a
  · exact Eventually.of_forall fun _ _ ↦ hn
  rcases le_total a.2.length c.2.length with hl | hl
  · exact (h c a hn hl).mono fun _ h' he ↦ (h' he).elim
  · exact (h a c (Ne.symm hn) hl).mono fun _ h' he ↦ (h' he.symm).elim

/-- For positive clone event rate, the scheduled clone endpoints are almost surely all
distinct and avoid every potential wild endpoint and every real root start. -/
public theorem endpoints_ae (n : ℕ) (a e ν : ℝ) (hg : 0 < b + d) :
    ∀ᵐ ω ∂TwoTypeBirthDeath.noiseLaw,
      let s := schedule n a e ν (ω.1, ω.2.1)
      let F := finish s b d (rows ω.2.2)
      Function.Injective F ∧ (∀ c i, F c ≠ (s i).toReal) ∧
        ∀ c j, F c ≠ finish (initial n) a e ω.1 j := by
  let S := schedule n a e ν
  let F := fun (z : Environment × Ω) c ↦ finish (S z.1) b d z.2 c
  have hm (i : ℕ) : Measurable fun z : Environment × Ω ↦ (S z.1 i).toReal :=
    ((measurable_pi_apply i).comp
      ((measurable_schedule n a e ν).comp measurable_fst)).ennreal_toReal
  have hf (c : Cell) : Measurable fun z ↦ F z c := by
    unfold F finish start lifetime
    exact ((hm c.1).add ((measurable_birth b d c.1 c.2).comp measurable_snd)).add (by fun_prop)
  apply ae_rows (E := fun x w ↦ Function.Injective (finish (S x) b d w) ∧
    (∀ c i, finish (S x) b d w c ≠ (S x i).toReal) ∧
      ∀ c j, finish (S x) b d w c ≠ finish (initial n) a e x.1 j)
  · unfold Function.uncurry Function.Injective
    refine Measurable.and ?_ (Measurable.and ?_ ?_)
    · exact Measurable.forall fun c ↦ Measurable.forall fun j ↦
        ((hf c).eq (hf j)).imp measurable_const
    · exact Measurable.forall fun c ↦ Measurable.forall fun i ↦ ((hf c).eq (hm i)).not
    · exact Measurable.forall fun c ↦ Measurable.forall fun j ↦
        ((hf c).eq ((measurable_finish (initial n) a e j).comp measurable_fst.fst)).not
  · refine Eventually.of_forall fun x ↦ (finish_injective (S x) hg).and (Eventually.and ?_ ?_)
    · exact ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun i ↦
        refresh_avoids (S x) hg c (f := fun _ ↦ (S x i).toReal) measurable_const (fun _ _ ↦ rfl)
    · exact ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦
        refresh_avoids (S x) hg c (f := fun _ ↦ finish (initial n) a e x.1 j) measurable_const
          (fun _ _ ↦ rfl)

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
