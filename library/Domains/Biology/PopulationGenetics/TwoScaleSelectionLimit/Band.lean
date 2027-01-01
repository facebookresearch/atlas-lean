/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Law
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# First entry into a band

For a continuous observation, it suffices to prove an integral inequality on each past
event where the current displacement is between `r` and `2r`, and pointwise for terminal
displacements at most `2r`. Indeed, any larger excursion enters the band. On a finite set
of observation times partition by first entry. Openness then reduces the union to countably
many times, without a stopping theorem or extra conditions on the filtration.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {μ : Measure CPath} {ℱ : Filtration ℝ≥0 (borel CPath)}
    {s t : ℝ≥0} {Z : CPath → ℝ} {U : ℝ≥0 → Set CPath}
    (hi : Integrable Z μ) (hm : ∀ u ∈ Icc s t, MeasurableSet[ℱ u] (U u))
    (he : ∀ u ∈ Icc s t, ∀ A ⊆ U u, MeasurableSet[ℱ u] A → (∫ p in A, Z p ∂μ) ≤ 0)

include hi hm he in
private lemma finite_entry (L : Finset ℝ≥0) (hL : ∀ u ∈ L, u ∈ Icc s t) :
    (∫ p in ⋃ u ∈ L, U u, Z p ∂μ) ≤ 0 := by
  induction L using Finset.induction_on_max with
  | empty => simp
  | insert u L hu ih =>
    have hut := hL u (Finset.mem_insert_self _ _)
    have hl (v) (hv : v ∈ L) := hL v (Finset.mem_insert_of_mem hv)
    have hB : MeasurableSet[ℱ u] (⋃ v ∈ L, U v) := MeasurableSet.biUnion L.countable_toSet
      (fun v hv => ℱ.mono (hu v hv).le _ (hm v (hl v hv)))
    rw [Finset.set_biUnion_insert, ← sdiff_union_self, setIntegral_union disjoint_sdiff_left
      (ℱ.le u _ hB) hi.integrableOn hi.integrableOn]
    exact add_nonpos (he u hut _ sdiff_subset ((hm u hut).diff hB)) (ih hl)

include hi hm he in
private lemma open_entry (ho : ∀ u ∈ Icc s t, IsOpen (U u)) :
    (∫ p in ⋃ u ∈ Icc s t, U u, Z p ∂μ) ≤ 0 := by
  classical
  obtain ⟨J, hJ, hc, heq⟩ := TopologicalSpace.isOpen_biUnion_countable (Icc s t) U ho
  let _ := hc.to_subtype
  let V := fun l : Finset J => ⋃ u ∈ l.image Subtype.val, U u
  have hsub (l : Finset J) (u) (hu : u ∈ l.image Subtype.val) : u ∈ Icc s t := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact hJ v.property
  have hmono : Monotone V := by
    intro a b hab p hp
    obtain ⟨u, hu, hv⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨u, Finset.image_mono _ hab hu, hv⟩
  have hall : (⋃ l, V l) = ⋃ u ∈ J, U u := by
    ext p
    simp only [V, mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨l, u, ⟨v, _, rfl⟩, hp⟩
      exact ⟨_, v.property, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact ⟨{⟨u, hu⟩}, u, ⟨⟨u, hu⟩, by simp, rfl⟩, hp⟩
  have hv (l) : MeasurableSet (V l) :=
    (isOpen_biUnion fun u hu => ho u (hsub l u hu)).measurableSet
  rw [← heq, ← hall]
  exact le_of_tendsto (tendsto_setIntegral_of_monotone hv hmono hi.integrableOn)
    (Eventually.of_forall fun l => finite_entry hi hm he _ (hsub l))

/-- Suppose a continuous state test `F` is observed on `[s,t]` with an adapted coordinate
process. For `r > 0`, let an integrable `Z` be nonpositive when the absolute displacement
at `t` from its value at `s` is at most `2r`. If `Z` has nonpositive integral on every event
at `u ∈ [s,t]` where that displacement at `u` lies in `(r,2r)`, its integral is nonpositive. -/
public theorem integral_le_of_band (ha : StronglyAdapted ℱ (fun u (p : CPath) => p u))
    {F : State → ℝ} (hf : Continuous F) (hst : s ≤ t) {r : ℝ} (hr : 0 < r)
    (hint : Integrable Z μ) (hsmall : ∀ p : CPath, |F (p t) - F (p s)| ≤ 2 * r → Z p ≤ 0)
    (hcross : ∀ u ∈ Icc s t, ∀ A : Set CPath, MeasurableSet[ℱ u] A →
      (∀ p ∈ A, |F (p u) - F (p s)| ∈ Ioo r (2 * r)) → (∫ p in A, Z p ∂μ) ≤ 0) :
    (∫ p, Z p ∂μ) ≤ 0 := by
  let V := fun u : ℝ≥0 => {p : CPath | |F (p u) - F (p s)| ∈ Ioo r (2 * r)}
  have hV (u) (_ : u ∈ Icc s t) : IsOpen (V u) :=
    isOpen_Ioo.preimage (show Continuous (fun p : CPath => |F (p u) - F (p s)|) by fun_prop)
  have hM (u) (hu : u ∈ Icc s t) : MeasurableSet[ℱ u] (V u) := by
    have h₁ := hf.comp_stronglyMeasurable (ha u)
    have h₂ := hf.comp_stronglyMeasurable (ha.stronglyMeasurable_le hu.1)
    exact (continuous_abs.comp_stronglyMeasurable (h₁.sub h₂)).measurable measurableSet_Ioo
  have hhit := open_entry hint hM (fun u hu A hA h => hcross u hu A h fun _ hω => hA hω) hV
  have hmeas := (isOpen_biUnion hV).measurableSet
  have hrest : (∫ p in (⋃ u ∈ Icc s t, V u)ᶜ, Z p ∂μ) ≤ 0 := by
    refine integral_nonpos_of_ae (Eventually.mono (ae_restrict_mem hmeas.compl) ?_)
    intro p hp
    refine hsmall p (le_of_not_gt fun hgt => ?_)
    obtain ⟨d, hd, hd'⟩ := exists_between (show r < 2 * r by linarith)
    have hc : Continuous (fun u => |F (p u) - F (p s)|) := by fun_prop
    obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hst hc.continuousOn
      (show d ∈ Icc |F (p s) - F (p s)| |F (p t) - F (p s)| from
        ⟨by simpa using (hr.trans hd).le, (hd'.trans hgt).le⟩)
    exact hp (mem_iUnion₂.mpr ⟨u, hu, hd.trans_eq heq.symm, heq.trans_lt hd'⟩)
  rw [setIntegral_compl hmeas hint] at hrest
  exact (sub_nonpos.mp hrest).trans hhit

end Domains.Biology.PopulationGenetics.TwoScaleSelection
