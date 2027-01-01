/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.AnomalyPValue

/-!
# An anomaly model with ties of full nominal mass

Set the nominal density to zero on a countable dense set including both endpoints and to one
elsewhere. Set the mixing density to one except at zero. The two endpoints test the distinct
zero-denominator cases. On the positive-density set every ratio is one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open MathlibExt.Probability.Statistics.ExactTests

namespace MathlibExtTest.Probability.Statistics.ExactTests.AnomalyPValue

noncomputable section

private abbrev X := Fin 1 → ℝ
private abbrev box := Icc (0 : X) 1

private instance boxNonempty : Nonempty box := ⟨⟨0, le_rfl, zero_le_one⟩⟩

private def zeros : Set X :=
  insert 0 (insert 1 (range fun i => (denseSeq box i).val))

private theorem countable_zeros : zeros.Countable :=
  ((countable_range _).insert _).insert _

private def density (s : Set X) : X → ℝ := sᶜ.indicator fun _ => 1

private theorem mass {s : Set X} (hs : s.Countable) :
    ∫⁻ x in box, ENNReal.ofReal (density s x) = 1 := by
  have h : (fun x => ENNReal.ofReal (density s x)) =ᵐ[volume.restrict box] fun _ => 1 := by
    filter_upwards [hs.ae_notMem (volume.restrict box)] with x hx
    simp [density, indicator_of_mem (mem_compl hx)]
  rw [lintegral_congr_ae h, setLIntegral_const]
  simp [box, Real.volume_Icc_pi]

private def model : AnomalyModel 1 where
  f₀ := density zeros
  f₁ := density {0}
  nonneg _ _ := ⟨indicator_nonneg (fun _ _ => zero_le_one) _,
    indicator_nonneg (fun _ _ => zero_le_one) _⟩
  nominalMeas := (measurable_const.indicator countable_zeros.measurableSet.compl).aemeasurable
  mixingMeas := (measurable_const.indicator (measurableSet_singleton _).compl).aemeasurable
  nominalMass := mass countable_zeros
  mixingMass := mass (countable_singleton _)
  known := (measurable_const.indicator (measurableSet_singleton _).compl).aemeasurable
  noFlat x hx ε hε _ _ h := by
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq box) ⟨x, hx⟩ ε hε
    have hmem : (denseSeq box i).val ∈ zeros := by
      exact Or.inr (Or.inr ⟨i, rfl⟩)
    have hpos := (h _ ⟨Metric.mem_ball'.mpr hi, (denseSeq box i).property⟩).1
    simp [density, hmem] at hpos

example : model.pValue ⟨0, le_rfl, zero_le_one⟩ = none := by
  rw [model.pValue_eq_none_iff]
  simp [model, density, zeros]

example : model.pValue ⟨1, zero_le_one, le_rfl⟩ = some 0 := by
  apply model.pValue_of_singular <;> simp [model, density, zeros]

private theorem ratio_one (x : X) (hx : 0 < model.f₀ x) :
    model.f₁ x / model.f₀ x = 1 := by
  have hn : x ∉ zeros := by
    intro h
    simp [model, density, h] at hx
  have hx₀ : x ≠ 0 := fun h => hn (Or.inl h)
  simp [model, density, hn, hx₀]

example : ∃ η : box, model.pValue η = some 1 := by
  have h : ∀ᵐ x ∂model.nominal, x ∈ box ∧ 0 < model.f₀ x := by
    apply (ae_withDensity_iff' model.nominalMeas.ennreal_ofReal).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx hpos
    exact ⟨hx, ENNReal.ofReal_pos.mp (pos_of_ne_zero hpos)⟩
  obtain ⟨x, hx, hp⟩ := h.exists
  have hN : HasLaw (fun _ : X => (1 : ℕ)) (Measure.dirac 1) model.nominal :=
    hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [model.pValue_eq_upperTailPValue _ hp hN]
  · simp [upperTailPValue, upperTail, measureReal_def]
  · intro y _ hy
    simp [ratio_one x hp, ratio_one y hy]

end
end MathlibExtTest.Probability.Statistics.ExactTests.AnomalyPValue
