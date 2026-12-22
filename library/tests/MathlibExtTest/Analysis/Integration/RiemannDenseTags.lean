/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannDenseTags
import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion

open RiemannDenseTags Set BoxIntegral Metric MeasureTheory

private abbrev Line := Fin 1 → ℝ
private abbrev Plane := Fin 2 → ℝ
private def unitIntervalBox : Box (Fin 1) := ⟨0, 1, fun _ => zero_lt_one⟩
private def unitSquare : Box (Fin 2) := ⟨0, 1, fun _ => zero_lt_one⟩

-- Rational tags can be chosen in each closed cell, with no large cell left in the partition.
example : ∃ π : TaggedPrepartition unitIntervalBox, π.IsPartition ∧ ∀ J ∈ π,
    π.tag J 0 ∈ range ((↑) : ℚ → ℝ) ∧ diam (Box.Icc J) ≤ 1 / 100 := by
  have hits (J : Box (Fin 1)) (_ : J ≤ unitIntervalBox) :
      (Box.Icc J ∩ {p : Line | p 0 ∈ range ((↑) : ℚ → ℝ)}).Nonempty := by
    obtain ⟨r, hlo, hhi⟩ := exists_rat_btwn (J.lower_lt_upper 0)
    refine ⟨fun _ => (r : ℝ), ⟨fun i => ?_, fun i => ?_⟩, r, rfl⟩
    · exact Subsingleton.elim i 0 ▸ hlo.le
    · exact Subsingleton.elim i 0 ▸ hhi.le
  obtain ⟨π, hp, ht⟩ := exists_fine_partition_with_tags hits (by norm_num : 0 < (1 : ℝ) / 100)
  exact ⟨π, hp, fun J hJ => ⟨(ht J hJ).1.2, (ht J hJ).2⟩⟩

-- Two existing values agree when the integrands may disagree at the left endpoint only.
example {f g : Line → ℝ} {a b : ℝ}
    (hf : HasIntegral unitIntervalBox IntegrationParams.Riemann f BoxAdditiveMap.volume a)
    (hg : HasIntegral unitIntervalBox IntegrationParams.Riemann g BoxAdditiveMap.volume b)
    (he : ∀ x ∈ Box.Icc unitIntervalBox, 0 < x 0 → f x = g x) : a = b := by
  apply integral_values_eq_of_subbox_agreement hf hg
  intro J hJ
  refine ⟨J.upper, J.upper_mem_Icc, he _ (Box.le_iff_Icc.mp hJ J.upper_mem_Icc) ?_⟩
  exact lt_of_le_of_lt ((Box.le_iff_bounds.mp hJ).1 0) (J.lower_lt_upper 0)

private noncomputable def spike (p : Plane) : ℝ := if p = 0 then 1 else 0

-- This integrand is genuinely nonzero at the origin, including as an allowed corner tag.
-- Lebesgue's criterion proves that its Riemann integral exists; the section theorem computes it.
example : spike 0 = 1 ∧
    integral unitSquare IntegrationParams.Riemann spike BoxAdditiveMap.volume = 0 := by
  have hs (y : ℝ) (_ : y ∈ Icc (0 : ℝ) 1) :
      {x ∈ Icc (0 : ℝ) 1 | spike ![x, y] ≠ 0}.Countable := by
    apply (countable_singleton (0 : ℝ)).mono
    intro x hx; by_contra h
    have he : (![x, y] : Plane) ≠ 0 := fun hz => h (congrFun hz 0)
    exact hx.2 (by simp [spike, he])
  have hf : BoxIntegral.Integrable unitSquare IntegrationParams.Riemann spike
      BoxAdditiveMap.volume := by
    apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
      (f := spike) ⟨1, fun x _ => by by_cases hx : x = 0 <;> simp [spike, hx]⟩).mpr
    apply measure_mono_null (t := ({0} : Set Plane)) _ (measure_singleton _)
    intro x hx; by_contra h
    have he : spike =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h] with z hz
      simp [spike, show z ≠ 0 from hz]
    exact hx.2 ((continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt)
  refine ⟨by simp [spike], ?_⟩
  simpa [unitSquare] using integral_zero_of_countable_sections (0 : Plane) 1 spike hs (fun _ => hf)

-- No integrability proof is needed for an arbitrary function on a rectangle of zero width.
example (f : Plane → ℝ) :
    (if h : ∀ i : Fin 2, (0 : Plane) i < (![0, 1] : Plane) i then
      integral (Box.mk 0 ![0, 1] h) IntegrationParams.Riemann f BoxAdditiveMap.volume
    else 0) = 0 := by
  apply integral_zero_of_countable_sections (0 : Plane) ![0, 1] f
  · intro y _; apply (countable_singleton (0 : ℝ)).mono
    intro x hx; exact le_antisymm hx.1.2 hx.1.1
  · intro h; exact (lt_irrefl 0 (h 0)).elim
