/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.InsertBond

/-! # Absolute continuity under arbitrary changes to finitely many bonds -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProbabilityTheory
open scoped NNReal ENNReal

variable {E : Type*} [DecidableEq E]

/-- **Prescribing a finite pattern.** Replace the values on $F$ by $b$ and keep all coordinates
outside $F$ as in the supplied configuration.

Source: Local definition for the distinction between heavy and light clusters; see [T.
Hutchcroft, *Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive
graphs* (§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def fixPattern (F : Finset E) (b : F → Bool) (ω : E → Bool) (i : E) : Bool :=
  if h : i ∈ F then b ⟨i, h⟩ else ω i

/-- **Finite pattern insertion.** Forcing a fixed pattern $\sigma$ and multiplying the
probability of success by the pattern's original probability gives the probability of
simultaneous success and occurrence of the pattern. The tested event need not be increasing.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem finite_pattern_identity [Countable E] (p : ℝ≥0) (hp : p ≤ 1) (F : Finset E)
    (b : F → Bool) {A : Set (E → Bool)} (hA : MeasurableSet A) :
    let μ := bernoulliProductMeasure (E := E) p hp
    let O := {ω : E → Bool | ∀ i : F, ω i = b i}
    μ O * μ (fixPattern F b ⁻¹' A) = μ (O ∩ A) := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  let U := (F : Set E)ᶜ
  let fill (η : U → Bool) (i : E) := if hi : i ∈ F then b ⟨i, hi⟩ else η ⟨i, hi⟩
  let O := {ω : E → Bool | ∀ i : F, ω i = b i}
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ F
    · simp only [fill, dite_eq_left hi]; exact measurable_const
    · simp only [fill, dite_eq_right hi]; exact measurable_pi_apply _
  have hind : iIndepFun (fun i (ω : E → Bool) => ω i) μ :=
    iIndepFun_infinitePi (𝓧 := fun _ => Bool) (Ω := fun _ => Bool) (X := fun _ b => b)
      (fun _ => measurable_id)
  let B := {η : F → Bool | ∀ i, η i = b i}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have I := (hind.indepFun_set (F : Set E) U disjoint_compl_right (fun i => measurable_pi_apply i))
    |>.measure_inter_preimage_eq_mul B (fill ⁻¹' A) hB (hm hA)
  change μ (O ∩ (fixPattern F b ⁻¹' A)) = μ O * μ (fixPattern F b ⁻¹' A) at I
  have same (ω : E → Bool) (ho : ω ∈ O) : fixPattern F b ω = ω := by
    funext i
    by_cases h : i ∈ F
    · exact (dite_eq_left h).trans (ho ⟨i,h⟩).symm
    · exact dite_eq_right h
  apply I.symm.trans
  congr 1; ext ω
  apply and_congr_right
  intro ho
  change fixPattern F b ω ∈ A ↔ ω ∈ A
  rw [same ω ho]

omit [DecidableEq E] in
/-- **Positive probability of each finite pattern.** With density in $(0,1)$, any assignment of
open and closed values on finitely many bonds has positive mass.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem finite_pattern_pos (p : ℝ≥0) (hp₀ : 0 < p) (hp : p < 1) (F : Finset E) (b : F → Bool) :
    0 < bernoulliProductMeasure p hp.le {ω : E → Bool | ∀ i : F, ω i = b i} := by
  classical
  let c i := if hi : i ∈ F then b ⟨i,hi⟩ else false
  have he : {ω : E → Bool | ∀ i : F, ω i = b i} =
      Set.pi (F : Set E) (fun i => ({c i} : Set Bool)) := by
    ext ω; constructor
    · intro h i hi
      have hF : i ∈ F := hi
      change ω i = c i
      rw [show c i = b ⟨i,hF⟩ from dite_eq_left hF]; exact h ⟨i,hF⟩
    · intro h i; have hz : ω i = c i := h i i.property
      simpa only [c, dite_eq_left i.property] using hz
  rw [he, show bernoulliProductMeasure p hp.le (Set.pi (F : Set E) (fun i => ({c i} : Set Bool))) =
    ∏ i ∈ F, StatMech.bernoulliMeasure p hp.le {c i} from
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases c i with
  | false =>
    rw [bernoulliMeasure_apply_false]; exact ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hp).ne'
  | true => rw [bernoulliMeasure_apply_true]; exact ENNReal.coe_ne_zero.mpr hp₀.ne'

omit [DecidableEq E] in
/-- **Finite modifications avoid null events.** At an interior Bernoulli density, almost surely
every change confined to a fixed finite set $F$ of bonds avoids a given measurable null event,
even when the new values are chosen after inspecting the entire configuration.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem ae_avoid_finite_changes [Countable E] (p : ℝ≥0) (hp₀ : 0 < p) (hp : p < 1)
    (F : Finset E) {A : Set (E → Bool)} (hm : MeasurableSet A)
    (hz : bernoulliProductMeasure p hp.le A = 0) : ∀ᵐ ω ∂bernoulliProductMeasure p hp.le,
      ∀ η : E → Bool, (∀ i ∉ F, η i = ω i) → η ∉ A := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp.le
  have h (b : F → Bool) : ∀ᵐ ω ∂μ, fixPattern F b ω ∉ A := by
    have hi := finite_pattern_identity p hp.le F b hm
    have hz' := hi.trans (measure_mono_null Set.inter_subset_right hz)
    have hb := (mul_eq_zero.mp hz').resolve_left (finite_pattern_pos p hp₀ hp F b).ne'
    apply ae_iff.mpr
    simp only [not_not]
    exact hb
  filter_upwards [ae_all_iff.mpr h] with ω hω η he
  have heq : fixPattern F (fun i => η i) ω = η := by
    funext i; by_cases hi : i ∈ F
    · exact dite_eq_left hi
    · exact (dite_eq_right hi).trans (he i hi).symm
  exact heq ▸ hω (fun i => η i)

end MathlibExt.Probability.PercolationLocality
