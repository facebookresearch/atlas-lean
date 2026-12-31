/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.InstrumentValidity

/-!
# The testable implication of instrument validity

For each treatment status the difference of two observable subdistributions isolates
the joint probability of compliance and a potential outcome event. The order of the
instrument arms reverses when passing from treatment to control.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open WantedExt.Economics.InstrumentValidityWanted

namespace MathlibExt.Probability.Causality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : PotentialOutcomes Ω} {B : Set ℝ}

/-- On one instrument arm, exclusion and random assignment identify an observable
cell probability with the unconditional mass of a potential outcome and treatment event. -/
private theorem observed_cell_eq (hB : MeasurableSet B)
    (hexcl : ∀ d, ∀ᵐ ω ∂μ, M.outcome true d ω = M.outcome false d ω)
    (hind : M.Independence μ) {z : Bool} (hz : μ (M.instrument ⁻¹' {z}) ≠ 0) (d : Bool) :
    (μ[|M.instrument ⁻¹' {z}]).real {ω | M.observedOutcome ω ∈ B ∧ M.observedTreatment ω = d} =
      μ.real {ω | M.outcome false d ω ∈ B ∧ M.treatment z ω = d} := by
  let V (ω : Ω) := (fun i => M.treatment i ω, fun i j => M.outcome i j ω)
  let W : Set ((Bool → Bool) × (Bool → Bool → ℝ)) := {v | v.2 false d ∈ B ∧ v.1 z = d}
  have hY : Measurable (fun v : (Bool → Bool) × (Bool → Bool → ℝ) => v.2 false d) :=
    (measurable_pi_apply d).comp ((measurable_pi_apply false).comp measurable_snd)
  have hD : Measurable (fun v : (Bool → Bool) × (Bool → Bool → ℝ) => v.1 z) :=
    (measurable_pi_apply z).comp measurable_fst
  have hW : MeasurableSet W := (hY hB).inter (hD (measurableSet_singleton d))
  have hi : IndepFun M.instrument V μ := hind
  have hevent : (M.instrument ⁻¹' {z} ∩
      {ω | M.observedOutcome ω ∈ B ∧ M.observedTreatment ω = d}) =ᵐ[μ]
      M.instrument ⁻¹' {z} ∩ V ⁻¹' W := by
    filter_upwards [hexcl d] with ω hω
    change (M.instrument ω = z ∧ M.observedOutcome ω ∈ B ∧ M.observedTreatment ω = d) ↔
      (M.instrument ω = z ∧ M.outcome false d ω ∈ B ∧ M.treatment z ω = d)
    by_cases hw : M.instrument ω = z
    · have he : M.outcome z d ω = M.outcome false d ω := by
        cases z
        · rfl
        · exact hω
      simp only [PotentialOutcomes.observedOutcome, PotentialOutcomes.observedTreatment, hw]
      by_cases ht : M.treatment z ω = d
      · simp [ht, he]
      · simp [ht]
    · simp [hw]
  change _ = μ.real (V ⁻¹' W)
  rw [measureReal_def, measureReal_def,
    cond_apply (M.measurable_instrument (measurableSet_singleton z)),
    measure_congr hevent, hi.measure_inter_preimage_eq_mul {z} W (measurableSet_singleton z) hW,
    ← mul_assoc, ENNReal.inv_mul_cancel hz (measure_ne_top μ _), one_mul]

/-- For status d, the event under assignment d contains the event under the opposite
assignment almost surely. Their difference selects precisely the compliers. -/
private theorem potential_cell_sub (hB : MeasurableSet B)
    (hmono : ∀ᵐ ω ∂μ, M.treatment false ω ≤ M.treatment true ω) (d : Bool) :
    μ.real {ω | M.outcome false d ω ∈ B ∧ M.treatment d ω = d} -
      μ.real {ω | M.outcome false d ω ∈ B ∧ M.treatment (!d) ω = d} =
      μ.real {ω | M.outcome false d ω ∈ B ∧ M.treatment false ω < M.treatment true ω} := by
  let s := {ω | M.outcome false d ω ∈ B ∧ M.treatment d ω = d}
  let t := {ω | M.outcome false d ω ∈ B ∧ M.treatment (!d) ω = d}
  have ht : MeasurableSet t := (M.measurable_outcome false d hB).inter
    (M.measurable_treatment (!d) (measurableSet_singleton d))
  have hinter : s ∩ t =ᵐ[μ] t := by
    filter_upwards [hmono] with ω hm
    change (ω ∈ s ∧ ω ∈ t) ↔ ω ∈ t
    refine ⟨And.right, fun h => ⟨⟨h.1, ?_⟩, h⟩⟩
    have h' : M.treatment (!d) ω = d := h.2
    change M.treatment d ω = d
    cases d
    · exact le_antisymm (hm.trans (le_of_eq h')) (Bool.false_le _)
    · exact Bool.le_iff_imp.mp hm h'
  have hdiff : s \ t = {ω | M.outcome false d ω ∈ B ∧ M.treatment false ω <
      M.treatment true ω} := by
    ext ω
    simp only [s, t, Set.mem_sdiff, Set.mem_ofPred_eq, Bool.lt_iff]
    cases h₀ : M.treatment false ω <;> cases h₁ : M.treatment true ω <;>
      cases d <;> simp [h₀, h₁]
  change μ.real s - μ.real t = _
  rw [← measureReal_sdiff_add_inter (μ := μ) (s := s) ht, measureReal_congr hinter,
    add_sub_cancel_right, hdiff]

/-- **The testable implication of instrument validity.** Let the binary instrument $Z$
have two positive-probability arms. Observe binary treatment $D=D(Z)$ and real outcome
$Y=Y(Z,D)$. Assume almost-sure exclusion $Y(1,d)=Y(0,d)$ for each treatment, joint
independence of the instrument from all potential treatments and outcomes, and
almost-sure treatment monotonicity $D(0)\le D(1)$.

For any Borel set $B$ of real numbers, let $P(B,d)$ and $Q(B,d)$ be the joint
probabilities of $Y \in B$ and observed treatment $D=d$ conditional on $Z=1$ and $Z=0$,
respectively. With $Y_d=Y(0,d)$ and $C=\{D(1)>D(0)\}$, we have

$$
P(B,1)-Q(B,1)=\Pr(Y_1\in B,C)\ge 0,\qquad
Q(B,0)-P(B,0)=\Pr(Y_0\in B,C)\ge 0.
$$

These are joint probabilities even when complier mass is zero. The argument requires
neither treatment relevance nor outcome moments. Kitagawa attributes the identities to
Imbens and Rubin (1997).

Source: [T. Kitagawa, *A Test for Instrument Validity* (June 2015 author version, §1,
p. 2 and footnote 1, p. 3, identities preceding (1.1) and (1.1))][kitagawa2015testauthor]. -/
public theorem testable_implication_of_instrument_validity
    {𝒴 : Set ℝ} {h𝒴 : MeasurableSet 𝒴}
    {hY : ∀ z d ω, M.outcome z d ω ∈ 𝒴}
    {h0 : 0 < μ (M.instrument ⁻¹' {true})} {h1 : μ (M.instrument ⁻¹' {true}) < 1}
    (hvalid : (iv_validity Ω μ M 𝒴 h𝒴 hY h0 h1).1) (hB : MeasurableSet B) :
    let p (z d : Bool) := (μ[|M.instrument ⁻¹' {z}]).real
      {ω | M.observedOutcome ω ∈ B ∧ M.observedTreatment ω = d}
    let c (d : Bool) := μ.real
      {ω | M.outcome false d ω ∈ B ∧ M.treatment false ω < M.treatment true ω}
    p true true - p false true = c true ∧ p false false - p true false = c false ∧
      0 ≤ p true true - p false true ∧ 0 ≤ p false false - p true false := by
  obtain ⟨hexcl, hind, hmono⟩ := (iv_validity Ω μ M 𝒴 h𝒴 hY h0 h1).2.mp hvalid
  have hz (z : Bool) : μ (M.instrument ⁻¹' {z}) ≠ 0 := by
    cases z
    · have hc : M.instrument ⁻¹' {false} = (M.instrument ⁻¹' {true})ᶜ := by
        ext ω
        simp
      rw [hc, ne_eq, prob_compl_eq_zero_iff (M.measurable_instrument
        (measurableSet_singleton true))]
      exact h1.ne
    · exact h0.ne'
  intro p c
  have diff (d : Bool) : p d d - p (!d) d = c d := by
    dsimp only [p, c]
    rw [observed_cell_eq hB hexcl hind (hz d) d, observed_cell_eq hB hexcl hind (hz (!d)) d]
    exact potential_cell_sub hB hmono d
  have nonneg (d : Bool) : 0 ≤ p d d - p (!d) d := by
    rw [diff]
    exact measureReal_nonneg
  exact ⟨diff true, diff false, nonneg true, nonneg false⟩

end MathlibExt.Probability.Causality
