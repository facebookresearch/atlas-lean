/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.CausalIdentification
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.Causality.AugmentedIPW.MissingOutcomes
import Mathlib.Tactic

/-!
# Bounds on one intervention risk without overlap

Let `S` be a finite set of strata and `p` a probability table on `(S × Bool) × Bool`: its entry
`p ((x, t), y)` is the probability of stratum `x`, assignment `t` and observed outcome `y`, with
`true` standing for `1`. Write `a_{xt} = p_{xt0} + p_{xt1}` for the mass of the cell of stratum `x`
and arm `t` (`armMass`), `w_x = a_{x0} + a_{x1}` for the mass of stratum `x` (`stratumMass`), and,
for each arm `t`,

  `K_t = ∑_{x : a_{xt} > 0} w_x p_{xt1} / a_{xt}`,   `M_t = ∑_{x : a_{xt} = 0} w_x`,

the supported risk sum (`supportedRiskSum`) and the missing arm mass (`missingArmMass`).

On a probability space, let `X` be a measurable stratum, `A` a measurable assignment with values
in `Bool`, and `Y false`, `Y true` real-valued potential outcomes `Y(0)`, `Y(1)`. Suppose that the
stratum, the assignment and the indicator that the observed outcome
`observed {ω | A ω = true} (Y false) (Y true)` (consistency: `Y(1)` where `A = true`, `Y(0)`
where `A = false`) equals `1` have law `p`. Fix an arm `t`, and suppose that `Y t` is measurable
and conditionally independent of the event `A = true` given `X` (`CondIndepDiscrete`). No overlap
is assumed: some strata may never receive arm `t`. These hypotheses are sufficient for the
following.

## Main results

* `one_arm_risk_bounds`: the strata where arm `t` occurs contribute exactly `K_t` to the risk
  `P(Y t = 1)`, the other strata contribute between `0` and `M_t`, and so
  `K_t ≤ P(Y t = 1) ≤ K_t + M_t`.

## Implementation notes

The quantities `a_{xt}`, `w_x`, `K_t` and `M_t` are those of the placeholder
`WantedExt.Probability.SupportedRiskSum.supportedRiskSumAndMissingArmMass`, which this library
cannot import; the helpers `armMass`, `stratumMass`, `supportedRiskSum` and `missingArmMass`
compute them with the same formulas. On a stratum where arm `t` occurs, conditional
exchangeability and consistency give `P(Y t = 1, X = x) = w_x p_{xt1} / a_{xt}`, through the
complementary-event form `condIndepDiscrete_compl` when `t` is assignment `0`; elsewhere
`0 ≤ P(Y t = 1, X = x) ≤ w_x`. The potential outcomes need not be binary: only the event
`Y t = 1` enters.

## References

* S. Khan, M. Saveski and J. Ugander, *Off-policy evaluation beyond overlap: sharp partial
  identification under smoothness*, Proceedings of the 41st International Conference on Machine
  Learning, PMLR 235 (2024), 23734–23757, Section 4, equations (1) and (2).
* P. Ding, *A First Course in Causal Inference*, CRC Press (2024), numbering of
  arXiv:2305.18793v1: Section 10.3.1, Theorem 10.1 and formula (10.7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.Causality.OneArmRiskBounds

open MathlibExt.Probability.Causality

variable {S : Type*} [Fintype S]

-- The mass `a_{xt} = p_{xt0} + p_{xt1}` of the cell of stratum `x` and arm `t` of the table `p`.
noncomputable def armMass (p : PMF ((S × Bool) × Bool)) (x : S) (t : Bool) : ℝ :=
  ((p.map Prod.fst) (x, t)).toReal

-- The mass `w_x = a_{x0} + a_{x1}` of stratum `x`.
noncomputable def stratumMass (p : PMF ((S × Bool) × Bool)) (x : S) : ℝ :=
  armMass p x false + armMass p x true

-- The supported risk sum `K_t = ∑_{x : a_{xt} > 0} w_x p_{xt1} / a_{xt}`.
noncomputable def supportedRiskSum (p : PMF ((S × Bool) × Bool)) (t : Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x => 0 < armMass p x t),
    stratumMass p x * ((p ((x, t), true)).toReal / armMass p x t)

-- The missing arm mass `M_t = ∑_{x : a_{xt} = 0} w_x`.
noncomputable def missingArmMass (p : PMF ((S × Bool) × Bool)) (t : Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x => armMass p x t = 0), stratumMass p x

-- Cell masses are nonnegative.
omit [Fintype S] in
theorem armMass_nonneg (p : PMF ((S × Bool) × Bool)) (x : S) (t : Bool) :
    0 ≤ armMass p x t :=
  ENNReal.toReal_nonneg

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [MeasurableSpace S]
  [MeasurableSingletonClass S] {p : PMF ((S × Bool) × Bool)} {X : Ω → S} {A : Ω → Bool}
  {Y : Bool → Ω → ℝ}

-- The entries of `p` are the probabilities of the cells of the observed triple.
omit [Fintype S] in
private theorem measureReal_cell
    (hlaw : HasLaw (fun ω => ((X ω, A ω),
      decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))) p.toMeasure Q)
    (x : S) (t y : Bool) :
    Q.real {ω | X ω = x ∧ A ω = t ∧
        decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1) = y} =
      (p ((x, t), y)).toReal := by
  have h := hlaw.measureReal_eq (p := fun z => z = ((x, t), y)) (measurableSet_singleton _)
  have e : {ω | X ω = x ∧ A ω = t ∧
        decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1) = y} =
      {ω | ((X ω, A ω), decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1)) =
        ((x, t), y)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_assoc]
  rw [e, h, measureReal_def, Set.ofPred_eq_eq_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

-- The cell masses `a_{xt}` are the probabilities of the cells of stratum and assignment.
omit [Fintype S] in
private theorem measureReal_arm
    (hlaw : HasLaw (fun ω => ((X ω, A ω),
      decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))) p.toMeasure Q)
    (x : S) (t : Bool) :
    Q.real {ω | X ω = x ∧ A ω = t} = armMass p x t := by
  have h := hlaw.measureReal_eq (p := fun z => z.1 = (x, t))
    (measurable_fst (measurableSet_singleton (x, t)))
  have e : {ω | X ω = x ∧ A ω = t} =
      {ω | (((X ω, A ω), decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))).1 =
        (x, t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  rw [e, h, armMass, measureReal_def, ← PMF.toMeasure_apply_singleton (p.map Prod.fst) (x, t)
    (measurableSet_singleton _), PMF.toMeasure_map_apply Prod.fst p {(x, t)} measurable_fst
    (measurableSet_singleton _)]
  rfl

-- The stratum masses `w_x` are the probabilities of the strata.
omit [Fintype S] in
private theorem measureReal_stratum
    (hlaw : HasLaw (fun ω => ((X ω, A ω),
      decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))) p.toMeasure Q)
    (hX : Measurable X) (hA : Measurable A) (x : S) :
    Q.real (X ⁻¹' {x}) = stratumMass p x := by
  have := hlaw.isProbabilityMeasure
  have e : X ⁻¹' {x} = {ω | X ω = x ∧ A ω = false} ∪ {ω | X ω = x ∧ A ω = true} := by
    ext ω
    cases h : A ω <;> simp [h]
  have hd : Disjoint {ω | X ω = x ∧ A ω = false} {ω | X ω = x ∧ A ω = true} := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hm : MeasurableSet {ω | X ω = x ∧ A ω = true} :=
    (hX (measurableSet_singleton x)).inter (hA (measurableSet_singleton true))
  rw [e, measureReal_union hd hm, measureReal_arm hlaw, measureReal_arm hlaw, stratumMass]

-- Conditional exchangeability for arm `t`, stated for the event of assignment `t`.
omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem condIndep_arm [IsFiniteMeasure Q] (hA : Measurable A) (t : Bool)
    (hCI : CondIndepDiscrete Q {ω | A ω = true} (Y t) X) :
    CondIndepDiscrete Q {ω | A ω = t} (Y t) X := by
  cases t
  · have e : {ω | A ω = false} = {ω | A ω = true}ᶜ := by
      ext ω
      simp
    rw [e]
    exact MissingOutcomes.condIndepDiscrete_compl (hA (measurableSet_singleton true)) hCI
  · exact hCI

-- Consistency: under assignment `t` the observed outcome is `Y t`.
omit [MeasurableSpace Ω] in
private theorem observed_eq_of_arm {ω : Ω} {t : Bool} (h : A ω = t) :
    observed {ω | A ω = true} (Y false) (Y true) ω = Y t ω := by
  subst h
  cases hω : A ω <;> simp [observed, hω]

-- On a stratum where arm `t` occurs, `P(X = x, Y t = 1) = w_x p_{xt1} / a_{xt}`.
omit [Fintype S] in
private theorem measureReal_stratum_supported
    (hlaw : HasLaw (fun ω => ((X ω, A ω),
      decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))) p.toMeasure Q)
    (hX : Measurable X) (hA : Measurable A) {t : Bool}
    (hCI : CondIndepDiscrete Q {ω | A ω = true} (Y t) X) {x : S} (hx : 0 < armMass p x t) :
    Q.real (X ⁻¹' {x} ∩ Y t ⁻¹' {1}) =
      stratumMass p x * ((p ((x, t), true)).toReal / armMass p x t) := by
  have := hlaw.isProbabilityMeasure
  have hci := condIndep_arm hA t hCI {1} (measurableSet_singleton 1) x
  have e1 : {ω | A ω = t} ∩ Y t ⁻¹' {1} ∩ X ⁻¹' {x} =
      {ω | X ω = x ∧ A ω = t ∧
        decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1) = true} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1, by rw [observed_eq_of_arm (Y := Y) h1]; exact h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, by rw [← observed_eq_of_arm (Y := Y) h1]; exact h2⟩, h3⟩
  have e2 : {ω | A ω = t} ∩ X ⁻¹' {x} = {ω | X ω = x ∧ A ω = t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_comm
  rw [e1, e2, measureReal_cell hlaw, measureReal_arm hlaw, measureReal_stratum hlaw hX hA,
    Set.inter_comm (Y t ⁻¹' {1})] at hci
  rw [mul_div_assoc', eq_div_iff hx.ne']
  linear_combination -hci

-- A finite union of strata, intersected with `Y t = 1`, splits over its strata.
omit [Fintype S] in
private theorem measureReal_mem_eq_sum [IsFiniteMeasure Q] (hX : Measurable X) (t : Bool)
    (s : Finset S) :
    Q.real {ω | X ω ∈ s ∧ Y t ω = 1} = ∑ x ∈ s, Q.real (X ⁻¹' {x} ∩ Y t ⁻¹' {1}) := by
  have h := sum_measureReal_preimage_singleton (μ := Q.restrict (Y t ⁻¹' {1})) s (f := X)
    (fun y _ => hX (measurableSet_singleton y))
  rw [measureReal_restrict_apply (hX s.measurableSet)] at h
  have e : {ω | X ω ∈ s ∧ Y t ω = 1} = X ⁻¹' ↑s ∩ Y t ⁻¹' {1} := by
    ext ω
    simp
  rw [e, ← h]
  exact Finset.sum_congr rfl fun x _ => measureReal_restrict_apply (hX (measurableSet_singleton x))

/-- **Bounds on one intervention risk without overlap.** Let $S$ be a finite set of strata and $p$
a probability table on $S \times \{0,1\} \times \{0,1\}$, with entry $p_{xty}$ the probability of
stratum $x$, assignment $t$ and observed outcome $y$. Put $a_{xt} = p_{xt0} + p_{xt1}$,
$w_x = a_{x0} + a_{x1}$,
$K_t = \sum_{x : a_{xt} > 0} w_x \, p_{xt1} / a_{xt}$ and $M_t = \sum_{x : a_{xt} = 0} w_x$.
On a probability space with measure $Q$, let $X$ be a measurable stratum, $T$ a measurable
assignment with values in $\{0,1\}$ and $Y(0)$, $Y(1)$ real-valued potential outcomes, with
observed outcome $Y(T)$, equal to $Y(1)$ where $T = 1$ and to $Y(0)$ where $T = 0$. Suppose that
$X$, $T$ and the indicator of $Y(T) = 1$ have law $p$. Fix $t \in \{0,1\}$ and suppose that $Y(t)$
is measurable and conditionally independent of $T$ given $X$. Then, without any overlap
assumption, the strata with $a_{xt} > 0$ contribute exactly $K_t$ to the risk $Q(Y(t) = 1)$,
that is $Q(a_{Xt} > 0, Y(t) = 1) = K_t$; the remaining strata contribute at least $0$ and at most
their mass $M_t$, that is $0 \le Q(a_{Xt} = 0, Y(t) = 1) \le M_t$; and
$K_t \le Q(Y(t) = 1) \le K_t + M_t$.

Source: S. Khan, M. Saveski and J. Ugander, *Off-policy evaluation beyond overlap: sharp partial
identification under smoothness*, Proceedings of the 41st International Conference on Machine
Learning, PMLR 235 (2024), 23734–23757, read in the published version: Section 4, the split (1)
of a policy value into its overlap and no-overlap contributions, and the bounds for responses in
$[\ell, u]$ in the paragraph of equation (2). Derived here: the specialization to the policy that
assigns arm $t$ to every unit, with finitely many strata, the event $Y(t) = 1$ as the response,
and conditional exchangeability for $Y(t)$ alone; the value $K_t$ of the overlap contribution.

Source: derived here, from the standardization formula of P. Ding, *A First Course in Causal
Inference*, CRC Press (2024), numbering of arXiv:2305.18793v1 (the version read), Section 10.3.1,
Theorem 10.1 (p. 131) and formula (10.7) (p. 132), which identify the average causal effect with a
discrete covariate, as a difference of two standardized sums, under the conditional mean
conditions (10.2) and (10.3); here a standardized sum is taken over the strata where arm $t$
occurs. -/
theorem one_arm_risk_bounds (hX : Measurable X) (hA : Measurable A) (t : Bool)
    (hY : Measurable (Y t))
    (hlaw : HasLaw (fun ω => ((X ω, A ω),
      decide (observed {ω | A ω = true} (Y false) (Y true) ω = 1))) p.toMeasure Q)
    (hCI : CondIndepDiscrete Q {ω | A ω = true} (Y t) X) :
    Q.real {ω | 0 < armMass p (X ω) t ∧ Y t ω = 1} = supportedRiskSum p t ∧
      0 ≤ Q.real {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} ∧
      Q.real {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} ≤ missingArmMass p t ∧
      supportedRiskSum p t ≤ Q.real {ω | Y t ω = 1} ∧
      Q.real {ω | Y t ω = 1} ≤ supportedRiskSum p t + missingArmMass p t := by
  have := hlaw.isProbabilityMeasure
  have hsup : Q.real {ω | 0 < armMass p (X ω) t ∧ Y t ω = 1} = supportedRiskSum p t := by
    have e : {ω | 0 < armMass p (X ω) t ∧ Y t ω = 1} =
        {ω | X ω ∈ univ.filter (fun x => 0 < armMass p x t) ∧ Y t ω = 1} := by
      ext ω
      simp
    rw [e, measureReal_mem_eq_sum hX t, supportedRiskSum]
    exact Finset.sum_congr rfl fun x hx =>
      measureReal_stratum_supported hlaw hX hA hCI (Finset.mem_filter.1 hx).2
  have hmis : Q.real {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} ≤ missingArmMass p t := by
    have e : {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} =
        {ω | X ω ∈ univ.filter (fun x => armMass p x t = 0) ∧ Y t ω = 1} := by
      ext ω
      simp
    rw [e, measureReal_mem_eq_sum hX t, missingArmMass]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← measureReal_stratum hlaw hX hA x]
    exact measureReal_mono Set.inter_subset_left
  have htot : Q.real {ω | Y t ω = 1} = Q.real {ω | 0 < armMass p (X ω) t ∧ Y t ω = 1} +
      Q.real {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} := by
    have e : {ω | Y t ω = 1} = {ω | 0 < armMass p (X ω) t ∧ Y t ω = 1} ∪
        {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        rcases (armMass_nonneg p (X ω) t).lt_or_eq with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h'.symm, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hd : Disjoint {ω | 0 < armMass p (X ω) t ∧ Y t ω = 1}
        {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} := by
      rw [Set.disjoint_left]
      rintro ω ⟨h1, _⟩ ⟨h2, _⟩
      rw [h2] at h1
      exact lt_irrefl _ h1
    have hm : MeasurableSet {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1} :=
      (hX (Set.toFinite {x | armMass p x t = 0}).measurableSet).inter
        (hY (measurableSet_singleton 1))
    rw [e, measureReal_union hd hm]
  refine ⟨hsup, measureReal_nonneg, hmis, ?_, ?_⟩
  · rw [htot, hsup]
    linarith [measureReal_nonneg (μ := Q) (s := {ω | armMass p (X ω) t = 0 ∧ Y t ω = 1})]
  · rw [htot, hsup]
    linarith

end Model

end MathlibExt.Probability.Causality.OneArmRiskBounds
