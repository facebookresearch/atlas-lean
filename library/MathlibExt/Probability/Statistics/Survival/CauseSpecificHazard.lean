/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.FineGray
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cause-specific and subdistribution hazards

A subject has a failure time `T` and a failure cause `J` taking finitely many values. The
**cause-specific hazard** of cause `c` is the rate of cause-`c` failure among the subjects still
event-free,

  `λ_c(t) = lim_{h → 0+} P(t < T ≤ t + h, J = c | T > t) / h`,

while Fine and Gray's subdistribution hazard `λ*_c` (`FineGray.subdistHazard`) keeps the subjects
that failed from a competing cause in the risk set. With the survival function `S(t) = P(T > t)`
and the cumulative incidence functions `F_j(t) = P(T ≤ t, J = j)` (`FineGray.cif`), so that
`S(t) + ∑_j F_j(t) = 1`, the two hazards are related by

  `λ*_c(t) = S(t) / (1 - F_c(t)) · λ_c(t) = S(t) / (S(t) + ∑_{j ≠ c} F_j(t)) · λ_c(t)`

at every time `t` with `S(t) > 0` where `F_c` is differentiable. Hence `0 ≤ λ*_c(t) ≤ λ_c(t)`, and
where `λ_c(t) > 0` the two hazards are equal exactly when no competing failure has occurred by
time `t`, that is, when `∑_{j ≠ c} F_j(t) = 0`.

## Main definitions

* `survival P T t`: the survival function `S(t) = P(T > t)`.
* `causeSpecificHazardQuotient`, `HasCauseSpecificHazardAt`, `causeSpecificHazard`: the
  conditional difference quotient `P(t < T ≤ t + h, J = c | T > t) / h`, the statement that it
  converges as `h → 0+`, and its limit.

## Main results

* `survival_add_sum_cif`: `S(t) + ∑_j F_j(t) = 1`; `one_sub_cif_eq_survival_add_sum`:
  `1 - F_c(t) = S(t) + ∑_{j ≠ c} F_j(t)`.
* `hasCauseSpecificHazardAt_of_hasDerivWithinAt`: `λ_c(t) = f / S(t)` when `F_c` has right
  derivative `f` at `t`.
* `hasDerivWithinAt_neg_log_one_sub_cif`: the chain rule for $-\log(1-F_c)$, including its
  right derivative. The separate subdistribution-hazard formula requires its own hypotheses.
* `subdistHazard_eq_div_one_sub_cif_mul`, `subdistHazard_eq_div_survival_add_sum_mul`: **the
  identity** in its two forms.
* `subdistHazard_nonneg`, `subdistHazard_le_causeSpecificHazard`,
  `subdistHazard_eq_causeSpecificHazard_iff`: **the dominance inequality** and its equality case.
* `subdistHazard_eq_and_le_causeSpecificHazard`: both statements at every time `t ≥ 0` with
  `S(t) > 0`, for a failure time `T > 0` with `F_c` differentiable on `[0, ∞)`.

## Implementation notes

The cause-specific hazard is defined, like `FineGray.subdistHazard`, as a right limit of
conditional probabilities rather than as `F_c'(t) / S(t)`; the derivative form is
`hasCauseSpecificHazardAt_of_hasDerivWithinAt`. The conditional probability given `T > t` is
Mathlib's conditional measure `P[|{T > t}]`, which is `0` when `P(T > t) = 0`. The results at a
time `t` assume only that `F_c` is continuous from both sides at every point of $[t,t+\varepsilon)$
for some $\varepsilon>0$ and has a right derivative at `t`, not that every `F_j` is differentiable;
the last theorem derives these from `T > 0` and the differentiability of `F_c` on `[0, ∞)`, with a
one-sided derivative at `0`. The first form of the identity and the bounds hold for any type of
causes; the competing-incidence form and the equality case sum over the other causes, so they assume
finitely many. With a single cause the two hazards are equal.

## References

* H. Putter, M. Schumacher and H. C. van Houwelingen, *On the relation between the cause-specific
  hazard and the subdistribution rate for competing risks data: The Fine–Gray model revisited*,
  Biom. J. 62(3) (2020), 790–807, Sections 2.1–2.2.
* J. P. Fine and R. J. Gray, *A proportional hazards model for the subdistribution of a competing
  risk*, J. Amer. Statist. Assoc. 94 (1999), 496–509, as cited by Putter, Schumacher and van
  Houwelingen (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.FineGray

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- `t ↦ t + h` maps right neighbourhoods of `0` to right neighbourhoods of `t`. -/
private lemma tendsto_add_nhdsGT' (t : ℝ) :
    Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[>] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h hh => ?_⟩
  · have : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · simpa using hh

section CauseSpecific

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Survival function of a failure time.** For a failure time `T : Ω → ℝ` under a measure `P`,
$S(t)$ is the real mass of $\{T>t\}$ (zero for infinite mass). For a probability law,
it is the probability of being event-free at time $t$.

Source: introduced here, for the probability `S(t) = P(Z(t) = 0)` of being event-free at time `t` of
H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the cause-specific
hazard and the subdistribution rate for competing risks data: The Fine–Gray model revisited", Biom.
J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, which is stated there for
the multistate process `Z` of two competing risks. -/
noncomputable def survival (P : Measure Ω) (T : Ω → ℝ) (t : ℝ) : ℝ :=
  P.real {ω | t < T ω}

/-- **Cause-specific hazard quotient.** For a failure time `T`, a failure cause `J`, a cause `c`, a
time `t` and `h`, the conditional probability of `t < T ≤ t + h` and `J = c` given `T > t`, divided
by `h`: `P(t < T ≤ t + h, J = c | T > t) / h`, where the conditional probability is read as `0` when
`P(T > t) = 0`.

Source: introduced here, for the quotient whose limit as `Δt ↓ 0` defines the cause-specific hazard
`α_k(t)` of H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, which is
stated there for the multistate process of two competing risks. -/
noncomputable def causeSpecificHazardQuotient (P : Measure Ω) (T : Ω → ℝ) (J : Ω → ι) (c : ι)
    (t h : ℝ) : ℝ :=
  (P[|{ω | t < T ω}]).real {ω | t < T ω ∧ T ω ≤ t + h ∧ J ω = c} / h

/-- **Existence of the cause-specific hazard.** `HasCauseSpecificHazardAt P T J c t l`: the
cause-specific hazard of cause `c` at time `t` exists and equals `l`,
`λ_c(t) = lim_{h → 0+} P(t < T ≤ t + h, J = c | T > t) / h = l`.

Source: introduced here, for the cause-specific hazard
`α_k(t) = lim_{Δt ↓ 0} P(Z(t + Δt) = k | Z(t) = 0) / Δt` of H. Putter, M. Schumacher and H. C. van
Houwelingen, "On the relation between the cause-specific hazard and the subdistribution rate for
competing risks data: The Fine–Gray model revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed
Central, PMC7216972), Sect. 2.1, which is stated there for the multistate process `Z` of two
competing risks. -/
def HasCauseSpecificHazardAt (P : Measure Ω) (T : Ω → ℝ) (J : Ω → ι) (c : ι) (t l : ℝ) : Prop :=
  Tendsto (causeSpecificHazardQuotient P T J c t) (𝓝[>] 0) (𝓝 l)

/-- **Cause-specific hazard of a failure time.** For a failure time `T`, a failure cause `J` and a
cause `c`, the cause-specific hazard at time `t`,
`λ_c(t) = lim_{h → 0+} P(t < T ≤ t + h, J = c | T > t) / h`; when the limit does not exist, the
value is an unspecified real number.

Source: introduced here, for the cause-specific hazard
`α_k(t) = lim_{Δt ↓ 0} P(Z(t + Δt) = k | Z(t) = 0) / Δt` of H. Putter, M. Schumacher and H. C. van
Houwelingen, "On the relation between the cause-specific hazard and the subdistribution rate for
competing risks data: The Fine–Gray model revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed
Central, PMC7216972), Sect. 2.1, which is stated there for the multistate process `Z` of two
competing risks. -/
noncomputable def causeSpecificHazard (P : Measure Ω) (T : Ω → ℝ) (J : Ω → ι) (c : ι) (t : ℝ) :
    ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (causeSpecificHazardQuotient P T J c t)

variable {P : Measure Ω} {T : Ω → ℝ} {J : Ω → ι} {c : ι}

/-- **An existing cause-specific hazard is the value of `causeSpecificHazard`.** If the
cause-specific hazard of cause `c` at time `t` exists and equals `l`, then
`causeSpecificHazard P T J c t = l`.

Source: derived here. -/
theorem HasCauseSpecificHazardAt.causeSpecificHazard_eq {t l : ℝ}
    (h : HasCauseSpecificHazardAt P T J c t l) : causeSpecificHazard P T J c t = l :=
  h.limUnder_eq

/-- **Survival and cumulative incidences add up to one.** For a measurable failure time `T` and a
cause `J` with finitely many values and measurable level sets under a probability measure `P`,
`S(t) + ∑_j F_j(t) = 1` at every time `t`, where `F_j(t) = P(T ≤ t, J = j)`.

Source: derived here, for the identity `P(Z(t) = 0) + P(Z(t) = 2) = 1 - F_1(t)` that turns Eq. (2)
into Eq. (3) of H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.2, which is
stated there for two competing risks. -/
theorem survival_add_sum_cif [Fintype ι] [IsProbabilityMeasure P] (hT : Measurable T)
    (hJ : ∀ j, MeasurableSet {ω | J ω = j}) (t : ℝ) :
    survival P T t + ∑ j, cif P T J j t = 1 := by
  have hle : MeasurableSet {ω | T ω ≤ t} := measurableSet_le hT measurable_const
  have hU : {ω | T ω ≤ t} = ⋃ j ∈ (Finset.univ : Finset ι), {ω | T ω ≤ t ∧ J ω = j} := by
    ext ω
    simp
  have h1 : P.real {ω | T ω ≤ t} = ∑ j, cif P T J j t := by
    rw [hU, measureReal_biUnion_finset]
    · rfl
    · intro i _ j _ hij
      exact Set.disjoint_left.2 fun ω hi hj => hij (hi.2.symm.trans hj.2)
    · exact fun j _ => hle.inter (hJ j)
  have h2 : {ω | t < T ω} = {ω | T ω ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  rw [survival, h2, probReal_compl_eq_one_sub hle, h1]
  ring

/-- **One minus a cumulative incidence.** Under the hypotheses of `survival_add_sum_cif`,
`1 - F_c(t) = S(t) + ∑_{j ≠ c} F_j(t)` for every cause `c` and time `t`.

Source's version: the denominator `P(Z(t) = 0) + P(Z(t) = 2)` of the reduction factor in Eq. (2)
equals `1 - F_1(t)` in Eq. (3), for two competing risks, the second the union of all other risks.

Source: H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, Eq. (2),
and Sect. 2.2, Eq. (3). -/
theorem one_sub_cif_eq_survival_add_sum [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P]
    (hT : Measurable T) (hJ : ∀ j, MeasurableSet {ω | J ω = j}) (c : ι) (t : ℝ) :
    1 - cif P T J c t = survival P T t + ∑ j ∈ Finset.univ.erase c, cif P T J j t := by
  have h := survival_add_sum_cif (P := P) hT hJ t
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  linarith

/-- **The cause-specific hazard quotient in terms of `F_c` and `S`.** For a measurable failure time
$T$ under a finite measure $P$, a measurable cause event $\{J=c\}$, and $h\ge 0$,
`P(t < T ≤ t + h, J = c | T > t) / h = (F_c(t + h) - F_c(t)) / h / S(t)`.

Source: derived here. -/
theorem causeSpecificHazardQuotient_eq [IsFiniteMeasure P] (hT : Measurable T)
    (hJc : MeasurableSet {ω | J ω = c}) {t h : ℝ} (hh : 0 ≤ h) :
    causeSpecificHazardQuotient P T J c t h =
      (cif P T J c (t + h) - cif P T J c t) / h / survival P T t := by
  have hS : MeasurableSet {ω | t < T ω} := measurableSet_lt measurable_const hT
  have hsub : {ω | t < T ω ∧ T ω ≤ t + h ∧ J ω = c} ⊆ {ω | t < T ω} := fun _ hω => hω.1
  have hle : {ω | T ω ≤ t ∧ J ω = c} ⊆ {ω | T ω ≤ t + h ∧ J ω = c} :=
    fun ω hω => ⟨by linarith [hω.1], hω.2⟩
  have heq : {ω | t < T ω ∧ T ω ≤ t + h ∧ J ω = c} =
      {ω | T ω ≤ t + h ∧ J ω = c} \ {ω | T ω ≤ t ∧ J ω = c} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (not_le.2 h1)⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨lt_of_not_ge fun h => h1 ⟨h, h3⟩, h2, h3⟩
  simp only [causeSpecificHazardQuotient, survival, cif]
  rw [measureReal_def, cond_apply hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inter_eq_right.2 hsub, ← measureReal_def, ← measureReal_def, heq,
    measureReal_sdiff hle ((measurableSet_le hT measurable_const).inter hJc)]
  ring

/-- **The cause-specific hazard of a differentiable cumulative incidence.** Let $P$ be a finite
measure, $T$ a measurable failure time, and $\{J=c\}$ a measurable cause event. If the cumulative
incidence $F_c$ has right derivative $f$ at $t$, the cause-specific hazard exists and equals
`f / S(t)`. When `S(t) = 0`, both sides are `0`, with the conditional probability given `T > t` and
the quotient by `S(t)` read as `0`.

Source: derived here from the definition of the cause-specific hazard `α_k` in H. Putter, M.
Schumacher and H. C. van Houwelingen, "On the relation between the cause-specific hazard and the
subdistribution rate for competing risks data: The Fine–Gray model revisited", Biom. J. 62(3)
(2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, whose Eq. (1) states the integrated
form `F_k(t) = ∫_0^t α_k(s) exp(-(A_1(s) + A_2(s))) ds = ∫_0^t α_k(s) S(s) ds` for continuous
cause-specific hazards. -/
theorem hasCauseSpecificHazardAt_of_hasDerivWithinAt [IsFiniteMeasure P] (hT : Measurable T)
    (hJc : MeasurableSet {ω | J ω = c}) {t f : ℝ}
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) :
    HasCauseSpecificHazardAt P T J c t (f / survival P T t) := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd.Ioi_of_Ici
  refine ((hs.comp (tendsto_add_nhdsGT' t)).div_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left,
    causeSpecificHazardQuotient_eq hT hJc hh.le]

/-- **Logarithmic derivative of one minus a cumulative incidence.** Write $F_c$ for the cumulative
incidence of cause $c$. If $F_c$ has derivative $f$ within a set $A$ at $t$ and $F_c(t)<1$, then
$-\log(1-F_c)$ has derivative $f/(1-F_c(t))$ within $A$ at $t$.

Source: derived here, for the expression `λ(t) = -d log{1 - F_1(t)} / dt` of the subdistribution
hazard in H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, which is
stated there for two competing risks. -/
theorem hasDerivWithinAt_neg_log_one_sub_cif {A : Set ℝ} {t f : ℝ}
    (hd : HasDerivWithinAt (cif P T J c) f A t) (hlt : cif P T J c t < 1) :
    HasDerivWithinAt (fun s => -Real.log (1 - cif P T J c s)) (f / (1 - cif P T J c t)) A t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.sub hd).log (sub_pos.2 hlt).ne'
  exact h.neg.congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- A monotone cumulative incidence has a nonnegative right derivative. -/
private lemma nonneg_of_hasDerivWithinAt_cif [IsFiniteMeasure P] {t f : ℝ}
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) : 0 ≤ f := by
  refine hd.nonneg_of_monotoneOn ?_ (cif_mono.monotoneOn _)
  rw [accPt_principal_iff_nhdsWithin, Ici_sdiff_left]
  infer_instance

/-- `S(t) ≤ 1 - F_c(t)`, as `{T > t}` and `{T ≤ t, J = c}` are disjoint. -/
private lemma survival_le_one_sub_cif [IsProbabilityMeasure P] (hT : Measurable T)
    (hJc : MeasurableSet {ω | J ω = c}) (t : ℝ) : survival P T t ≤ 1 - cif P T J c t := by
  have hdisj : Disjoint {ω | t < T ω} {ω | T ω ≤ t ∧ J ω = c} :=
    Set.disjoint_left.2 fun _ h1 h2 => absurd h2.1 (not_le.2 h1)
  have h := measureReal_union (μ := P) hdisj ((measurableSet_le hT measurable_const).inter hJc)
  have h1 : P.real ({ω | t < T ω} ∪ {ω | T ω ≤ t ∧ J ω = c}) ≤ 1 := measureReal_le_one
  simp only [survival, cif]
  linarith

/-- **Subdistribution hazard from the cause-specific hazard.** For a measurable failure time `T`, a
cause `J` with measurable level set `{J = c}` under a probability measure `P`, and a time `t` with
$S(t)>0$ such that the cumulative incidence function $F_c$ of cause $c$ is continuous from both
sides at every point of $[t,t+\varepsilon)$ for some $\varepsilon>0$ and has right derivative at
$t$, $\lambda_c^{*}(t)=\frac{S(t)}{1-F_c(t)}\,\lambda_c(t)$.

Source's version: `λ(t) = r(t) α_1(t)` with the reduction factor `r(t) = S(t) / (1 - F_1(t))`, for
two competing risks, the second the union of all other risks.

Source: H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, Eq. (2),
and Sect. 2.2, Eq. (3). -/
theorem subdistHazard_eq_div_one_sub_cif_mul [IsProbabilityMeasure P] (hT : Measurable T)
    (hJc : MeasurableSet {ω | J ω = c}) {t f : ℝ}
    (hc : ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif P T J c) s)
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) (hS : 0 < survival P T t) :
    subdistHazard P T J c t =
      survival P T t / (1 - cif P T J c t) * causeSpecificHazard P T J c t := by
  rw [(hasSubdistHazardAt_of_hasDerivWithinAt hT hJc hc hd).subdistHazard_eq,
    (hasCauseSpecificHazardAt_of_hasDerivWithinAt hT hJc hd).causeSpecificHazard_eq]
  have h1 : 0 < 1 - cif P T J c t := hS.trans_le (survival_le_one_sub_cif hT hJc t)
  field_simp

/-- **Subdistribution hazard from the cause-specific hazard, competing-incidence form.** Under the
hypotheses of `subdistHazard_eq_div_one_sub_cif_mul`, for a failure cause `J` with finitely many
values and measurable level sets, `λ*_c(t) = S(t) / (S(t) + ∑_{j ≠ c} F_j(t)) · λ_c(t)`.

Source's version: `λ(t) = r(t) α_1(t)` with the reduction factor
`r(t) = P(Z(t) = 0) / (P(Z(t) = 0) + P(Z(t) = 2))`, for two competing risks, the second the union of
all other risks, so that `P(Z(t) = 2) = ∑_{j ≠ 1} F_j(t)`.

Source: H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, Eq. (2).
-/
theorem subdistHazard_eq_div_survival_add_sum_mul [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure P] (hT : Measurable T) (hJ : ∀ j, MeasurableSet {ω | J ω = j})
    {t f : ℝ} (hc : ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif P T J c) s)
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) (hS : 0 < survival P T t) :
    subdistHazard P T J c t = survival P T t /
      (survival P T t + ∑ j ∈ Finset.univ.erase c, cif P T J j t) *
        causeSpecificHazard P T J c t := by
  rw [← one_sub_cif_eq_survival_add_sum hT hJ c t]
  exact subdistHazard_eq_div_one_sub_cif_mul hT (hJ c) hc hd hS

/-- **The subdistribution hazard is nonnegative.** For a measurable failure time `T` and a
measurable level set `{J = c}` under a probability measure `P`, if the cumulative incidence function
$F_c$ is continuous from both sides at every point of $[t,t+\varepsilon)$ for some $\varepsilon>0$
and has right derivative at $t$, then $0\le\lambda_c^{*}(t)$.

Source's version: the reduction factor satisfies `0 ≤ r(t) ≤ 1`, so `λ(t) = r(t) α_1(t) ≥ 0`, for
two competing risks.

Source: H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.2, after
Eq. (3). -/
theorem subdistHazard_nonneg [IsProbabilityMeasure P] (hT : Measurable T)
    (hJc : MeasurableSet {ω | J ω = c}) {t f : ℝ}
    (hc : ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif P T J c) s)
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) : 0 ≤ subdistHazard P T J c t := by
  rw [(hasSubdistHazardAt_of_hasDerivWithinAt hT hJc hc hd).subdistHazard_eq]
  exact div_nonneg (nonneg_of_hasDerivWithinAt_cif hd) (sub_nonneg.2 measureReal_le_one)

/-- **The subdistribution hazard is at most the cause-specific hazard.** Under the hypotheses of
`subdistHazard_eq_div_one_sub_cif_mul`, `λ*_c(t) ≤ λ_c(t)`.

Source's version: the reduction factor satisfies `0 ≤ r(t) ≤ 1`, so `λ(t) = r(t) α_1(t) ≤ α_1(t)`,
for two competing risks.

Source: H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, Eq. (2),
and Sect. 2.2, Eq. (3) and after it. -/
theorem subdistHazard_le_causeSpecificHazard [IsProbabilityMeasure P] (hT : Measurable T)
    (hJc : MeasurableSet {ω | J ω = c}) {t f : ℝ}
    (hc : ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif P T J c) s)
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) (hS : 0 < survival P T t) :
    subdistHazard P T J c t ≤ causeSpecificHazard P T J c t := by
  rw [(hasSubdistHazardAt_of_hasDerivWithinAt hT hJc hc hd).subdistHazard_eq,
    (hasCauseSpecificHazardAt_of_hasDerivWithinAt hT hJc hd).causeSpecificHazard_eq]
  exact div_le_div_of_nonneg_left (nonneg_of_hasDerivWithinAt_cif hd) hS
    (survival_le_one_sub_cif hT hJc t)

/-- **When the two hazards agree.** Under the hypotheses of `subdistHazard_eq_div_one_sub_cif_mul`,
for a failure cause `J` with finitely many values and measurable level sets, if moreover
`λ_c(t) > 0`, then `λ*_c(t) = λ_c(t)` if and only if `∑_{j ≠ c} F_j(t) = 0`: no competing failure
has occurred by time `t`.

Source: derived here, from the reduction factor `r(t) = P(Z(t) = 0) / (P(Z(t) = 0) + P(Z(t) = 2))`
of Eq. (2) of H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, which is
stated there for two competing risks. -/
theorem subdistHazard_eq_causeSpecificHazard_iff [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure P] (hT : Measurable T) (hJ : ∀ j, MeasurableSet {ω | J ω = j})
    {t f : ℝ} (hc : ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif P T J c) s)
    (hd : HasDerivWithinAt (cif P T J c) f (Ici t) t) (hS : 0 < survival P T t)
    (hpos : 0 < causeSpecificHazard P T J c t) :
    subdistHazard P T J c t = causeSpecificHazard P T J c t ↔
      ∑ j ∈ Finset.univ.erase c, cif P T J j t = 0 := by
  have hcs := (hasCauseSpecificHazardAt_of_hasDerivWithinAt hT (hJ c) hd).causeSpecificHazard_eq
  rw [(hasSubdistHazardAt_of_hasDerivWithinAt hT (hJ c) hc hd).subdistHazard_eq, hcs,
    one_sub_cif_eq_survival_add_sum hT hJ c t]
  rw [hcs] at hpos
  have hf : 0 < f := by
    have := mul_pos hpos hS
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hR : 0 ≤ ∑ j ∈ Finset.univ.erase c, cif P T J j t :=
    Finset.sum_nonneg fun j _ => measureReal_nonneg
  rw [div_eq_div_iff (by positivity) hS.ne']
  constructor
  · intro h
    have h' : f * (survival P T t + ∑ j ∈ Finset.univ.erase c, cif P T J j t - survival P T t) =
        0 := by
      linarith
    rw [add_sub_cancel_left] at h'
    exact (mul_eq_zero.1 h').resolve_left hf.ne'
  · intro h
    rw [h, add_zero]

/-- A cumulative incidence function of a failure time `T > 0` that is differentiable on `[0, ∞)` is
continuous at every `t ≥ 0`. -/
private lemma continuousAt_cif_of_differentiableOn [IsFiniteMeasure P] (hpos : ∀ᵐ ω ∂P, 0 < T ω)
    (hF : DifferentiableOn ℝ (cif P T J c) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (cif P T J c) t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact ((hF t ht.le).differentiableAt (Ici_mem_nhds ht)).continuousAt
  · have h0 : ∀ s ∈ Iic (0 : ℝ), cif P T J c s = 0 := fun s hs =>
      le_antisymm ((cif_mono hs).trans (cif_zero_of_ae_pos hpos).le) measureReal_nonneg
    have hl : ContinuousWithinAt (cif P T J c) (Iic 0) 0 :=
      continuousWithinAt_const.congr h0 (h0 0 le_rfl)
    have h := hl.union (hF 0 le_rfl).continuousWithinAt
    rwa [Iic_union_Ici, continuousWithinAt_univ] at h

/-- **Cause-specific versus subdistribution hazard identity.** For a measurable failure time `T > 0`
and a failure cause `J` with finitely many values and measurable level sets under a probability
measure `P`, if the cumulative incidence function `F_c` of cause `c` is differentiable on `[0, ∞)`,
with a one-sided derivative at `0`, then at every time `t ≥ 0` with `S(t) > 0`:

1. `λ*_c(t) = S(t) / (1 - F_c(t)) · λ_c(t) = S(t) / (S(t) + ∑_{j ≠ c} F_j(t)) · λ_c(t)`;
2. `0 ≤ λ*_c(t) ≤ λ_c(t)`, and if `λ_c(t) > 0`, then `λ*_c(t) = λ_c(t)` if and only if
   `∑_{j ≠ c} F_j(t) = 0`.

Source's version: `λ(t) = r(t) α_1(t)` with
`r(t) = P(Z(t) = 0) / (P(Z(t) = 0) + P(Z(t) = 2)) = S(t) / (1 - F_1(t))` and `0 ≤ r(t) ≤ 1`, for two
competing risks, the second the union of all other risks.

Source: H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the
cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model
revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, Eq. (2),
and Sect. 2.2, Eq. (3) and after it; derived here: the equality case. -/
theorem subdistHazard_eq_and_le_causeSpecificHazard [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure P] (hT : Measurable T) (hJ : ∀ j, MeasurableSet {ω | J ω = j})
    (hpos : ∀ᵐ ω ∂P, 0 < T ω) (hF : DifferentiableOn ℝ (cif P T J c) (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) (hS : 0 < survival P T t) :
    (subdistHazard P T J c t =
        survival P T t / (1 - cif P T J c t) * causeSpecificHazard P T J c t ∧
      subdistHazard P T J c t = survival P T t /
        (survival P T t + ∑ j ∈ Finset.univ.erase c, cif P T J j t) *
          causeSpecificHazard P T J c t) ∧
    (0 ≤ subdistHazard P T J c t ∧ subdistHazard P T J c t ≤ causeSpecificHazard P T J c t ∧
      (0 < causeSpecificHazard P T J c t →
        (subdistHazard P T J c t = causeSpecificHazard P T J c t ↔
          ∑ j ∈ Finset.univ.erase c, cif P T J j t = 0))) := by
  have hc : ∀ᶠ s in 𝓝[≥] t, ContinuousAt (cif P T J c) s :=
    eventually_mem_nhdsWithin.mono fun s (hs : t ≤ s) =>
      continuousAt_cif_of_differentiableOn hpos hF (ht.trans hs)
  have hd := ((hF t ht).hasDerivWithinAt).mono (Ici_subset_Ici.2 ht)
  exact ⟨⟨subdistHazard_eq_div_one_sub_cif_mul hT (hJ c) hc hd hS,
      subdistHazard_eq_div_survival_add_sum_mul hT hJ hc hd hS⟩,
    subdistHazard_nonneg hT (hJ c) hc hd,
    subdistHazard_le_causeSpecificHazard hT (hJ c) hc hd hS,
    subdistHazard_eq_causeSpecificHazard_iff hT hJ hc hd hS⟩

end CauseSpecific

end MathlibExt.Probability.Statistics.FineGray
