/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Distributions.HypoexponentialLaplace
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold

/-!
# Neutral-phase occupancy and arrival laws in multistage carcinogenesis

Zhang and Bozic model progression from healthy tissue to cancer by a continuous-time multitype
branching process along a linear pathway `0 → 1 → ⋯ → q + 1` (their model (1)). A type-`i` cell
divides at rate `b i`, dies at rate `d i` and mutates into type `i + 1` at rate `u i`, the
mutating cell changing type. The process starts from `N` healthy (type-`0`) cells. Types
`0, …, k` are at homeostasis (`b i = d i = 0`), with pairwise distinct mutation rates
`u 0, …, u k > 0`, and type `k + 1` is the first growing type (net growth rate
`λ_{k+1} = b_{k+1} - d_{k+1} > 0`).

Without division or death in the homeostatic phase, each founder's lineage is a single cell that
stays in type `i ≤ k` for an exponential time of rate `u i` and then moves on. This file records
that neutral phase by its holding times (`IsNeutralPhase`): `W n i` is the time the lineage of
founder `n` spends in type `i`, the founders' lineages are independent, and within a lineage
the holding times are independent exponential variables. The lineage of founder `n` reaches
type `l` at `τ'_l = W n 0 + ⋯ + W n (l - 1)` (`arrivalTime`), and `N_l(t)` is the number of
lineages in type `l` at time `t` (`typeCount`).

## Main results

* `IsNeutralPhase.hasLaw_arrivalTime`: `τ'_{l+1}` has the hypoexponential law of the rates
  `u 0, …, u l` (`l ≤ k`).
* `IsNeutralPhase.measure_occupancy`: each lineage is in type `l ≤ k` at time `t ≥ 0` with
  probability `p_l(t) = (∏_{i < l} u_i) ∑_{i ≤ l} e^{-u_i t} / ∏_{j ≤ l, j ≠ i} (u_j - u_i)`.
* `IsNeutralPhase.hasLaw_typeCount`, `IsNeutralPhase.measureReal_typeCount_eq`:
  `N_l(t) ∼ Binomial(N, p_l(t))`.
* `IsNeutralPhase.integral_typeCount`, `IsNeutralPhase.integral_typeCount_armitageDoll`:
  `E[N_l(t)] = N p_l(t)`, which is `N (∏_{i < l} u_i) t^l / l!` up to the Armitage–Doll
  remainder.
* `ae_tendsto_firstGrowingCount` (Lemma 1, limit): if a clone of the first growing type founded
  at time `0` satisfies `e^{-λ s} Z(s) → V` almost surely, then the clone founded at `τ'_{k+1}`
  satisfies `e^{-λ t} N^{*′}_{k+1}(t) → X_{k+1} = V e^{-λ τ'_{k+1}}` almost surely.
* `IsNeutralPhase.integral_exp_neg_mul_limit` (Lemma 1, Laplace transform): if `V` is exponential
  of rate `1` and independent of `τ'_{k+1}`, then
  `E[e^{-θ X_{k+1}}] = ∑_{i ≤ k} (∏_{j ≤ k, j ≠ i} u_j / (u_j - u_i)) ₂F₁(1, u_i/λ; 1 + u_i/λ; -θ)`.

The clone of the first growing type is the linear birth–death process with division rate `b`
and death rate `d` started from one cell (`cloneSize`, built by the jump-chain/holding-time
construction). The almost sure convergence of `e^{-(b - d) s} Z(s)`, and the exponential law of
its limit when `d = 0`, are recorded in
`WantedExt.Biology.CancerGenomics.MultistageNeutralOccupancyWanted.ae_tendsto_cloneSize`.

## References

* R. Zhang, I. Bozic, "Accumulation of Oncogenic Mutations During Progression from Healthy
  Tissue to Cancer", *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1); Results,
  "Population Sizes", Equation (2); Appendix A, Assumptions 1 and 4; Appendix A.1, Equation (A2);
  Appendix A.2, Equations (A5)–(A7) and Lemma 1; Appendix A.3.
  <https://doi.org/10.1007/s11538-024-01372-3>, PMCID PMC11522190.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

open scoped NNReal

namespace Domains.Biology.CancerGenomics.MultistageNeutralOccupancy

@[expose] public section

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The homeostatic phase of the multistage model** (Zhang–Bozic model (1) with types
`0, …, k` at homeostasis). There are `N` founders, all of type `0` at time `0`. A cell of type
`i ≤ k` neither divides nor dies and mutates into type `i + 1` at rate `u i`, so the lineage of
founder `n` is a single cell, and `W n i` is the time it spends in type `i` (`i ≤ k`), on the
probability space `(Ω, P)`. The predicate states:

* the mutation rates `u 0, …, u k` are positive and pairwise distinct (the source's
  Assumption 1);
* each holding time `W n i` (`i ≤ k`) is measurable and exponential of rate `u i`;
* within each lineage the holding times `W n 0, …, W n k` are independent;
* the lineages are independent: the vectors `(W n 0, …, W n k)`, `n < N`, are independent.

This is the jump-chain/holding-time description of the homeostatic phase of the branching
process; the two independence fields together say that all `N (k + 1)` holding times are
independent. Nothing is assumed about `W n i` for `i > k` or about the rates `u i` for `i > k`.
Units: rates per unit time, times in the same unit.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1) and
Appendix A, Assumption 1; Appendix A.2 (holding times `Exp(u_i)`) and Appendix A.3 (independent
lineages). -/
structure IsNeutralPhase (P : Measure Ω) (N k : ℕ) (u : ℕ → ℝ) (W : Fin N → ℕ → Ω → ℝ) :
    Prop where
  /-- The mutation rates `u 0, …, u k` are positive. -/
  rate_pos : ∀ i ≤ k, 0 < u i
  /-- The mutation rates `u 0, …, u k` are pairwise distinct. -/
  rate_injOn : Set.InjOn u (range (k + 1) : Set ℕ)
  /-- The holding times are measurable. -/
  measurable : ∀ n, ∀ i ≤ k, Measurable (W n i)
  /-- The holding time of lineage `n` in type `i ≤ k` is exponential of rate `u i`. -/
  hasLaw : ∀ n, ∀ i ≤ k, HasLaw (W n i) (expMeasure (u i)) P
  /-- Within each lineage the holding times `W n 0, …, W n k` are independent. -/
  iIndepFun_stages : ∀ n, iIndepFun (fun i : Fin (k + 1) ↦ W n i) P
  /-- The lineages are independent: the holding-time vectors of different founders are
  independent. -/
  iIndepFun_lineages : iIndepFun (fun n ω (i : Fin (k + 1)) ↦ W n i ω) P

/-- **Arrival time of type `l` in a lineage.** `τ'_l = W n 0 + ⋯ + W n (l - 1)`, the time at which
the lineage of founder `n` enters type `l`, so `τ'_0 = 0`. In `IsNeutralPhase` it is meaningful
for `l ≤ k + 1`; `τ'_{k+1}` is the arrival time of the first growing type.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2
(`τ'_{l+1} = ∑_{i=0}^{l} Exp(u_i)`). -/
def arrivalTime {N : ℕ} (W : Fin N → ℕ → Ω → ℝ) (n : Fin N) (l : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range l, W n i ω

/-- **Number of lineages in type `l` at time `t`.** `N_l(t) = #{n < N : τ'_l ≤ t < τ'_{l+1}}`, the
type-`l` population of the homeostatic phase: a lineage is in type `l` from its arrival in type `l`
until it mutates into type `l + 1`. In `IsNeutralPhase` it is meaningful for `l ≤ k`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Equation (A5), and Appendix A.3. -/
def typeCount {N : ℕ} (W : Fin N → ℕ → Ω → ℝ) (l : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  {n : Fin N | arrivalTime W n l ω ≤ t ∧ t < arrivalTime W n (l + 1) ω}.ncard

namespace IsNeutralPhase

variable {P : Measure Ω} {N k : ℕ} {u : ℕ → ℝ} {W : Fin N → ℕ → Ω → ℝ}

lemma isProbabilityMeasure (h : IsNeutralPhase P N k u W) : IsProbabilityMeasure P :=
  h.iIndepFun_lineages.isProbabilityMeasure

private lemma iIndepFun_fin (h : IsNeutralPhase P N k u W) (n : Fin N) {l : ℕ} (hl : l ≤ k) :
    iIndepFun (fun i : Fin (l + 1) ↦ W n i) P :=
  (h.iIndepFun_stages n).precomp (g := Fin.castLE (by omega)) (Fin.castLE_injective _)

/-- **The arrival time of type `l + 1` is hypoexponential.** In the homeostatic phase, for
`l ≤ k`, the arrival time `τ'_{l+1} = ∑_{i=0}^{l} W n i` of type `l + 1` in any lineage has the
hypoexponential law with density

$$p_{\tau'_{l+1}}(x) = \sum_{i=0}^{l} \Big(\prod_{j \le l,\ j \ne i}
\frac{u_j}{u_j - u_i}\Big)\, u_i\, e^{-u_i x} \qquad (x \ge 0),$$

and density `0` on `x < 0`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
density of `τ'_{l+1}`. -/
theorem hasLaw_arrivalTime (h : IsNeutralPhase P N k u W) (n : Fin N) {l : ℕ} (hl : l ≤ k) :
    HasLaw (arrivalTime W n (l + 1)) (hypoexpMeasure u (l + 1)) P := by
  have := h.isProbabilityMeasure
  have hS := hasLaw_sum_hypoexpMeasure (h.iIndepFun_fin n hl) (by omega)
    (fun i hi ↦ h.hasLaw n i (by omega)) (fun i hi ↦ h.rate_pos i (by omega))
    (h.rate_injOn.mono (by simp; omega))
  convert hS using 1
  funext ω
  simp [arrivalTime]

/-- **Occupancy probability of a homeostatic type.** In the homeostatic phase, for `l ≤ k` and
`t ≥ 0`, the lineage of each founder is in type `l` at time `t` with probability

$$p_l(t) = P(\tau'_l \le t < \tau'_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l}
\frac{e^{-u_i t}}{\prod_{j \le l,\ j \ne i} (u_j - u_i)}.$$

For `l = 0` this is `e^{-u_0 t}`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Equations (A5) and (A6). -/
theorem measure_occupancy (h : IsNeutralPhase P N k u W) (n : Fin N) {l : ℕ} (hl : l ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | arrivalTime W n l ω ≤ t ∧ t < arrivalTime W n (l + 1) ω} =
      ENNReal.ofReal (hypoexpOccupancy u l t) := by
  have := h.isProbabilityMeasure
  exact measure_sum_le_lt_sum_eq_hypoexpOccupancy (h.iIndepFun_fin n hl)
    (fun i hi ↦ h.hasLaw n i (by omega)) (fun i hi ↦ h.rate_pos i (by omega))
    (h.rate_injOn.mono (by simp; omega)) ht

end IsNeutralPhase

/-- The event that lineage `n` is in type `l` at time `t`. -/
private def occEvent {N : ℕ} (W : Fin N → ℕ → Ω → ℝ) (n : Fin N) (l : ℕ) (t : ℝ) : Set Ω :=
  {ω | arrivalTime W n l ω ≤ t ∧ t < arrivalTime W n (l + 1) ω}

/-- A vector of the first `k + 1` sojourn times, extended by `0`. -/
private def stageExt (k : ℕ) (x : Fin (k + 1) → ℝ) (i : ℕ) : ℝ :=
  if h : i < k + 1 then x ⟨i, h⟩ else 0

private def occSet (k l : ℕ) (t : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {x | ∑ i ∈ range l, stageExt k x i ≤ t ∧ t < ∑ i ∈ range (l + 1), stageExt k x i}

private lemma measurable_sum_stageExt (k m : ℕ) :
    Measurable fun x : Fin (k + 1) → ℝ ↦ ∑ i ∈ range m, stageExt k x i := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  unfold stageExt
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private lemma measurableSet_occSet (k l : ℕ) (t : ℝ) : MeasurableSet (occSet k l t) :=
  (measurableSet_le (measurable_sum_stageExt k l) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_sum_stageExt k (l + 1)))

private lemma sum_stageExt {N : ℕ} (W : Fin N → ℕ → Ω → ℝ) (n : Fin N) (ω : Ω) {k m : ℕ}
    (hm : m ≤ k + 1) :
    ∑ i ∈ range m, stageExt k (fun i : Fin (k + 1) ↦ W n i ω) i = arrivalTime W n m ω := by
  refine sum_congr rfl fun i hi ↦ ?_
  have : i < k + 1 := by simp at hi; omega
  simp [stageExt, this]

namespace IsNeutralPhase

variable {P : Measure Ω} {N k : ℕ} {u : ℕ → ℝ} {W : Fin N → ℕ → Ω → ℝ}

private lemma occEvent_eq (n : Fin N) {l : ℕ} (hl : l ≤ k) (t : ℝ) :
    occEvent W n l t = (fun ω (i : Fin (k + 1)) ↦ W n i ω) ⁻¹' occSet k l t := by
  ext ω
  simp only [occEvent, occSet, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [sum_stageExt W n ω (by omega), sum_stageExt W n ω (by omega)]

private lemma measurableSet_occEvent (h : IsNeutralPhase P N k u W) (n : Fin N) {l : ℕ}
    (hl : l ≤ k) (t : ℝ) : MeasurableSet (occEvent W n l t) := by
  rw [occEvent_eq n hl]
  exact (measurable_pi_iff.2 fun (i : Fin (k + 1)) ↦ h.measurable n i (Nat.lt_succ_iff.1 i.isLt))
    (measurableSet_occSet k l t)

private lemma iIndepSet_occEvent (h : IsNeutralPhase P N k u W) {l : ℕ} (hl : l ≤ k) (t : ℝ) :
    iIndepSet (fun n ↦ occEvent W n l t) P := by
  rw [iIndepSet_iff_meas_biInter fun n ↦ h.measurableSet_occEvent n hl t]
  intro S
  simp_rw [occEvent_eq _ hl]
  exact h.iIndepFun_lineages.measure_inter_preimage_eq_mul S (sets := fun _ ↦ occSet k l t)
    fun _ _ ↦ measurableSet_occSet k l t

private lemma measureReal_occEvent (h : IsNeutralPhase P N k u W) (n : Fin N) {l : ℕ}
    (hl : l ≤ k) {t : ℝ} (ht : 0 ≤ t) : P.real (occEvent W n l t) = hypoexpOccupancy u l t := by
  rw [measureReal_def, occEvent, h.measure_occupancy n hl ht, ENNReal.toReal_ofReal
    (hypoexpOccupancy_nonneg u l (h.rate_injOn.mono (by simp; omega))
      (fun i hi ↦ (h.rate_pos i (by omega)).le) ht)]

/-- **Mass function of the type-`l` population.** In the homeostatic phase, for `l ≤ k`, `t ≥ 0`
and every `j`, the number `N_l(t)` of lineages in type `l` at time `t` satisfies

$$P(N_l(t) = j) = \binom{N}{j} p_l(t)^j (1 - p_l(t))^{N - j},$$

with `p_l(t) = hypoexpOccupancy u l t` (and `N.choose j = 0` for `j > N`).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes", and Appendix A.3. -/
theorem measureReal_typeCount_eq (h : IsNeutralPhase P N k u W) {l : ℕ} (hl : l ≤ k) {t : ℝ}
    (ht : 0 ≤ t) (j : ℕ) :
    P.real {ω | typeCount W l t ω = j} =
      N.choose j * hypoexpOccupancy u l t ^ j * (1 - hypoexpOccupancy u l t) ^ (N - j) :=
  (h.iIndepSet_occEvent hl t).measureReal_ncard_eq (fun n ↦ h.measurableSet_occEvent n hl t)
    (fun n ↦ h.measureReal_occEvent n hl ht) j

/-- **The type-`l` population is binomial.** In the homeostatic phase, for `l ≤ k` and `t ≥ 0`,
the number `N_l(t)` of lineages in type `l` at time `t` has the law `Binomial(N, p_l(t))`, where
`q ∈ [0, 1]` is any element of the unit interval whose value is
`p_l(t) = hypoexpOccupancy u l t` (for `N > 0` one exists by `hypoexpOccupancy_nonneg` and
`IsNeutralPhase.hypoexpOccupancy_le_one`).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes", and Appendix A.3. -/
theorem hasLaw_typeCount (h : IsNeutralPhase P N k u W) {l : ℕ} (hl : l ≤ k) {t : ℝ}
    (ht : 0 ≤ t) {q : unitInterval} (hq : (q : ℝ) = hypoexpOccupancy u l t) :
    HasLaw (typeCount W l t) (binomial N q) P :=
  (h.iIndepSet_occEvent hl t).hasLaw_ncard_binomial (fun n ↦ h.measurableSet_occEvent n hl t)
    (fun n ↦ by rw [h.measureReal_occEvent n hl ht, hq])

/-- **The occupancy probability is at most one.** In the homeostatic phase with at least one
founder, `p_l(t) ≤ 1` for `l ≤ k` and `t ≥ 0`, as it is the probability of an event.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Equations (A5) and (A6) (`p_l(t)` is the parameter of the Bernoulli law of `N'_l(t)`). -/
theorem hypoexpOccupancy_le_one (h : IsNeutralPhase P N k u W) (hN : 0 < N) {l : ℕ}
    (hl : l ≤ k) {t : ℝ} (ht : 0 ≤ t) : hypoexpOccupancy u l t ≤ 1 := by
  have := h.isProbabilityMeasure
  rw [← h.measureReal_occEvent ⟨0, hN⟩ hl ht]
  exact measureReal_le_one

/-- **Mean type-`l` population.** In the homeostatic phase, for `l ≤ k` and `t ≥ 0`,
`E[N_l(t)] = N p_l(t)`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes". -/
theorem integral_typeCount (h : IsNeutralPhase P N k u W) {l : ℕ} (hl : l ≤ k) {t : ℝ}
    (ht : 0 ≤ t) : ∫ ω, (typeCount W l t ω : ℝ) ∂P = N * hypoexpOccupancy u l t := by
  classical
  have := h.isProbabilityMeasure
  have hcount : ∀ ω, (typeCount W l t ω : ℝ) =
      ∑ n, (occEvent W n l t).indicator (1 : Ω → ℝ) ω := by
    intro ω
    rw [typeCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
    push_cast
    simp [Set.indicator_apply, occEvent]
  simp_rw [hcount]
  rw [integral_finsetSum _ fun n _ ↦ ?_]
  swap
  · exact (integrable_const (1 : ℝ)).indicator (h.measurableSet_occEvent n hl t)
  simp_rw [integral_indicator_one (h.measurableSet_occEvent _ hl t),
    h.measureReal_occEvent _ hl ht]
  simp

/-- **Armitage–Doll power law for the mean type-`l` population.** In the homeostatic phase, let
`l ≤ k`, `t ≥ 0`, and let `m` bound the rates `u 0, …, u l`. Then

$$0 \le N \Big(\prod_{i<l} u_i\Big) \frac{t^l}{l!} - \mathbb E[N_l(t)] \le
N \Big(\prod_{i<l} u_i\Big) \frac{m\, t^{l+1}}{l!},$$

so `E[N_l(t)] = N (∏_{i < l} u_i) t^l / l! (1 + O(m t))` for small mutation rates.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes", Equation (2). -/
theorem integral_typeCount_armitageDoll (h : IsNeutralPhase P N k u W) {l : ℕ} (hl : l ≤ k)
    {t : ℝ} (ht : 0 ≤ t) {m : ℝ} (hm : ∀ i ≤ l, u i ≤ m) :
    0 ≤ N * ((∏ i ∈ range l, u i) * t ^ l / l.factorial) - ∫ ω, (typeCount W l t ω : ℝ) ∂P ∧
      N * ((∏ i ∈ range l, u i) * t ^ l / l.factorial) - ∫ ω, (typeCount W l t ω : ℝ) ∂P ≤
        N * ((∏ i ∈ range l, u i) * (m * t ^ (l + 1) / l.factorial)) := by
  obtain ⟨h0, h1, -⟩ := hypoexpOccupancy_armitageDoll u l (h.rate_injOn.mono (by simp; omega))
    (fun i hi ↦ ⟨(h.rate_pos i (by omega)).le, hm i (by omega)⟩) ht
  rw [h.integral_typeCount hl ht, ← mul_sub]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact ⟨mul_nonneg hN h0, mul_le_mul_of_nonneg_left h1 hN⟩

/-- **Laplace transform of the limit of the first growing type** (Zhang–Bozic Lemma 1 and
Equation (A7)). In the homeostatic phase, fix a lineage `n`, let `r = λ_{k+1} > 0` be the net
growth rate of the first growing type, and let `V` be the limit for a clone of that type founded
at time `0`. Suppose that `V` is exponential of rate `1`, that is `E[e^{-θ V}] = 1 / (1 + θ)`
(the case without death of the growing type, the source's Assumption 4 and Equation (A2)), and
that `V` is independent of the arrival time `τ'_{k+1}`. Then for every `θ ≥ 0` the limit
`X_{k+1} = V e^{-λ_{k+1} τ'_{k+1}}` satisfies

$$\mathbb E\big[e^{-\theta X_{k+1}}\big] = \sum_{i=0}^{k} \Big(\prod_{j \le k,\ j \ne i}
\frac{u_j}{u_j - u_i}\Big)\, {}_2F_1\Big(1, \frac{u_i}{\lambda_{k+1}};
1 + \frac{u_i}{\lambda_{k+1}}; -\theta\Big),$$

with `₂F₁(1, s; 1 + s; z)` given by its Euler integral `euler2F1One s z`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.1,
Equation (A2); Appendix A.2, Lemma 1 and Equation (A7); Appendix A, Assumption 4. -/
theorem integral_exp_neg_mul_limit (h : IsNeutralPhase P N k u W) (n : Fin N) {V : Ω → ℝ}
    (hV : HasLaw V (expMeasure 1) P) (hVτ : IndepFun V (arrivalTime W n (k + 1)) P) {r θ : ℝ}
    (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * (V ω * exp (-(r * arrivalTime W n (k + 1) ω))))) ∂P =
      ∑ i ∈ range (k + 1), hypoexpCoeff u (k + 1) i * euler2F1One (u i / r) (-θ) := by
  have := h.isProbabilityMeasure
  exact integral_exp_neg_mul_mul_exp_neg_mul (fun i hi ↦ h.rate_pos i (by omega)) h.rate_injOn
    hV (h.hasLaw_arrivalTime n le_rfl) hVτ hr hθ

/-- **Lemma 1 Laplace transform as hypergeometric series.** Under the hypotheses of
`IsNeutralPhase.integral_exp_neg_mul_limit` and `0 ≤ θ < 1`, the hypergeometric functions in
`E[e^{-θ X_{k+1}}]` are Mathlib's `ordinaryHypergeometric 1 (u_i / λ) (1 + u_i / λ) (-θ)`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Equation (A7). -/
theorem integral_exp_neg_mul_limit_eq_ordinaryHypergeometric (h : IsNeutralPhase P N k u W)
    (n : Fin N) {V : Ω → ℝ} (hV : HasLaw V (expMeasure 1) P)
    (hVτ : IndepFun V (arrivalTime W n (k + 1)) P) {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) :
    ∫ ω, exp (-(θ * (V ω * exp (-(r * arrivalTime W n (k + 1) ω))))) ∂P =
      ∑ i ∈ range (k + 1), hypoexpCoeff u (k + 1) i *
        ordinaryHypergeometric 1 (u i / r) (1 + u i / r) (-θ) := by
  rw [h.integral_exp_neg_mul_limit n hV hVτ hr hθ]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [euler2F1One_eq_ordinaryHypergeometric (div_pos (h.rate_pos i (by simp at hi; omega)) hr)
    (by rw [abs_neg, abs_of_nonneg hθ]; exact hθ1)]

end IsNeutralPhase

/-! ### The clone of the first growing type -/

/-- **Event rates of a clone of the first growing type.** A clone of `m` cells divides
(event `0`) at total rate `b m` and loses a cell (event `1`) at total rate `d m`, for division
rate `b ≥ 0` and death rate `d ≥ 0` per cell.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1)
(type-`i` cells divide at rate `b_i` and die at rate `d_i`) and Appendix A.1. -/
def cloneRate (b d : ℝ≥0) (e : Fin 2) (m : ℕ) : ℝ :=
  (if e = 0 then (b : ℝ) else d) * m

/-- **Event successors of a clone.** A division (event `0`) takes a clone of `m` cells to
`m + 1`; a death (event `1`) takes it to `m - 1` (truncated subtraction, which is never used at
`m = 0` since both rates vanish there).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1)
(a cell divides into two daughter cells of the same type, or dies) and Appendix A.1. -/
def cloneSucc (e : Fin 2) (m : ℕ) : ℕ :=
  if e = 0 then m + 1 else m - 1

lemma cloneRate_nonneg (b d : ℝ≥0) (e : Fin 2) (m : ℕ) : 0 ≤ cloneRate b d e m := by
  unfold cloneRate
  split_ifs <;> positivity

/-- **Law of the randomness driving a clone.** The law of the i.i.d. steps of the
jump-chain/holding-time construction of the linear birth–death chain on `ℕ` with event rates
`cloneRate b d` and successors `cloneSucc`: each step is a random jump map with independent
coordinates distributed as the next event from each state, and an independent exponential clock
of rate `1`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1) and
Appendix A.1 (the Markov process started from one type-`(k + 1)` cell). -/
def cloneInputMeasure (b d : ℝ≥0) : Measure (ℕ → (ℕ → ℕ) × ℝ) :=
  JumpHold.inputMeasure (EventJumpHold.jumpPMF (cloneRate b d) cloneSucc (cloneRate_nonneg b d))

/-- **Size of a clone of the first growing type.** `cloneSize b d ω s` is the number of cells at
age `s ≥ 0` of a clone founded by one cell, in the linear birth–death process with division rate
`b` and death rate `d` per cell, built from the steps `ω` (of law `cloneInputMeasure b d`) by the
jump-chain/holding-time construction. When `b + d > 0`, from `m ≥ 1` cells the clone waits an
exponential time of rate `(b + d) m` and then gains a cell with probability `b / (b + d)` or
loses one otherwise, and `0` is absorbing. When `b = d = 0`, every state has total rate `0`, so
the construction uses the holding rate `1` and the point mass at the current state as jump law
(`EventJumpHold.holdRate`, `EventJumpHold.jumpPMF`): the clone keeps its one cell, almost surely.
It is the type-`(k + 1)` population of the process started from one type-`(k + 1)` cell (the
source's `N''_{k+1}`, Appendix A) when type-`(k + 1)` cells do not mutate further.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1),
Appendix A (the process `N''` started from one type-`(k + 1)` cell), Appendix A.1 and A.1.1. -/
def cloneSize (b d : ℝ≥0) (ω : ℕ → (ℕ → ℕ) × ℝ) (s : ℝ) : ℕ :=
  JumpHold.path (EventJumpHold.holdRate (cloneRate b d)) 1 ω s

/-- **Size of the first growing type in a lineage.** `N^{*′}_{k+1}(t)` for the lineage of
founder `n`: `0` before the arrival time `τ'_{k+1}` of type `k + 1`, and `Z n ω (t - τ'_{k+1})`
afterwards, where `Z n ω s` is the size at age `s` of the type-`(k + 1)` clone of that lineage.
For the clone of the approximating process, in which type-`(k + 1)` cells do not mutate
further, `Z n ω = cloneSize b d (ω' n)` with independent driving steps `ω' n`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
`N'_{k+i}(t) = N''_{k+i}(t - τ'_{k+1})` and Lemma 1. -/
def firstGrowingCount {N : ℕ} (W : Fin N → ℕ → Ω → ℝ) (k : ℕ) (Z : Fin N → Ω → ℝ → ℕ)
    (n : Fin N) (t : ℝ) (ω : Ω) : ℕ :=
  if arrivalTime W n (k + 1) ω ≤ t then Z n ω (t - arrivalTime W n (k + 1) ω) else 0

/-- **Limit of the first growing type** (Zhang–Bozic Lemma 1, limit). Let `r = λ_{k+1}` and
suppose that, for almost every outcome, the clone of lineage `n` satisfies
`e^{-λ_{k+1} s} Z(s) → V` as its age `s → ∞`. Then almost surely

$$\lim_{t \to \infty} e^{-\lambda_{k+1} t} N^{*\prime}_{k+1}(t) = X_{k+1}
:= V e^{-\lambda_{k+1} \tau'_{k+1}},$$

where `N^{*′}_{k+1} = firstGrowingCount W k Z n` is the clone shifted by the arrival time
`τ'_{k+1}` of type `k + 1`. For the linear birth–death clone `cloneSize b d` with `d < b`, the
hypothesis is
`WantedExt.Biology.CancerGenomics.MultistageNeutralOccupancyWanted.ae_tendsto_cloneSize`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Lemma 1. -/
theorem ae_tendsto_firstGrowingCount {P : Measure Ω} {N : ℕ} {W : Fin N → ℕ → Ω → ℝ} {k : ℕ}
    {Z : Fin N → Ω → ℝ → ℕ} {n : Fin N} {V : Ω → ℝ} {r : ℝ}
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun s ↦ exp (-(r * s)) * (Z n ω s : ℝ)) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ exp (-(r * t)) * (firstGrowingCount W k Z n t ω : ℝ)) atTop
      (𝓝 (V ω * exp (-(r * arrivalTime W n (k + 1) ω)))) := by
  filter_upwards [hZ] with ω hω
  set τ := arrivalTime W n (k + 1) ω with hτ
  have h1 : Tendsto (fun t : ℝ ↦ t - τ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-τ) tendsto_id
  have h2 := (hω.comp h1).const_mul (exp (-(r * τ)))
  rw [mul_comm]
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop τ] with t ht
  simp only [Function.comp_apply, firstGrowingCount, ← hτ, ite_eq_left ht, ← mul_assoc, ← exp_add]
  congr 2
  ring

end

end

end Domains.Biology.CancerGenomics.MultistageNeutralOccupancy
