/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.GreensFunctionRatios
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.MarkovChainFinitePaths

/-!
# Reverse-time proposal for the source of a network SIS epidemic

The SIS epidemic on a finite network is observed when its infected set first reaches size `M`,
before the infection dies out. This module defines the embedded jump chain, the observation, a
reverse-time proposal chain built from a frozen-neighbor approximation, and the importance weights
of its completed paths. It proves that the weights are unbiased for the joint mass of the first
infected vertex and the observation, so that normalizing their expectations gives the source
posterior.

## Main definitions

* `WantedExt.Biology.ReverseTimeSISSourceWanted.sisRate`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.sisJump`: jump rates of the epidemic, with
  immigration from the empty state, and the transition probabilities of its jump chain.
* `WantedExt.Biology.ReverseTimeSISSourceWanted.observationEvent`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.sourcePosterior`: the first size-`M` observation
  and the law of the first infected vertex given it.
* `WantedExt.Biology.ReverseTimeSISSourceWanted.labelMass`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.approximateRatio`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.proposalScore`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.proposalProbability`: the frozen-neighbor
  approximation and the reverse-time proposal it gives.
* `WantedExt.Biology.ReverseTimeSISSourceWanted.reversePathWeight`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.sourceWeight`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.sourceLikelihoodEstimate`: importance weights of
  reverse paths and the likelihood estimate they give.
* `WantedExt.Biology.ReverseTimeSISSourceWanted.gridGraph`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.gridInfectedIndicator`,
  `WantedExt.Biology.ReverseTimeSISSourceWanted.gridCentroidWeight`: the rectangular grid and the
  source's bias weight on it.

## Main results

* `WantedExt.Biology.ReverseTimeSISSourceWanted.reverseTimeSISSourceProposal`: the proposal is a
  Markov kernel that covers every admissible forward edge, the source likelihood estimates are
  unbiased, and the normalized expected weights are the source posterior.

## Proof

The law of the first `n + 1` states of a canonical chain on a finite state space is a product of
transition probabilities, so the integral of a function of those states is a finite sum over
histories. Split the observation by the time `n` at which it occurs, and the weight by the length
`n` of the reverse path. Reversing histories matches the two finite sums term by term: along a
completed reverse path each proposal probability cancels against its importance factor, because
the proposal is positive wherever the forward transition from a state below size `M` is.
Conversely, a forward path of positive probability from `∅` changes size by at most one at each
step, so if it avoids size `M` it stays below `M` and its reversal is a completed reverse path.
The first jump from `∅` infects exactly one vertex, so the joint masses over all sources add up
to the mass of the observation.

## References

* J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for stopped Markov
  processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016), Sections 2–3 and
  4.3, https://doi.org/10.48550/arXiv.1603.02834; Statistics and Computing 28 (2018), 131–144,
  https://doi.org/10.1007/s11222-017-9722-1.
-/

@[expose] public section

namespace WantedExt.Biology.ReverseTimeSISSourceWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction
open WantedExt.Biology.GreensFunctionRatiosWanted
open scoped ENNReal

open Classical in
/-- SIS rates, including total immigration rate `γ` at the empty configuration. -/
noncomputable def sisRate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α β γ : ℝ) (J K : Finset V) : ℝ :=
  ∑ v : V,
    ((if v ∈ J ∧ K = J.erase v then β else 0) +
    (if v ∉ J ∧ K = insert v J then
      if J = ∅ then γ / Fintype.card V else α * (J.filter (G.Adj v)).card
    else 0))

/-- Transition probabilities of the embedded jump chain. -/
noncomputable def sisJump {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α β γ : ℝ) (J K : Finset V) : ℝ :=
  sisRate G α β γ J K / ∑ L : Finset V, sisRate G α β γ J L

/-- The recorded set must be the first configuration of size `M`, before a positive-time
return to the empty configuration. -/
def observationEvent {V : Type*} [DecidableEq V] (M : ℕ) (R : Finset V) :
    Set (ℕ → Finset V) :=
  {ω | ∃ n : ℕ, hittingAfter (fun k ω => ω k) {J | J.card = M} 1 ω = n ∧
    (n : WithTop ℕ) < hittingAfter (fun k ω => ω k) {∅} 1 ω ∧ ω n = R}

/-- The posterior mass of source `v`; `X₁` is a singleton configuration. -/
noncomputable def sourcePosterior {V : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (ρ : Measure (ℕ → Finset V))
    (M : ℕ) (R : Finset V) (v : V) : ℝ≥0∞ :=
  cond ρ (observationEvent M R) {ω | ω 1 = {v}}

open Classical in
/-- Normalized frozen-neighbor approximation. The common factor `1 / (a + β)` in the
unnormalized masses cancels, where `a = α |Nᵛ_J| + ε`. -/
noncomputable def labelMass {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (α β ε : ℝ) (w : Finset V → V → ℝ) (rest : Finset V) (v : V) (infected : Bool) : ℝ :=
  let a := α * (rest.filter (G.Adj v)).card + ε
  if infected then a * w rest v / (a * w rest v + β)
  else β / (a * w rest v + β)

open Classical in
/-- The approximate ratio for a one-vertex change; both masses use the same frozen rest. -/
noncomputable def approximateRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α β ε : ℝ) (w : Finset V → V → ℝ) (J K : Finset V) : ℝ :=
  ∑ v : V, if J.erase v = K.erase v ∧ (v ∈ J) ≠ (v ∈ K) then
    labelMass G α β ε w (J.erase v) v (decide (v ∈ K)) /
      labelMass G α β ε w (J.erase v) v (decide (v ∈ J)) else 0

open Classical in
/-- Nagasawa's reverse score is the forward mass `P K {J}` times the Green ratio
`G(K) / G(J)`, with `G` given by the imported `stoppedGreen`. Replace that ratio by
`approximateRatio` and exclude predecessors that would be earlier size-`M` observations. -/
noncomputable def proposalScore {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] (P : Kernel (Finset V) (Finset V))
    (G : SimpleGraph V) (α β ε : ℝ) (w : Finset V → V → ℝ) (M : ℕ)
    (J K : Finset V) : ℝ :=
  if J ≠ ∅ ∧ K.card < M then
    approximateRatio G α β ε w J K * (P K {J}).toReal else 0

/-- Row normalization, with absorption when there is no admissible predecessor. -/
noncomputable def proposalProbability {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] (P : Kernel (Finset V) (Finset V))
    (G : SimpleGraph V) (α β ε : ℝ) (w : Finset V → V → ℝ) (M : ℕ)
    (J K : Finset V) : ℝ :=
  let c := ∑ L : Finset V, proposalScore P G α β ε w M J L
  if c = 0 then if K = J then 1 else 0
  else proposalScore P G α β ε w M J K / c

open Classical in
/-- Weight of a completed reverse path. Each factor corrects the normalized proposal to
its forward transition probability. Nonterminating paths contribute zero. -/
noncomputable def reversePathWeight {V : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))
    (M : ℕ) (R : Finset V) (n : ℕ) (ω : ℕ → Finset V) : ℝ≥0∞ :=
  if 0 < n ∧ ω 0 = R ∧ ω n = ∅ ∧
      (∀ k : ℕ, 0 < k → k < n → ω k ≠ ∅ ∧ (ω k).card < M) then
    ∏ k ∈ Finset.range n, P (ω (k + 1)) {ω k} / Q (ω k) {ω (k + 1)}
  else 0

open Classical in
/-- The penultimate reverse configuration identifies the first forward infected vertex. -/
noncomputable def sourceWeight {V : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))
    (M : ℕ) (R : Finset V) (v : V) (ω : ℕ → Finset V) : ℝ≥0∞ :=
  ∑' n : ℕ, if ω (n - 1) = {v} then reversePathWeight P Q M R n ω else 0

/-- Sequential importance particles, with resampling disabled. Multiplication by `|V|`
converts the joint source-and-observation mass to likelihood under the uniform source prior. -/
noncomputable def sourceLikelihoodEstimate {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))
    (M : ℕ) (R : Finset V) (N : ℕ) (particles : Fin N → ℕ → Finset V) (v : V) : ℝ≥0∞ :=
  (Fintype.card V : ℝ≥0∞) / N * ∑ i : Fin N, sourceWeight P Q M R v (particles i)

/-- The rectangular grid, with coordinates increasing upward and to the right. -/
def gridGraph (r c : ℕ) : SimpleGraph (Fin r × Fin c) :=
  (SimpleGraph.pathGraph r).boxProd (SimpleGraph.pathGraph c)

/-- Indicator of infection at integer coordinates; coordinates outside the grid give zero. -/
def gridInfectedIndicator {r c : ℕ} (J : Finset (Fin r × Fin c)) (x y : ℤ) : ℤ :=
  if ∃ u ∈ J, (u.1.val : ℤ) = x ∧ (u.2.val : ℤ) = y then 1 else 0

/-- The source's grid weight with the other labels frozen in `J`.
The signs of `sum - card * coordinate` are the signs of mean coordinate minus candidate
coordinate when `J` is nonempty. Up and right increase the respective coordinates.
The exponent is `-(up - down) * d_vert - (right - left) * d_horiz`, using integer
neighbor indicators and signs. Missing neighbors contribute zero; the empty set gives weight one. -/
noncomputable def gridCentroidWeight {r c : ℕ}
    (J : Finset (Fin r × Fin c)) (v : Fin r × Fin c) : ℝ :=
  let up := gridInfectedIndicator J ((v.1.val : ℤ) + 1) v.2.val
  let down := gridInfectedIndicator J ((v.1.val : ℤ) - 1) v.2.val
  let right := gridInfectedIndicator J v.1.val ((v.2.val : ℤ) + 1)
  let left := gridInfectedIndicator J v.1.val ((v.2.val : ℤ) - 1)
  let d_vert := Int.sign ((∑ u ∈ J, (u.1.val : ℤ)) - (J.card : ℤ) * v.1.val)
  let d_horiz := Int.sign ((∑ u ∈ J, (u.2.val : ℤ)) - (J.card : ℤ) * v.2.val)
  (2 : ℝ) ^ (-(up - down) * d_vert - (right - left) * d_horiz)

/-! ### Finite path sums for a canonical chain -/

section PathSums

open MathlibExt.Probability.MarkovChainFinitePaths

variable {S : Type*}

/-- The path that repeats the finite history `x` periodically; only times `0, …, n` matter. -/
private def periodicPath (n : ℕ) (x : Hist S n) : ℕ → S := fun k => x (Fin.ofNat (n + 1) k)

private lemma periodicPath_of_le {n : ℕ} (x : Hist S n) {k : ℕ} (hk : k ≤ n) :
    periodicPath n x k = x ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp only [periodicPath]
  congr 1
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]

private lemma periodicPath_rev {n : ℕ} (x : Hist S n) {k : ℕ} (hk : k ≤ n) :
    periodicPath n (fun i => x i.rev) k = periodicPath n x (n - k) := by
  rw [periodicPath_of_le _ hk, periodicPath_of_le _ (Nat.sub_le n k)]
  congr 1
  ext
  simp [Fin.rev]

variable [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ]

private lemma map_history_singleton (n : ℕ) (x : Hist S n) :
    (markovChainMeasure κ μ).map (history n) {x} =
      μ {x 0} * ∏ i : Fin n, κ (x i.castSucc) {x i.succ} := by
  induction n with
  | zero =>
    have h : history (Y := S) 0 ⁻¹' {x} = (fun ω : ℕ → S => ω 0) ⁻¹' {x 0} := by
      ext ω
      simp [history, funext_iff, Fin.forall_fin_one]
    rw [Measure.map_apply (meas_history 0) (measurableSet_singleton x), h,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      markovChainMeasure_initial_distribution, Fin.prod_univ_zero, mul_one]
  | succ n ih =>
    let y : Hist S n := fun i => x i.castSucc
    let pair := fun ω : ℕ → S => (history n ω, ω (n + 1))
    have hpair : Measurable pair := (meas_history n).prodMk (measurable_pi_apply _)
    have h : history (Y := S) (n + 1) ⁻¹' {x} = pair ⁻¹' ({y} ×ˢ {x (Fin.last (n + 1))}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, pair, history, y,
        funext_iff]
      exact Fin.forall_fin_succ'
    rw [Measure.map_apply (meas_history _) (measurableSet_singleton x), h,
      ← Measure.map_apply hpair ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      joint_eq κ μ n, Measure.compProd_apply_prod (measurableSet_singleton _)
      (measurableSet_singleton _), lintegral_singleton, ih y, Kernel.comap_apply,
      Fin.prod_univ_castSucc, mul_comm, mul_assoc]
    rfl

private lemma measurable_of_dependsOn [Finite S] {β : Type*} [MeasurableSpace β] {n : ℕ}
    {f : (ℕ → S) → β} (hf : DependsOn f (Set.Iic n)) : Measurable f := by
  have h : f = (fun x => f (periodicPath n x)) ∘ history n :=
    funext fun ω => hf fun k hk => (periodicPath_of_le (history n ω) hk).symm
  rw [h]
  exact Measurable.of_discrete.comp (meas_history n)

private lemma lintegral_eq_sum_paths [Fintype S] {n : ℕ} {f : (ℕ → S) → ℝ≥0∞}
    (hf : DependsOn f (Set.Iic n)) :
    ∫⁻ ω, f ω ∂markovChainMeasure κ μ =
      ∑ x : Hist S n, f (periodicPath n x) * (μ {periodicPath n x 0} *
        ∏ k ∈ Finset.range n, κ (periodicPath n x k) {periodicPath n x (k + 1)}) := by
  have h (ω : ℕ → S) : f ω = f (periodicPath n (history n ω)) :=
    hf fun k hk => (periodicPath_of_le (history n ω) hk).symm
  calc
    _ = ∫⁻ ω, f (periodicPath n (history n ω)) ∂markovChainMeasure κ μ := lintegral_congr h
    _ = ∫⁻ x, f (periodicPath n x) ∂(markovChainMeasure κ μ).map (history n) :=
      (lintegral_map (f := fun x => f (periodicPath n x)) Measurable.of_discrete
        (meas_history n)).symm
    _ = _ := by
      rw [lintegral_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_history_singleton, Finset.prod_range]
      refine congrArg (f (periodicPath n x) * ·) (congrArg₂ (· * ·) rfl ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [periodicPath_of_le x i.isLt.le, periodicPath_of_le x (Nat.succ_le_of_lt i.isLt)]
      rfl

end PathSums

/-! ### The SIS jump chain -/

section LabelMass

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {α β ε : ℝ}

private lemma labelMass_facts (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε) {w : Finset V → V → ℝ}
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v) (J : Finset V) (v : V) :
    0 < labelMass G α β ε w J v true ∧ 0 < labelMass G α β ε w J v false ∧
      labelMass G α β ε w J v true + labelMass G α β ε w J v false = 1 := by
  classical
  have ha : 0 < (α * (J.filter (G.Adj v)).card + ε) * w J v :=
    mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg hα (Nat.cast_nonneg _)) hε) (hw J v)
  have hs := add_pos ha hβ
  simp only [labelMass, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨div_pos ha hs, div_pos hβ hs, ?_⟩
  rw [← add_div, div_self hs.ne']

private lemma labelMass_pos (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε) {w : Finset V → V → ℝ}
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v) (J : Finset V) (v : V) (b : Bool) :
    0 < labelMass G α β ε w J v b := by
  have h := labelMass_facts (G := G) hα hβ hε hw J v
  cases b
  exacts [h.2.1, h.1]

private lemma approximateRatio_term_nonneg (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε)
    {w : Finset V → V → ℝ} (hw : ∀ (J : Finset V) (v : V), 0 < w J v) (J K : Finset V) (v : V)
    (p : Prop) [Decidable p] :
    0 ≤ if p then labelMass G α β ε w (J.erase v) v (decide (v ∈ K)) /
      labelMass G α β ε w (J.erase v) v (decide (v ∈ J)) else 0 := by
  split_ifs
  · exact (div_pos (labelMass_pos hα hβ hε hw _ _ _) (labelMass_pos hα hβ hε hw _ _ _)).le
  · exact le_rfl

end LabelMass

section Jumps

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {α β γ ε : ℝ}

/-- A jump of positive probability removes one infected vertex or adds a susceptible one. -/
private lemma exists_vertex_of_sisJump_ne_zero {J K : Finset V}
    (h : sisJump G α β γ J K ≠ 0) :
    ∃ v, (v ∈ J ∧ K = J.erase v) ∨ (v ∉ J ∧ K = insert v J) := by
  have hr : sisRate G α β γ J K ≠ 0 := fun h0 => h (by rw [sisJump, h0, zero_div])
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  refine ⟨v, ?_⟩
  by_contra hn
  rw [not_or] at hn
  rw [ite_eq_right hn.1, ite_eq_right hn.2, add_zero] at hv
  exact hv rfl

private lemma approximateRatio_nonneg (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε)
    {w : Finset V → V → ℝ} (hw : ∀ (J : Finset V) (v : V), 0 < w J v) (J K : Finset V) :
    0 ≤ approximateRatio G α β ε w J K :=
  Finset.sum_nonneg fun v _ => approximateRatio_term_nonneg hα hβ hε hw J K v _

private lemma approximateRatio_pos (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε)
    {w : Finset V → V → ℝ} (hw : ∀ (J : Finset V) (v : V), 0 < w J v) {J K : Finset V}
    (h : sisJump G α β γ K J ≠ 0) : 0 < approximateRatio G α β ε w J K := by
  classical
  obtain ⟨v, hv⟩ := exists_vertex_of_sisJump_ne_zero h
  have hc : J.erase v = K.erase v ∧ (v ∈ J) ≠ (v ∈ K) := by
    rcases hv with ⟨hK, rfl⟩ | ⟨hK, rfl⟩ <;> simp [hK]
  refine Finset.sum_pos' (fun u _ => approximateRatio_term_nonneg hα hβ hε hw J K u _)
    ⟨v, Finset.mem_univ v, ?_⟩
  rw [ite_eq_left hc]
  exact div_pos (labelMass_pos hα hβ hε hw _ _ _) (labelMass_pos hα hβ hε hw _ _ _)

variable [MeasurableSpace (Finset V)] {P : Kernel (Finset V) (Finset V)}

private lemma sisJump_ne_zero
    (hP : ∀ J K : Finset V, P J {K} = ENNReal.ofReal (sisJump G α β γ J K))
    {J K : Finset V} (h : P J {K} ≠ 0) : sisJump G α β γ J K ≠ 0 := fun h0 =>
  h (by rw [hP, h0, ENNReal.ofReal_zero])

/-- A forward path from `∅` that avoids size `M` before time `n` stays below size `M`. -/
private lemma card_lt_of_avoids
    (hP : ∀ J K : Finset V, P J {K} = ENNReal.ofReal (sisJump G α β γ J K))
    {M n : ℕ} (hM : 1 ≤ M) {u : ℕ → Finset V} (h0 : u 0 = ∅)
    (hstep : ∀ k < n, P (u k) {u (k + 1)} ≠ 0)
    (havoid : ∀ k, 0 < k → k < n → (u k).card ≠ M) :
    ∀ k < n, (u k).card < M := by
  intro k
  induction k with
  | zero => intro _; rwa [h0, Finset.card_empty]
  | succ k ih =>
    intro hk
    have hlt := ih (Nat.lt_of_succ_lt hk)
    have hne := havoid (k + 1) k.succ_pos hk
    obtain ⟨v, ⟨-, hv⟩ | ⟨-, hv⟩⟩ := exists_vertex_of_sisJump_ne_zero
      (sisJump_ne_zero hP (hstep k (Nat.lt_of_succ_lt hk)))
    · rw [hv]
      exact (Finset.card_erase_le).trans_lt hlt
    · have := Finset.card_insert_le v (u k)
      rw [← hv] at this
      omega

variable {w : Finset V → V → ℝ} {M : ℕ}

private lemma proposalScore_nonneg (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v) (J K : Finset V) :
    0 ≤ proposalScore P G α β ε w M J K := by
  rw [proposalScore]
  split_ifs
  · exact mul_nonneg (approximateRatio_nonneg hα hβ hε hw J K) ENNReal.toReal_nonneg
  · exact le_rfl

private lemma proposalProbability_nonneg (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v) (J K : Finset V) :
    0 ≤ proposalProbability P G α β ε w M J K := by
  simp only [proposalProbability]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (proposalScore_nonneg hα hβ hε hw J K)
      (Finset.sum_nonneg fun L _ => proposalScore_nonneg hα hβ hε hw J L)

private lemma sum_proposalProbability (J : Finset V) :
    ∑ K : Finset V, proposalProbability P G α β ε w M J K = 1 := by
  simp only [proposalProbability]
  split_ifs with h
  · simp
  · rw [← Finset.sum_div, div_self h]

private lemma proposalProbability_pos [IsMarkovKernel P] (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v)
    (hP : ∀ J K : Finset V, P J {K} = ENNReal.ofReal (sisJump G α β γ J K))
    {J K : Finset V} (hJ : J ≠ ∅) (hK : K.card < M) (h : P K {J} ≠ 0) :
    0 < proposalProbability P G α β ε w M J K := by
  have hs : 0 < proposalScore P G α β ε w M J K := by
    rw [proposalScore, ite_eq_left ⟨hJ, hK⟩]
    exact mul_pos (approximateRatio_pos hα hβ hε hw (sisJump_ne_zero hP h))
      (ENNReal.toReal_pos h (measure_ne_top _ _))
  have hc : 0 < ∑ L : Finset V, proposalScore P G α β ε w M J L :=
    Finset.sum_pos' (fun L _ => proposalScore_nonneg hα hβ hε hw J L) ⟨K, Finset.mem_univ K, hs⟩
  simp only [proposalProbability]
  rw [ite_eq_right hc.ne']
  exact div_pos hs hc

/-- A nonnegative row-stochastic array on a finite state space is a Markov kernel. -/
private lemma exists_markovKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (q : S → S → ℝ) (hq : ∀ a b, 0 ≤ q a b)
    (hsum : ∀ a, ∑ b, q a b = 1) :
    ∃ (Q : Kernel S S) (_ : IsMarkovKernel Q), ∀ a b, Q a {b} = ENNReal.ofReal (q a b) := by
  classical
  let Q : Kernel S S :=
    Kernel.ofFunOfCountable fun a => ∑ b, ENNReal.ofReal (q a b) • Measure.dirac b
  have hQ (a : S) : Q a = ∑ b, ENNReal.ofReal (q a b) • Measure.dirac b := rfl
  refine ⟨Q, ⟨fun a => ⟨?_⟩⟩, fun a b => ?_⟩
  · rw [hQ, sum_apply]
    simp [← ENNReal.ofReal_sum_of_nonneg fun b _ => hq a b, hsum]
  · rw [hQ, sum_apply]
    simp [Set.indicator_apply]

end Jumps

/-! ### Reversal of completed paths -/

section Reversal

variable {V : Type*}

/-- The path is at `R` at the positive time `n`, and avoids both size `M` and `∅` at the
earlier positive times. -/
private def ObservedAt (M : ℕ) (R : Finset V) (n : ℕ) (ω : ℕ → Finset V) : Prop :=
  0 < n ∧ ω n = R ∧ ∀ k, 0 < k → k < n → (ω k).card ≠ M ∧ ω k ≠ ∅

private lemma hittingAfter_eq_coe_iff {S : Type*} {s : Set S} {ω : ℕ → S} {n : ℕ} :
    hittingAfter (fun k (ω : ℕ → S) => ω k) s 1 ω = n ↔
      0 < n ∧ ω n ∈ s ∧ ∀ k, 0 < k → k < n → ω k ∉ s := by
  constructor
  · intro h
    obtain ⟨j, ⟨hj1, hjn⟩, hj⟩ := hittingAfter_le_iff.mp h.le
    have hk (k : ℕ) (hk : 0 < k) (hkn : k < n) : ω k ∉ s :=
      notMem_of_lt_hittingAfter (u := fun k (ω : ℕ → S) => ω k) (n := 1)
        (h ▸ WithTop.coe_lt_coe.mpr hkn) hk
    obtain rfl : j = n := hjn.eq_of_not_lt fun hlt => hk j hj1 hlt hj
    exact ⟨hj1, hj, hk⟩
  · rintro ⟨hn, hs, hk⟩
    refine le_antisymm (hittingAfter_le_of_mem hn hs) (le_of_not_gt fun hlt => ?_)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    obtain ⟨j, ⟨hj1, hjm⟩, hj⟩ := hittingAfter_le_iff.mp hm.symm.le
    rw [← hm] at hlt
    exact hk j hj1 (hjm.trans_lt (WithTop.coe_lt_coe.mp hlt)) hj

private lemma mem_observationEvent_iff [DecidableEq V] {M : ℕ} {R : Finset V}
    (hR : R.card = M) (hR0 : R ≠ ∅) (ω : ℕ → Finset V) :
    ω ∈ observationEvent M R ↔ ∃ n, ObservedAt M R n ω := by
  simp only [observationEvent, Set.mem_ofPred_eq, ObservedAt, hittingAfter_eq_coe_iff]
  refine exists_congr fun n => ⟨?_, ?_⟩
  · rintro ⟨⟨hn, -, hk⟩, hlt, hω⟩
    exact ⟨hn, hω, fun k hk0 hkn => ⟨hk k hk0 hkn,
      notMem_of_lt_hittingAfter (u := fun k (ω : ℕ → Finset V) => ω k) (n := 1)
        ((WithTop.coe_lt_coe.mpr hkn).trans hlt) hk0⟩⟩
  · rintro ⟨hn, hω, hk⟩
    refine ⟨⟨hn, by rw [hω]; exact hR, fun k hk0 hkn => (hk k hk0 hkn).1⟩, ?_, hω⟩
    refine lt_of_not_ge fun hle => ?_
    obtain ⟨j, ⟨hj1, hjn⟩, hj⟩ := hittingAfter_le_iff.mp hle
    rcases hjn.lt_or_eq with hlt | rfl
    · exact (hk j hj1 hlt).2 hj
    · exact hR0 (hω.symm.trans hj)

private lemma ObservedAt.unique {M : ℕ} {R : Finset V} (hR : R.card = M) {m n : ℕ}
    {ω : ℕ → Finset V} (hm : ObservedAt M R m ω) (hn : ObservedAt M R n ω) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (by rw [hm.2.1, hR]) (hn.2.2 m hm.1 h).1
  · exact h
  · exact absurd (by rw [hn.2.1, hR]) (hm.2.2 n hn.1 h).1

private lemma dependsOn_observedAt (M : ℕ) (R : Finset V) (n : ℕ) :
    DependsOn (ObservedAt M R n) (Set.Iic n) := by
  intro ω ω' h
  have h' (k : ℕ) (hk : k ≤ n) : ω k = ω' k := h k hk
  simp only [ObservedAt, eq_iff_iff, h' n le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => by rw [h' k hk.le]

private lemma dependsOn_observedAt_and (M : ℕ) (R : Finset V) (v : V) (n : ℕ) :
    DependsOn (fun ω => ObservedAt M R n ω ∧ ω 1 = {v}) (Set.Iic n) := by
  intro ω ω' h
  simp only [dependsOn_observedAt M R n h, eq_iff_iff]
  exact and_congr_right fun hn => by rw [h 1 (Set.mem_Iic.mpr hn.1)]

variable [DecidableEq V] [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))

open Classical in
private lemma dependsOn_weight (M : ℕ) (R : Finset V) (v : V) (n : ℕ) :
    DependsOn (fun ω => if ω (n - 1) = {v} then reversePathWeight P Q M R n ω else 0)
      (Set.Iic n) := by
  intro ω ω' h
  have h' (k : ℕ) (hk : k ≤ n) : ω k = ω' k := h k hk
  have hp : ∏ k ∈ Finset.range n, P (ω (k + 1)) {ω k} / Q (ω k) {ω (k + 1)} =
      ∏ k ∈ Finset.range n, P (ω' (k + 1)) {ω' k} / Q (ω' k) {ω' (k + 1)} :=
    Finset.prod_congr rfl fun k hk => by
      rw [h' k (Finset.mem_range.mp hk).le, h' (k + 1) (Finset.mem_range.mp hk)]
  have hc : (∀ k : ℕ, 0 < k → k < n → ω k ≠ ∅ ∧ (ω k).card < M) ↔
      ∀ k : ℕ, 0 < k → k < n → ω' k ≠ ∅ ∧ (ω' k).card < M :=
    forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => by rw [h' k hk.le]
  simp only [reversePathWeight, h' (n - 1) (Nat.sub_le n 1), h' 0 n.zero_le, h' n le_rfl, hp, hc]

open Classical in
/-- Weighted reverse path mass equals forward path mass, path by path. -/
private lemma weight_mul_eq [IsMarkovKernel Q] [MeasurableSingletonClass (Finset V)]
    {M n : ℕ} {R : Finset V} (hR0 : R ≠ ∅) (v : V)
    (hcover : ∀ J K : Finset V, J ≠ ∅ → K.card < M → P K {J} ≠ 0 → Q J {K} ≠ 0) (hM : 1 ≤ M)
    (hforward : ∀ u : ℕ → Finset V, u 0 = ∅ → (∀ k < n, P (u k) {u (k + 1)} ≠ 0) →
      (∀ k, 0 < k → k < n → (u k).card ≠ M) → ∀ k < n, (u k).card < M)
    (r u : ℕ → Finset V) (hru : ∀ k ≤ n, u k = r (n - k)) :
    (if r (n - 1) = {v} then reversePathWeight P Q M R n r else 0) *
        (Measure.dirac R {r 0} * ∏ k ∈ Finset.range n, Q (r k) {r (k + 1)}) =
      (if ObservedAt M R n u ∧ u 1 = {v} then 1 else 0) *
        (Measure.dirac ∅ {u 0} * ∏ k ∈ Finset.range n, P (u k) {u (k + 1)}) := by
  have hprod : ∏ k ∈ Finset.range n, P (u k) {u (k + 1)} =
      ∏ k ∈ Finset.range n, P (r (k + 1)) {r k} := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [hru _ (by omega), hru _ (by omega), show n - (n - 1 - k) = k + 1 by omega,
      show n - (n - 1 - k + 1) = k by omega]
  by_cases hgood : r (n - 1) = {v} ∧ 0 < n ∧ r 0 = R ∧ r n = ∅ ∧
      ∀ k : ℕ, 0 < k → k < n → r k ≠ ∅ ∧ (r k).card < M
  · obtain ⟨hv, hn, h0, hlast, hmid⟩ := hgood
    have hobs : ObservedAt M R n u ∧ u 1 = {v} := by
      refine ⟨⟨hn, by rw [hru n le_rfl, Nat.sub_self, h0], fun k hk hkn => ?_⟩,
        by rw [hru 1 hn, hv]⟩
      have := hmid (n - k) (by omega) (by omega)
      rw [hru k hkn.le]
      exact ⟨this.2.ne, this.1⟩
    have hu0 : u 0 = ∅ := by rw [hru 0 n.zero_le, Nat.sub_zero, hlast]
    rw [ite_eq_left hv, ite_eq_left hobs, reversePathWeight, ite_eq_left ⟨hn, h0, hlast, hmid⟩,
      h0, hu0, hprod, Measure.dirac_apply_of_mem (Set.mem_singleton R),
      Measure.dirac_apply_of_mem (Set.mem_singleton ∅), one_mul, one_mul, one_mul,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    refine ENNReal.div_mul_cancel' (fun hQ => ?_) fun htop => absurd htop (measure_ne_top _ _)
    by_contra hPk
    refine hcover (r k) (r (k + 1)) ?_ ?_ hPk hQ
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rwa [h0]
      · exact (hmid k hk0 hk).1
    · rcases (Nat.succ_le_of_lt hk).lt_or_eq with hlt | heq
      · exact (hmid (k + 1) k.succ_pos hlt).2
      · rw [← Nat.succ_eq_add_one, heq, hlast, Finset.card_empty]
        exact hM
  · have hleft : (if r (n - 1) = {v} then reversePathWeight P Q M R n r else 0) = 0 := by
      rw [reversePathWeight, ← ite_and]
      exact ite_eq_right hgood
    rw [hleft, zero_mul, eq_comm]
    by_contra hne
    obtain ⟨hobs, hv⟩ : ObservedAt M R n u ∧ u 1 = {v} := by
      by_contra h
      exact hne (by rw [ite_eq_right h, zero_mul])
    have hne' := right_ne_zero_of_mul hne
    have hu0 : u 0 = ∅ := by
      by_contra h
      exact left_ne_zero_of_mul hne' (by simp [Ne.symm h])
    have hstep : ∀ k < n, P (u k) {u (k + 1)} ≠ 0 := fun k hk =>
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne') k (Finset.mem_range.mpr hk)
    have hlt := hforward u hu0 hstep fun k hk hkn => (hobs.2.2 k hk hkn).1
    have hrev (k : ℕ) (hk : k ≤ n) : r k = u (n - k) := by
      rw [hru _ (Nat.sub_le n k), Nat.sub_sub_self hk]
    refine hgood ⟨by rw [← hru 1 hobs.1, hv], hobs.1, by rw [hrev 0 n.zero_le,
      Nat.sub_zero, hobs.2.1], by rw [hrev n le_rfl, Nat.sub_self, hu0], fun k hk hkn => ?_⟩
    rw [hrev k hkn.le]
    exact ⟨(hobs.2.2 (n - k) (by omega) (by omega)).2, hlt (n - k) (by omega)⟩

end Reversal

/-! ### Unbiasedness and the posterior -/

section Estimator

variable {V : Type*}

private lemma observationEvent_inter_eq [DecidableEq V] {M : ℕ} {R : Finset V} (hR : R.card = M)
    (hR0 : R ≠ ∅) (v : V) : observationEvent M R ∩ {ω | ω 1 = {v}} =
      ⋃ n, {ω | ObservedAt M R n ω ∧ ω 1 = {v}} := by
  ext ω
  rw [Set.mem_inter_iff, mem_observationEvent_iff hR hR0, Set.mem_iUnion]
  exact exists_and_right.symm

variable [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]

private lemma measurable_sourceWeight [Finite V] [DecidableEq V]
    (P Q : Kernel (Finset V) (Finset V)) (M : ℕ) (R : Finset V) (v : V) :
    Measurable (sourceWeight P Q M R v) :=
  Measurable.tsum fun n => measurable_of_dependsOn (dependsOn_weight P Q M R v n)

private lemma measurableSet_observedAt [Finite V] (M : ℕ) (R : Finset V) (v : V) (n : ℕ) :
    MeasurableSet {ω | ObservedAt M R n ω ∧ ω 1 = {v}} :=
  measurableSet_setOfPred.mpr (measurable_of_dependsOn (dependsOn_observedAt_and M R v n))

private lemma measurableSet_observationEvent [Finite V] [DecidableEq V] {M : ℕ}
    {R : Finset V} (hR : R.card = M) (hR0 : R ≠ ∅) : MeasurableSet (observationEvent M R) := by
  have h : observationEvent M R = ⋃ n, {ω | ObservedAt M R n ω} := by
    ext ω
    rw [mem_observationEvent_iff hR hR0, Set.mem_iUnion]
    rfl
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_setOfPred.mpr (measurable_of_dependsOn (dependsOn_observedAt M R n))

variable [DecidableEq V]

/-- The first jump from `∅` infects one vertex, so the sources partition the observation. -/
private lemma measure_observationEvent_eq_sum [Fintype V] {G : SimpleGraph V} {α β γ : ℝ}
    {P : Kernel (Finset V) (Finset V)} [IsMarkovKernel P]
    (hP : ∀ J K : Finset V, P J {K} = ENNReal.ofReal (sisJump G α β γ J K))
    {M : ℕ} {R : Finset V} (hR : R.card = M) (hR0 : R ≠ ∅) :
    markovChainMeasure P (Measure.dirac ∅) (observationEvent M R) =
      ∑ u : V, markovChainMeasure P (Measure.dirac ∅)
        (observationEvent M R ∩ {ω | ω 1 = {u}}) := by
  classical
  let f : (ℕ → Finset V) → ℝ≥0∞ := fun ω => if ∃ u : V, ω 1 = {u} then 0 else 1
  have hf : DependsOn f (Set.Iic 1) := fun ω ω' h => by
    simp only [f, h 1 (Set.mem_Iic.mpr le_rfl)]
  have hzero : ∫⁻ ω, f ω ∂markovChainMeasure P (Measure.dirac ∅) = 0 := by
    rw [lintegral_eq_sum_paths _ _ hf]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra hne
    have hx := right_ne_zero_of_mul hne
    have h0 : periodicPath 1 x 0 = ∅ := by
      by_contra h
      exact left_ne_zero_of_mul hx (by simp [Ne.symm h])
    have h1 := right_ne_zero_of_mul hx
    rw [Finset.prod_range_one, h0] at h1
    obtain ⟨u, ⟨hu, -⟩ | ⟨-, hu⟩⟩ := exists_vertex_of_sisJump_ne_zero (sisJump_ne_zero hP h1)
    · exact absurd hu (Finset.notMem_empty u)
    · exact left_ne_zero_of_mul hne (ite_eq_left ⟨u, by simpa using hu⟩)
  have hae : ∀ᵐ ω ∂markovChainMeasure P (Measure.dirac ∅), ∃ u : V, ω 1 = {u} := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_of_dependsOn hf)).mp hzero] with ω hω
    by_contra h
    simp [f, h] at hω
  have hset : observationEvent M R =ᵐ[markovChainMeasure P (Measure.dirac ∅)]
      ⋃ u : V, observationEvent M R ∩ {ω | ω 1 = {u}} := by
    filter_upwards [hae] with ω hω
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu⟩ := hω
      exact Set.mem_iUnion.mpr ⟨u, h, hu⟩
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp h
      exact hu.1
  have hdisj : Pairwise (Function.onFun Disjoint
      fun u : V => observationEvent M R ∩ {ω | ω 1 = {u}}) := fun u v huv =>
    Set.disjoint_left.mpr fun ω hu hv => huv (Finset.singleton_injective (hu.2.symm.trans hv.2))
  have hmeas (u : V) : MeasurableSet (observationEvent M R ∩ {ω | ω 1 = {u}}) :=
    (measurableSet_observationEvent hR hR0).inter
      (measurable_pi_apply 1 (measurableSet_singleton _))
  rw [measure_congr hset, measure_iUnion hdisj hmeas, tsum_fintype]

/-- The importance weight integrates to the joint mass of the source and the observation. -/
private lemma lintegral_sourceWeight [Finite V] {M : ℕ} (hM : 1 ≤ M) {R : Finset V}
    (hR : R.card = M) (hR0 : R ≠ ∅)
    (P Q : Kernel (Finset V) (Finset V)) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hcover : ∀ J K : Finset V, J ≠ ∅ → K.card < M → P K {J} ≠ 0 → Q J {K} ≠ 0)
    (hforward : ∀ (n : ℕ) (u : ℕ → Finset V), u 0 = ∅ → (∀ k < n, P (u k) {u (k + 1)} ≠ 0) →
      (∀ k, 0 < k → k < n → (u k).card ≠ M) → ∀ k < n, (u k).card < M) (v : V) :
    ∫⁻ ω, sourceWeight P Q M R v ω ∂markovChainMeasure Q (Measure.dirac R) =
      markovChainMeasure P (Measure.dirac ∅) (observationEvent M R ∩ {ω | ω 1 = {v}}) := by
  classical
  have := Fintype.ofFinite V
  have hdisj : Pairwise (Function.onFun Disjoint
      fun n => {ω | ObservedAt M R n ω ∧ ω 1 = {v}}) := fun m n hmn =>
    Set.disjoint_left.mpr fun ω hm hn => hmn (hm.1.unique hR hn.1)
  rw [observationEvent_inter_eq hR hR0, measure_iUnion hdisj (measurableSet_observedAt M R v)]
  simp only [sourceWeight]
  rw [lintegral_tsum fun n => (measurable_of_dependsOn (dependsOn_weight P Q M R v n)).aemeasurable]
  refine tsum_congr fun n => ?_
  have hind : DependsOn (fun ω => if ObservedAt M R n ω ∧ ω 1 = {v} then (1 : ℝ≥0∞) else 0)
      (Set.Iic n) := fun ω ω' h => by
    have := dependsOn_observedAt_and M R v n h
    simp only [this]
  rw [← lintegral_indicator_one (measurableSet_observedAt M R v n)]
  have hi : ({ω | ObservedAt M R n ω ∧ ω 1 = {v}}.indicator 1 : (ℕ → Finset V) → ℝ≥0∞) =
      fun ω => if ObservedAt M R n ω ∧ ω 1 = {v} then (1 : ℝ≥0∞) else 0 := by
    ext ω
    simp [Set.indicator_apply]
  rw [hi, lintegral_eq_sum_paths _ _ (dependsOn_weight P Q M R v n),
    lintegral_eq_sum_paths _ _ hind]
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)) _ _ fun x => ?_
  exact weight_mul_eq P Q hR0 v hcover hM (hforward n) _ _ fun k hk => periodicPath_rev x hk

end Estimator

-- Keep the binder names of the source statement: the proof does not need `hγ`, and nothing in the
-- statement refers to `hN`.
set_option linter.unusedVariables false in
/-- **Reverse-time SIS source proposal and likelihood estimator.** On a finite nonempty
network, normalize the SIS rates with recovery `β`, infection `α` per infected neighbor,
and total uniform immigration `γ` from the empty state. Observe the first size-`M` set `R`.
The source posterior conditions on that observation before the positive-time return to empty.
Assume positive observation probability, positive `β`, `γ`, `ε` and bias weights, and `α ≥ 0`.

The frozen-neighbor masses define an approximation, not the true conditional law. Replacing
the stopped Green ratio in Nagasawa's expression by `approximateRatio`, restricting predecessors
below `M`, and normalizing gives a Markov proposal covering every admissible forward edge.
The imported `greenRatio_eq_conditionalSamplingRatio` explains the coordinate substitution
only under its survival-conditioned, time-independent conditional-law hypothesis and positive
finite occupation and denominator hypotheses; none is asserted for this approximation.
Forward/proposal factors give sequential importance particles (the no-resampling instance of
SMC), unbiased source likelihood estimates and the indicated normalized posterior identity.
The ratio of sampled likelihoods estimates the posterior; unbiasedness is asserted for the
likelihood estimates, not their ratio.

On an `r × c` grid, take `G := gridGraph r c` and `w := gridCentroidWeight`.
Its directional neighbor indicators and signs give the source's powers-of-two weight.
Nonempty grids require `0 < r` and `0 < c`.
The source reports experiments on grids up to `100 × 100` whose likelihood maximizers
concentrate on one or two neighboring vertices near
the true source. This empirical report supplies no universal or quantified concentration theorem.

Source: J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for
stopped Markov processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016),
Sections 2–3 and 4.3, https://doi.org/10.48550/arXiv.1603.02834;
Statistics and Computing 28 (2018), 131–144, https://doi.org/10.1007/s11222-017-9722-1. -/
public theorem reverseTimeSISSourceProposal
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (G : SimpleGraph V) (α β γ ε : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε)
    (w : Finset V → V → ℝ)
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v)
    (M : ℕ) (hM : 1 ≤ M) (R : Finset V) (hR : R.card = M)
    (P : Kernel (Finset V) (Finset V)) [IsMarkovKernel P]
    (hP : ∀ J K : Finset V, P J {K} = ENNReal.ofReal (sisJump G α β γ J K))
    (μ : Measure (Finset V)) [IsProbabilityMeasure μ] (hμ : μ = Measure.dirac ∅)
    (hobs : 0 < markovChainMeasure P μ (observationEvent M R)) :
    (∀ (J : Finset V) (v : V),
      0 < labelMass G α β ε w J v true ∧ 0 < labelMass G α β ε w J v false ∧
      labelMass G α β ε w J v true + labelMass G α β ε w J v false = 1) ∧
    ∃ (Q : Kernel (Finset V) (Finset V)) (_ : IsMarkovKernel Q),
      (∀ J K : Finset V,
        Q J {K} = ENNReal.ofReal (proposalProbability P G α β ε w M J K)) ∧
      (∀ J K : Finset V, J ≠ ∅ → K.card < M → 0 < P K {J} → 0 < Q J {K}) ∧
      let ρ := markovChainMeasure P μ
      let σ := markovChainMeasure Q (Measure.dirac R)
      (∀ v : V, (∫⁻ ω, sourceWeight P Q M R v ω ∂σ) =
        ρ (observationEvent M R ∩ {ω | ω 1 = {v}})) ∧
      (∀ v : V, sourcePosterior ρ M R v =
        (∫⁻ ω, sourceWeight P Q M R v ω ∂σ) /
          ∑ u : V, ∫⁻ ω, sourceWeight P Q M R u ω ∂σ) ∧
      (∀ (N : ℕ) (hN : 0 < N) (v : V),
        (∫⁻ particles, sourceLikelihoodEstimate P Q M R N particles v
          ∂Measure.pi (fun _ : Fin N => σ)) =
        (Fintype.card V : ℝ≥0∞) * ρ (observationEvent M R ∩ {ω | ω 1 = {v}})) := by
  subst hμ
  have hR0 : R ≠ ∅ := by
    rintro rfl
    rw [Finset.card_empty] at hR
    omega
  have hpos (J K : Finset V) (hJ : J ≠ ∅) (hK : K.card < M) (h : P K {J} ≠ 0) :
      0 < ENNReal.ofReal (proposalProbability P G α β ε w M J K) :=
    ENNReal.ofReal_pos.mpr (proposalProbability_pos hα hβ hε hw hP hJ hK h)
  obtain ⟨Q, hQm, hQ⟩ := exists_markovKernel (proposalProbability P G α β ε w M)
    (proposalProbability_nonneg hα hβ hε hw) sum_proposalProbability
  refine ⟨labelMass_facts hα hβ hε hw, Q, hQm, hQ,
    fun J K hJ hK h => by rw [hQ]; exact hpos J K hJ hK h.ne', ?_⟩
  intro ρ σ
  have hmain (v : V) : ∫⁻ ω, sourceWeight P Q M R v ω ∂σ =
      ρ (observationEvent M R ∩ {ω | ω 1 = {v}}) :=
    lintegral_sourceWeight hM hR hR0 P Q
      (fun J K hJ hK h => by rw [hQ]; exact (hpos J K hJ hK h).ne')
      (fun _ _ h0 hstep havoid => card_lt_of_avoids hP hM h0 hstep havoid) v
  refine ⟨hmain, fun v => ?_, fun N hN v => ?_⟩
  · simp only [hmain]
    rw [sourcePosterior, cond_apply (measurableSet_observationEvent hR hR0), ENNReal.div_eq_inv_mul,
      measure_observationEvent_eq_sum hP hR hR0]
  · have hw := measurable_sourceWeight P Q M R v
    have heval (i : Fin N) : ∫⁻ particles, sourceWeight P Q M R v (particles i)
        ∂Measure.pi (fun _ : Fin N => σ) = ρ (observationEvent M R ∩ {ω | ω 1 = {v}}) := by
      rw [← hmain v]
      exact (measurePreserving_eval (fun _ : Fin N => σ) i).lintegral_comp hw
    simp only [sourceLikelihoodEstimate]
    have hw' (i : Fin N) :
        Measurable fun particles : Fin N → ℕ → Finset V => sourceWeight P Q M R v (particles i) :=
      hw.comp (measurable_pi_apply i)
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hw' i),
      lintegral_finsetSum _ fun i _ => hw' i]
    simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)]

end WantedExt.Biology.ReverseTimeSISSourceWanted
