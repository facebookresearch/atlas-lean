/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AncestralSelectionGraphLaw.Jump
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Construction of the ancestral selection graph stream

The inputs of the construction are independent random selectors `F j : ASGState → ASGChannel`,
with `F j s` distributed by the jump law in state `s`, and independent unit-rate exponential
clocks `E j`. The jump chain uses `F j` at its current state, and its holding times are the clocks
divided by the holding-time rate. The stream of event times and kinds has the product law of jump
probabilities and exponential holding times on every finite prefix.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.AncestralSelectionGraph

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

instance instMeasurableSpaceASGState : MeasurableSpace ASGState := ⊤

scoped instance instIsProbabilityMeasureExpMeasureOne : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure one_pos

/-- **Selectors of the ancestral selection graph.** A selector assigns an event kind to every
state of the ancestral selection graph; the construction draws one selector for each event.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
abbrev ASGSelector := ASGState → ASGChannel

/-- **Law of a selector.** For scaled selection coefficient `σ`, scaled mutation rate `ϑ` and
mutation probabilities `ν` with `ν 0 + ν 1 = 1`, the law of a random selector `f` under which the
kinds `f s`, for the states `s`, are independent and `f s` has the jump law of the ancestral
selection graph in state `s` (`asgJumpPMF`).

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgSelectorMeasure (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) :
    Measure ASGSelector :=
  Measure.infinitePi fun s => (asgJumpPMF σ ϑ ν hν s).toMeasure

/-- **Inputs of the construction.** A sequence of selectors `F j` and a sequence of real clocks
`E j`, indexed by the event number `j`.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
abbrev ASGInput := (ℕ → ASGSelector) × (ℕ → ℝ)

/-- **Law of the inputs.** The law on inputs `(F, E)` under which the selectors `F j` and the clocks
`E j` are all independent, each selector has the law `asgSelectorMeasure σ ϑ ν hν`, and each clock
is exponential with rate `1`.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgInputMeasure (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) :
    Measure ASGInput :=
  (Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ))

/-- **Jump chain of the ancestral selection graph.** For a sample of `n` lines and selectors `F`,
the states `s_0, s_1, …` with `s_0` the initial state of `n` lines and `s_{j+1}` the update of
`s_j` by the event kind `F j s_j`.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
def asgChainState (n : ℕ) (F : ℕ → ASGSelector) : ℕ → ASGState
  | 0 => asgInitial n
  | j + 1 => asgUpdate (asgChainState n F j) (F j (asgChainState n F j))

/-- **Kind of an event of the chain.** The kind of event `j` of the jump chain driven by the
selectors `F`: the kind `F j s_j` that selector `j` assigns to the state `s_j` before the event.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
def asgChainKind (n : ℕ) (F : ℕ → ASGSelector) (j : ℕ) : ASGChannel :=
  F j (asgChainState n F j)

/-- **Holding time before an event of the chain.** For an input `ω = (F, E)`, the holding time
before event `j`: the clock `E j` divided by the holding-time rate `asgStepRate σ ϑ s_j` of the
state `s_j` before the event, read as `0` when the clock is negative.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgChainHolding (σ ϑ : ℝ≥0) (n : ℕ) (ω : ASGInput) (j : ℕ) : ℝ≥0 :=
  (ω.2 j / (asgStepRate σ ϑ (asgChainState n ω.1 j) : ℝ)).toNNReal

/-- **Time of an event of the chain.** For an input `ω`, the time of event `j`: the sum of the
holding times before events `0, 1, …, j`.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgChainTime (σ ϑ : ℝ≥0) (n : ℕ) (ω : ASGInput) (j : ℕ) : ℝ≥0 :=
  ∑ i ∈ Finset.range (j + 1), asgChainHolding σ ϑ n ω i

/-- **Event stream of the chain.** For an input `ω`, the ancestral selection graph stream whose
entry `j` is the time and the kind of event `j` of the chain.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgChainStream (σ ϑ : ℝ≥0) (n : ℕ) (ω : ASGInput) : ASGStream :=
  fun j => (asgChainTime σ ϑ n ω j, asgChainKind n ω.1 j)

instance instIsProbabilityMeasureAsgSelectorMeasure (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)
    (hν : ν 0 + ν 1 = 1) : IsProbabilityMeasure (asgSelectorMeasure σ ϑ ν hν) := by
  unfold asgSelectorMeasure
  infer_instance

instance instIsProbabilityMeasureAsgInputMeasure (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)
    (hν : ν 0 + ν 1 = 1) : IsProbabilityMeasure (asgInputMeasure σ ϑ ν hν) := by
  unfold asgInputMeasure
  infer_instance

/-- Evaluating a measurable family of maps at a measurable state is measurable. -/
private lemma measurable_apply_asgState {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ASGState} (hf : Measurable f) {g : α → ASGState → β} (hg : Measurable g) :
    Measurable fun a => g a (f a) := by
  have h : Measurable fun p : ASGState × α => g p.2 p.1 :=
    measurable_from_prod_countable_right fun s => (measurable_pi_apply s).comp hg
  exact h.comp (hf.prodMk measurable_id)

/-- **The states of the chain are measurable.** For every sample size `n` and event number `j`,
the state `s_j` of the jump chain is a measurable function of the selectors.

Source: derived here. -/
theorem measurable_asgChainState (n j : ℕ) :
    Measurable fun F : ℕ → ASGSelector => asgChainState n F j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hg : Measurable fun (F : ℕ → ASGSelector) (s : ASGState) => asgUpdate s (F j s) :=
      measurable_pi_iff.mpr fun s =>
        (measurable_from_top (f := asgUpdate s)).comp
          ((measurable_pi_apply s).comp (measurable_pi_apply j))
    exact measurable_apply_asgState ih hg

/-- **The kinds of the chain are measurable.** For every sample size `n` and event number `j`, the
kind of event `j` of the jump chain is a measurable function of the selectors.

Source: derived here. -/
theorem measurable_asgChainKind (n j : ℕ) :
    Measurable fun F : ℕ → ASGSelector => asgChainKind n F j :=
  measurable_apply_asgState (measurable_asgChainState n j) (measurable_pi_apply j)

/-- The holding time before each event of the chain is measurable. -/
private lemma measurable_asgChainHolding (σ ϑ : ℝ≥0) (n j : ℕ) :
    Measurable fun ω : ASGInput => asgChainHolding σ ϑ n ω j := by
  have hr : Measurable fun ω : ASGInput => (asgStepRate σ ϑ (asgChainState n ω.1 j) : ℝ) :=
    ((measurable_from_top (f := fun s => (asgStepRate σ ϑ s : ℝ))).comp
      (measurable_asgChainState n j)).comp measurable_fst
  exact (((measurable_pi_apply j).comp measurable_snd).div hr).real_toNNReal

/-- **The event stream of the chain is measurable.** For all `σ`, `ϑ` and `n`, the map sending an
input to the event stream of the chain is measurable.

Source: derived here. -/
theorem measurable_asgChainStream (σ ϑ : ℝ≥0) (n : ℕ) :
    Measurable (asgChainStream σ ϑ n) := by
  refine measurable_pi_iff.mpr fun j => ?_
  refine Measurable.prodMk ?_ ((measurable_asgChainKind n j).comp measurable_fst)
  exact Finset.measurable_sum _ fun i _ => measurable_asgChainHolding σ ϑ n i

/-- **Holding times of the chain's stream.** For every input `ω` and event number `j`, the holding
time before event `j` of the event stream of the chain, its first time for `j = 0` and the gap
since the previous time otherwise, is the chain's holding time before event `j`.

Source: derived here. -/
theorem asgHolding_asgChainStream (σ ϑ : ℝ≥0) (n : ℕ) (ω : ASGInput) (j : ℕ) :
    asgHolding (asgChainStream σ ϑ n ω) j = asgChainHolding σ ϑ n ω j := by
  cases j with
  | zero => simp [asgHolding, asgChainStream, asgChainTime]
  | succ j =>
    simp only [asgHolding, asgChainStream, asgChainTime]
    rw [Finset.sum_range_succ _ (j + 1), add_tsub_cancel_left]

/-- The holding time before each event of a stream is measurable. -/
private lemma measurable_asgHolding (i : ℕ) : Measurable fun g : ASGStream => asgHolding g i := by
  cases i with
  | zero => exact measurable_fst.comp (measurable_pi_apply 0)
  | succ i =>
    exact (measurable_fst.comp (measurable_pi_apply (i + 1))).sub
      (measurable_fst.comp (measurable_pi_apply i))

/-- **Prefix events are measurable.** For a length `m`, kinds `κ_0, …, κ_{m-1}` and bounds
`t_0, …, t_{m-1} ≥ 0`, the set of streams whose first `m` events have the kinds `κ_i` and whose
holding times before them are at most `t_i` is measurable.

Source: derived here. -/
theorem measurableSet_prefix (m : ℕ) (κ : Fin m → ASGChannel) (t : Fin m → ℝ≥0) :
    MeasurableSet {g : ASGStream | (∀ i : Fin m, (g i.val).2 = κ i) ∧
      ∀ i : Fin m, asgHolding g i.val ≤ t i} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_)
  · exact (measurable_snd.comp (measurable_pi_apply _)) (measurableSet_singleton (κ i))
  · exact measurableSet_le (measurable_asgHolding _) measurable_const

/-- The prefix state before event `j + 1` is the update of the prefix state before event `j` by
the kind of event `j`. -/
private lemma asgPrefixStateBefore_succ (n m : ℕ) (κ : Fin m → ASGChannel) (j : Fin m) :
    asgPrefixStateBefore n m κ j.succ =
      asgUpdate (asgPrefixStateBefore n m κ j.castSucc) (κ j) := by
  simp only [asgPrefixStateBefore, Fin.val_succ, Fin.val_castSucc]
  rw [List.take_add_one, List.foldl_append, List.getElem?_ofFn]
  simp [j.isLt]

/-- While the selectors follow the kind prefix, the chain follows the prefix states. -/
private lemma asgChainState_eq_prefix (n m : ℕ) (κ : Fin m → ASGChannel) (F : ℕ → ASGSelector)
    (j : ℕ) (hj : j ≤ m)
    (hF : ∀ i : Fin m, i.val < j → F i (asgPrefixStateBefore n m κ i.castSucc) = κ i) :
    asgChainState n F j = asgPrefixStateBefore n m κ ⟨j, Nat.lt_succ_of_le hj⟩ := by
  induction j with
  | zero => simp [asgChainState, asgPrefixStateBefore]
  | succ j ih =>
    have ih' := ih (by omega) fun i hi => hF i (by omega)
    have key := asgPrefixStateBefore_succ n m κ ⟨j, by omega⟩
    have hFj := hF ⟨j, by omega⟩ (by simp)
    simp only [Fin.castSucc_mk, Fin.succ_mk] at key hFj
    simp only [asgChainState]
    rw [ih', hFj, key]

/-- The preimage of a prefix event under the chain is a product of selector and clock events. -/
private lemma asgChainStream_preimage_prefix (σ ϑ : ℝ≥0) (n m : ℕ) (κ : Fin m → ASGChannel)
    (t : Fin m → ℝ≥0) :
    asgChainStream σ ϑ n ⁻¹'
        {g | (∀ i : Fin m, (g i.val).2 = κ i) ∧ ∀ i : Fin m, asgHolding g i.val ≤ t i} =
      {F : ℕ → ASGSelector | ∀ j : Fin m,
          F j ∈ {f : ASGSelector | f (asgPrefixStateBefore n m κ j.castSucc) = κ j}} ×ˢ
        {E : ℕ → ℝ | ∀ j : Fin m, E j ∈ Set.Iic
          ((asgStepRate σ ϑ (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ))} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, asgHolding_asgChainStream,
    Set.mem_Iic]
  have hstate : (∀ j : Fin m, ω.1 j (asgPrefixStateBefore n m κ j.castSucc) = κ j) →
      ∀ j : Fin m, asgChainState n ω.1 j = asgPrefixStateBefore n m κ j.castSucc :=
    fun h j => asgChainState_eq_prefix n m κ ω.1 j j.isLt.le fun i _ => h i
  have hkind : (∀ i : Fin m, (asgChainStream σ ϑ n ω i).2 = κ i) ↔
      ∀ j : Fin m, ω.1 j (asgPrefixStateBefore n m κ j.castSucc) = κ j := by
    constructor
    · intro h
      have hk : ∀ k ≤ m, ∀ i : Fin m, i.val < k →
          ω.1 i (asgPrefixStateBefore n m κ i.castSucc) = κ i := by
        intro k
        induction k with
        | zero => intro _ i hi; omega
        | succ k ih =>
          intro hk i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact ih (by omega) i hi
          · obtain ⟨i, hi'⟩ := i
            simp only at hi
            subst hi
            have hs := asgChainState_eq_prefix n m κ ω.1 i (by omega) (ih (by omega))
            have hi := h ⟨i, hi'⟩
            simp only [asgChainStream, asgChainKind] at hi
            rw [hs] at hi
            exact hi
      exact fun j => hk m le_rfl j j.isLt
    · intro h i
      simp only [asgChainStream, asgChainKind]
      rw [hstate h i]
      exact h i
  have hhold : (∀ j : Fin m, ω.1 j (asgPrefixStateBefore n m κ j.castSucc) = κ j) →
      ∀ j : Fin m, (asgChainHolding σ ϑ n ω j ≤ t j ↔
        ω.2 j ≤ (asgStepRate σ ϑ (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ)) := by
    intro h j
    have hr : (0 : ℝ) < asgStepRate σ ϑ (asgPrefixStateBefore n m κ j.castSucc) :=
      NNReal.coe_pos.mpr (asgStepRate_pos σ ϑ _)
    rw [asgChainHolding, hstate h j, Real.toNNReal_le_iff_le_coe, div_le_iff₀ hr, mul_comm]
  constructor
  · rintro ⟨hk, hh⟩
    have hF := hkind.mp hk
    exact ⟨hF, fun j => (hhold hF j).mp (hh j)⟩
  · rintro ⟨hF, hE⟩
    exact ⟨hkind.mpr hF, fun j => (hhold hF j).mpr (hE j)⟩

/-- The product of copies of a probability measure gives a finite-prefix event the product of
the measures of its factors. -/
private lemma infinitePi_const_fin {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {m : ℕ} (A : Fin m → Set X) (hA : ∀ j, MeasurableSet (A j)) :
    Measure.infinitePi (fun _ : ℕ => μ) {x | ∀ j : Fin m, x j ∈ A j} = ∏ j : Fin m, μ (A j) := by
  classical
  have hset : {x : ℕ → X | ∀ j : Fin m, x j ∈ A j} =
      Set.pi (Finset.range m : Set ℕ) (fun i => if h : i < m then A ⟨i, h⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro hx i hi
      rw [dite_eq_left hi]
      exact hx ⟨i, hi⟩
    · intro hx j
      have := hx j j.isLt
      rwa [dite_eq_left j.isLt] at this
  rw [hset, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  · intro i _
    split_ifs
    · exact hA _
    · exact MeasurableSet.univ

/-- **The selector law gives each state its jump law.** For every state `s` and kind `e`, the
probability under `asgSelectorMeasure σ ϑ ν hν` that a selector assigns `e` to `s` is the jump
probability `asgJumpProb σ ϑ ν s e`.

Source: derived here. -/
theorem asgSelectorMeasure_eval (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1)
    (s : ASGState) (e : ASGChannel) :
    asgSelectorMeasure σ ϑ ν hν {f | f s = e} = (asgJumpProb σ ϑ ν s e : ℝ≥0∞) := by
  have h := Measure.infinitePi_map_eval (fun s => (asgJumpPMF σ ϑ ν hν s).toMeasure) s
  rw [asgSelectorMeasure]
  change Measure.infinitePi _ ((fun f : ASGSelector => f s) ⁻¹' {e}) = _
  rw [← Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton e), h,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e), asgJumpPMF_apply]

/-- **The unit-rate exponential law of a half-line.** For `c ≥ 0`, the exponential law with rate
`1` gives the half-line `(-∞, c]` the mass `1 - e^{-c}`.

Source: derived here. -/
theorem expMeasure_one_Iic {c : ℝ} (hc : 0 ≤ c) :
    expMeasure 1 (Set.Iic c) = ENNReal.ofReal (1 - Real.exp (-c)) := by
  rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left hc, one_mul]

/-- **Prefix law of the chain's stream.** Let `σ, ϑ ≥ 0`, let `ν` be mutation probabilities with
`ν 0 + ν 1 = 1`, and let `n` be a sample size. For a length `m`, kinds `κ_0, …, κ_{m-1}` and bounds
`t_0, …, t_{m-1} ≥ 0`, let `s_j` be the state reached from the initial state of `n` lines by the
kinds `κ_0, …, κ_{j-1}`. Under the law of the inputs, the probability that the event stream of
the chain has the kinds `κ_j` for its first `m` events, with holding times before them at most
`t_j`, is

$$\prod_{j < m} p(s_j, \kappa_j) \cdot \prod_{j < m} \bigl(1 - e^{-q(s_j) t_j}\bigr),$$

where `p(s, e) = asgJumpProb σ ϑ ν s e` is the jump probability and `q(s) = asgStepRate σ ϑ s` the
holding-time rate.

Source: derived here, for the jump-chain and holding-time description of the ancestral selection
graph of E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
theorem asgInputMeasure_prefix (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (n m : ℕ)
    (κ : Fin m → ASGChannel) (t : Fin m → ℝ≥0) :
    asgInputMeasure σ ϑ ν hν (asgChainStream σ ϑ n ⁻¹'
        {g | (∀ i : Fin m, (g i.val).2 = κ i) ∧ ∀ i : Fin m, asgHolding g i.val ≤ t i}) =
      ENNReal.ofReal
        ((∏ j : Fin m, (asgJumpProb σ ϑ ν
          (asgPrefixStateBefore n m κ j.castSucc) (κ j) : ℝ)) *
          ∏ j : Fin m, (1 - Real.exp (-((asgStepRate σ ϑ
            (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ))))) := by
  have hnn : ∀ j : Fin m, 0 ≤ 1 - Real.exp (-((asgStepRate σ ϑ
      (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ))) := fun j =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [asgChainStream_preimage_prefix, asgInputMeasure, Measure.prod_prod,
    infinitePi_const_fin _
      (fun j => {f : ASGSelector | f (asgPrefixStateBefore n m κ j.castSucc) = κ j})
      fun _ => (measurable_pi_apply _) (measurableSet_singleton _),
    infinitePi_const_fin _ (fun j => Set.Iic
      ((asgStepRate σ ϑ (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ)))
      fun _ => measurableSet_Iic,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _),
    ENNReal.ofReal_prod_of_nonneg fun j _ => NNReal.coe_nonneg _,
    ENNReal.ofReal_prod_of_nonneg fun j _ => hnn j]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [asgSelectorMeasure_eval, ENNReal.ofReal_coe_nnreal]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [expMeasure_one_Iic (by positivity)]

/-- **Holding times of the chain are positive.** Under the law of the inputs, almost surely every
holding time of the chain is positive.

Source: derived here. -/
theorem ae_asgChainHolding_pos (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (n : ℕ) :
    ∀ᵐ ω ∂asgInputMeasure σ ϑ ν hν, ∀ j, 0 < asgChainHolding σ ϑ n ω j := by
  rw [ae_all_iff]
  intro j
  have hE : ∀ᵐ x ∂expMeasure (1 : ℝ), 0 < x := by
    have h0 : expMeasure (1 : ℝ) (Set.Iic 0) = 0 := by
      rw [expMeasure_one_Iic le_rfl]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    simpa using hx
  have hmp : MeasurePreserving (fun ω : ASGInput => ω.2 j) (asgInputMeasure σ ϑ ν hν)
      (expMeasure 1) :=
    (measurePreserving_eval_infinitePi _ j).comp measurePreserving_snd
  filter_upwards [hmp.quasiMeasurePreserving.ae hE] with ω hω
  rw [asgChainHolding, Real.toNNReal_pos]
  exact div_pos hω (NNReal.coe_pos.mpr (asgStepRate_pos σ ϑ _))

end Domains.Biology.PopulationGenetics.AncestralSelectionGraph
