/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ReverseTimeSISSource
import MathlibExt.Probability.CanonicalMarkovChain
import MathlibExt.Probability.MarkovChainFinitePaths
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the reverse-time proposal for the source of a network SIS epidemic

The epidemic runs on the `1 × 3` grid with vertices `left`, `middle` and `right`, all rates equal
to one, and the source's weight `gridCentroidWeight`. It is observed when two vertices are first
infected, and the observed set is `{left, middle}`. The masses of the three sources are then
`1 / 3 * 1 / 2`, `1 / 3 * 1 / 3` and `0`, so the likelihoods are `1 / 2`, `1 / 3` and `0` and the
posterior is `3 / 5`, `2 / 5` and `0`.

`WantedExt.Biology.ReverseTimeSISSourceWanted.reverseTimeSISSourceProposal` turns these values
into the expected likelihood estimates, for every positive number of particles, and into the
normalized expected weights. The other tests check that the proposal reaches both possible
predecessors of the observed set, and evaluate the frozen-neighbor masses at one vertex.
-/

namespace DomainsTest.Biology.ReverseTimeSISSource

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction MathlibExt.Probability.MarkovChainFinitePaths
open WantedExt.Biology.ReverseTimeSISSourceWanted
open scoped ENNReal

/-! ### The forward chain on the `1 × 3` grid -/

abbrev Site := Fin 1 × Fin 3

abbrev left : Site := (0, 0)
abbrev middle : Site := (0, 1)
abbrev right : Site := (0, 2)

noncomputable abbrev rate : Finset Site → Finset Site → ℝ := sisRate (gridGraph 1 3) 1 1 1

noncomputable abbrev jump : Finset Site → Finset Site → ℝ := sisJump (gridGraph 1 3) 1 1 1

lemma adj_iff (u v : Site) : (gridGraph 1 3).Adj u v ↔
    u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val := by
  simp [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Subsingleton.elim u.1 v.1]

open scoped Classical in
/-- The total rate out of a configuration, vertex by vertex. -/
lemma sum_rate (J : Finset Site) : ∑ K, rate J K = ∑ v : Site, if v ∈ J then 1 else
    if J = ∅ then 1 / 3 else ((J.filter ((gridGraph 1 3).Adj v)).card : ℝ) := by
  simp only [rate, sisRate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_add_distrib]
  by_cases hv : v ∈ J <;> simp [hv]

open scoped Classical in
/-- The rate of infecting one more vertex. -/
lemma rate_insert {J : Finset Site} {v : Site} (hv : v ∉ J) : rate J (insert v J) =
    if J = ∅ then 1 / 3 else ((J.filter ((gridGraph 1 3).Adj v)).card : ℝ) := by
  rw [rate, sisRate, Fintype.sum_eq_single v]
  · simp [hv]
  · intro u hu
    have h1 : ¬(u ∈ J ∧ insert v J = J.erase u) := fun h =>
      hv (Finset.mem_of_mem_erase (h.2 ▸ Finset.mem_insert_self v J))
    have h2 : ¬(u ∉ J ∧ insert v J = insert u J) := fun h =>
      (Finset.mem_insert.mp (h.2 ▸ Finset.mem_insert_self v J)).elim (fun h => hu h.symm) hv
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- A single infection either recovers or infects a second vertex. -/
lemma rate_singleton_eq_zero {v : Site} {K : Finset Site} (h0 : K ≠ ∅) (h2 : K.card ≠ 2) :
    rate {v} K = 0 := by
  classical
  refine Finset.sum_eq_zero fun u _ => ?_
  have h1 : ¬(u ∈ ({v} : Finset Site) ∧ K = ({v} : Finset Site).erase u) := by
    rintro ⟨hu, rfl⟩
    simp_all
  have h2 : ¬(u ∉ ({v} : Finset Site) ∧ K = insert u {v}) := by
    rintro ⟨hu, rfl⟩
    exact h2 (by rw [Finset.card_insert_of_notMem hu, Finset.card_singleton])
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

lemma rate_nonneg (J K : Finset Site) : 0 ≤ rate J K := by
  classical
  refine Finset.sum_nonneg fun v _ => ?_
  positivity

lemma sum_rate_pos (J : Finset Site) : 0 < ∑ K, rate J K := by
  classical
  rw [sum_rate]
  by_cases hJ : J = ∅
  · simp [hJ]
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    refine Finset.sum_pos' (fun u _ => ?_) ⟨v, Finset.mem_univ v, by simp [hv]⟩
    split_ifs <;> positivity

lemma sum_ofReal_jump (J : Finset Site) : ∑ K, ENNReal.ofReal (jump J K) = 1 := by
  have h (K : Finset Site) : 0 ≤ jump J K := div_nonneg (rate_nonneg J K) (sum_rate_pos J).le
  rw [← ENNReal.ofReal_sum_of_nonneg fun K _ => h K]
  simp only [jump, sisJump]
  rw [← Finset.sum_div, div_self (sum_rate_pos J).ne', ENNReal.ofReal_one]

/-- The forward jump chain. -/
noncomputable def forward : Kernel (Finset Site) (Finset Site) :=
  Kernel.ofFunOfCountable fun J =>
    (PMF.ofFintype (fun K => ENNReal.ofReal (jump J K)) (sum_ofReal_jump J)).toMeasure

instance : IsMarkovKernel forward := ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

lemma forward_apply (J K : Finset Site) : forward J {K} = ENNReal.ofReal (jump J K) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton K)

lemma jump_empty (v : Site) : jump ∅ {v} = 1 / 3 := by
  classical
  have h : rate ∅ {v} = 1 / 3 := by simpa using rate_insert (Finset.notMem_empty v)
  rw [jump, sisJump, ← rate, h, sum_rate]
  simp

lemma jump_left : jump {left} {left, middle} = 1 / 2 := by
  classical
  have h : rate {left} {left, middle} = 1 := by
    rw [Finset.pair_comm, rate_insert (by decide)]
    simp [Finset.filter_singleton, adj_iff]
  rw [jump, sisJump, ← rate, h, sum_rate]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.filter_singleton, adj_iff]
  norm_num

lemma jump_middle : jump {middle} {left, middle} = 1 / 3 := by
  classical
  have h : rate {middle} {left, middle} = 1 := by
    rw [rate_insert (by decide)]
    simp [Finset.filter_singleton, adj_iff]
  rw [jump, sisJump, ← rate, h, sum_rate]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.filter_singleton, adj_iff]
  norm_num

lemma jump_right : jump {right} {left, middle} = 0 := by
  classical
  have h : rate {right} {left, middle} = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have h1 : ¬(u ∈ ({right} : Finset Site) ∧
        ({left, middle} : Finset Site) = ({right} : Finset Site).erase u) := by
      decide +revert
    have h2 : ¬(u ∉ ({right} : Finset Site) ∧
        ({left, middle} : Finset Site) = insert u {right}) := by
      decide +revert
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [jump, sisJump, ← rate, h, zero_div]

/-! ### Mass of the observation -/

/-- The law of the forward chain from the empty configuration. -/
noncomputable abbrev law : Measure (ℕ → Finset Site) :=
  markovChainMeasure forward (Measure.dirac ∅)

lemma law_step (n : ℕ) (h : Hist (Finset Site) n) (K : Finset Site) :
    law (history n ⁻¹' {h} ∩ {ω | ω (n + 1) = K}) =
      forward (h (Fin.last n)) {K} * law (history n ⁻¹' {h}) := by
  have hpair : Measurable fun ω : ℕ → Finset Site => (history n ω, ω (n + 1)) :=
    (meas_history n).prodMk (measurable_pi_apply _)
  have hset : history n ⁻¹' {h} ∩ {ω | ω (n + 1) = K} =
      (fun ω : ℕ → Finset Site => (history n ω, ω (n + 1))) ⁻¹' ({h} ×ˢ {K}) := rfl
  rw [hset, ← Measure.map_apply hpair ((measurableSet_singleton h).prod
    (measurableSet_singleton K)), joint_eq, Measure.compProd_apply_prod
    (measurableSet_singleton h) (measurableSet_singleton K), lintegral_singleton,
    Measure.map_apply (meas_history n) (measurableSet_singleton h)]
  rfl

/-- The first two jumps of the forward chain. -/
lemma law_two_steps (J K : Finset Site) :
    law {ω | ω 1 = J ∧ ω 2 = K} = forward ∅ {J} * forward J {K} := by
  have h0 : ∀ᵐ ω ∂law, ω 0 = ∅ := ae_eval_zero_markovChainMeasure_dirac forward ∅
  have e0 : (history 0 ⁻¹' {fun _ => ∅} : Set (ℕ → Finset Site)) =ᵐ[law] Set.univ := by
    filter_upwards [h0] with ω hω
    simpa [history, funext_iff, Fin.forall_fin_one] using hω
  have e1 : (history 1 ⁻¹' {![∅, J]} : Set (ℕ → Finset Site)) =
      history 0 ⁻¹' {fun _ => ∅} ∩ {ω | ω (0 + 1) = J} := by
    ext ω
    simp [history, funext_iff, Fin.forall_fin_two]
  have e2 : ({ω | ω 1 = J ∧ ω 2 = K} : Set (ℕ → Finset Site)) =ᵐ[law]
      (history 1 ⁻¹' {![∅, J]} ∩ {ω | ω (1 + 1) = K} : Set (ℕ → Finset Site)) := by
    filter_upwards [h0] with ω hω
    simp [history, funext_iff, Fin.forall_fin_two, hω]
  rw [measure_congr e2, law_step, e1, law_step, measure_congr e0, measure_univ, mul_one, mul_comm]
  rfl

/-- After one infection, either two vertices are infected at time two or the epidemic is over. -/
lemma ae_second (v : Site) : ∀ᵐ ω ∂law, ω 1 = {v} → ω 2 = ∅ ∨ (ω 2).card = 2 := by
  have h (K : Finset Site) : ∀ᵐ ω ∂law, K ≠ ∅ → K.card ≠ 2 → ¬(ω 1 = {v} ∧ ω 2 = K) := by
    by_cases hK : K ≠ ∅ ∧ K.card ≠ 2
    · have hz : law {ω | ω 1 = {v} ∧ ω 2 = K} = 0 := by
        rw [law_two_steps, forward_apply {v}, jump, sisJump, ← rate,
          rate_singleton_eq_zero hK.1 hK.2, zero_div, ENNReal.ofReal_zero, mul_zero]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω _ _ using hω
    · exact Filter.Eventually.of_forall fun ω h0 h2 => absurd ⟨h0, h2⟩ hK
  filter_upwards [ae_all_iff.mpr h] with ω hω h1
  by_contra hn
  rw [not_or] at hn
  exact hω (ω 2) hn.1 hn.2 ⟨h1, rfl⟩

/-- The pair is observed at time two or not observed (it may still be visited later). -/
lemma law_observation (v : Site) :
    law (observationEvent 2 {left, middle} ∩ {ω | ω 1 = {v}}) =
      forward ∅ {{v}} * forward {v} {{left, middle}} := by
  rw [← law_two_steps]
  refine measure_congr ?_
  filter_upwards [ae_second v] with ω h2
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, hn, hlt, hω⟩, h1⟩
    have hle : (1 : WithTop ℕ) ≤ n := hn ▸ le_hittingAfter ω
    have hn1 : n ≠ 1 := by
      rintro rfl
      have := congrArg Finset.card (hω.symm.trans h1)
      rw [Finset.card_singleton] at this
      exact absurd this (by decide)
    have hn2 : 2 ≤ n := by
      have : 1 ≤ n := by exact_mod_cast hle
      omega
    refine ⟨h1, ?_⟩
    rcases h2 h1 with h | h
    · have := hlt.trans_le (hittingAfter_le_of_mem (i := 2) one_le_two h)
      exact absurd (WithTop.coe_lt_coe.mp this) (not_lt.mpr hn2)
    · have := hn ▸ hittingAfter_le_of_mem (u := fun k (ω : ℕ → Finset Site) => ω k)
        (s := {J | J.card = 2}) (i := 2) one_le_two h
      obtain rfl : n = 2 := le_antisymm (WithTop.coe_le_coe.mp this) hn2
      exact hω
  · rintro ⟨h1, hω⟩
    have hcard : (ω 2).card = 2 := by rw [hω]; decide
    refine ⟨⟨2, le_antisymm (hittingAfter_le_of_mem one_le_two hcard) ?_, ?_, hω⟩, h1⟩
    · refine le_of_not_gt fun hlt => ?_
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
      obtain ⟨j, ⟨hj1, hjm⟩, hj⟩ := hittingAfter_le_iff.mp hm.symm.le
      rw [← hm] at hlt
      have := WithTop.coe_lt_coe.mp hlt
      obtain rfl : j = 1 := by change m < 2 at this; omega
      simp [h1] at hj
    · refine lt_of_not_ge fun hle => ?_
      obtain ⟨j, ⟨hj1, hj2⟩, hj⟩ := hittingAfter_le_iff.mp hle
      interval_cases j
      · simp [h1] at hj
      · simp [hω] at hj

lemma law_left : law (observationEvent 2 {left, middle} ∩ {ω | ω 1 = {left}}) =
    ENNReal.ofReal (1 / 6) := by
  rw [law_observation, forward_apply, forward_apply, jump_empty, jump_left,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma law_middle : law (observationEvent 2 {left, middle} ∩ {ω | ω 1 = {middle}}) =
    ENNReal.ofReal (1 / 9) := by
  rw [law_observation, forward_apply, forward_apply, jump_empty, jump_middle,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma law_right : law (observationEvent 2 {left, middle} ∩ {ω | ω 1 = {right}}) = 0 := by
  rw [law_observation, forward_apply {right}, jump_right, ENNReal.ofReal_zero, mul_zero]

lemma observation_pos : 0 < law (observationEvent 2 {left, middle}) :=
  lt_of_lt_of_le (by rw [law_left]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    (measure_mono Set.inter_subset_left)

/-! ### The theorem on this instance -/

lemma gridCentroidWeight_pos (J : Finset Site) (v : Site) : 0 < gridCentroidWeight J v :=
  zpow_pos two_pos _

/-- The proposal can remove either vertex of the observed set, the expected likelihood estimates
are `1 / 2`, `1 / 3` and `0` for every positive number of particles, and the source posterior is
the vector of normalized expected weights, `3 / 5`, `2 / 5` and `0`. -/
example : ∃ (Q : Kernel (Finset Site) (Finset Site)) (_ : IsMarkovKernel Q),
    let σ := markovChainMeasure Q (Measure.dirac {left, middle})
    let likelihood (N : ℕ) (v : Site) := ∫⁻ particles,
      sourceLikelihoodEstimate forward Q 2 {left, middle} N particles v
        ∂Measure.pi fun _ : Fin N => σ
    let weight (v : Site) := ∫⁻ ω, sourceWeight forward Q 2 {left, middle} v ω ∂σ
    (0 < Q {left, middle} {{left}} ∧ 0 < Q {left, middle} {{middle}}) ∧
    (∀ N, 0 < N → likelihood N left = ENNReal.ofReal (1 / 2) ∧
      likelihood N middle = ENNReal.ofReal (1 / 3) ∧ likelihood N right = 0) ∧
    (∀ v, sourcePosterior law 2 {left, middle} v = weight v / ∑ u, weight u) ∧
    sourcePosterior law 2 {left, middle} left = ENNReal.ofReal (3 / 5) ∧
    sourcePosterior law 2 {left, middle} middle = ENNReal.ofReal (2 / 5) ∧
    sourcePosterior law 2 {left, middle} right = 0 := by
  obtain ⟨-, Q, hQ, -, hcover, hweight, hposterior, hlikelihood⟩ :=
    reverseTimeSISSourceProposal (gridGraph 1 3) 1 1 1 1 zero_le_one one_pos one_pos one_pos
      gridCentroidWeight gridCentroidWeight_pos 2 one_le_two {left, middle} (by decide)
      forward forward_apply (Measure.dirac ∅) rfl observation_pos
  refine ⟨Q, hQ, ⟨?_, ?_⟩, fun N hN => ⟨?_, ?_, ?_⟩, hposterior, ?_⟩
  · refine hcover _ _ (by decide) (by decide) ?_
    rw [forward_apply, jump_left]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · refine hcover _ _ (by decide) (by decide) ?_
    rw [forward_apply, jump_middle]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · refine (hlikelihood N hN left).trans ?_
    rw [law_left, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  · refine (hlikelihood N hN middle).trans ?_
    rw [law_middle, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  · refine (hlikelihood N hN right).trans ?_
    rw [law_right, mul_zero]
  · have hsum : ∑ u : Site, law (observationEvent 2 {left, middle} ∩ {ω | ω 1 = {u}}) =
        ENNReal.ofReal (5 / 18) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three, law_left, law_middle,
        law_right, add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    simp only [hposterior, hweight, hsum, law_left, law_middle, law_right, ENNReal.zero_div,
      and_true]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

/-- With `left` infected, the source's weight at `middle` is `1 / 2`. -/
lemma gridCentroidWeight_middle : gridCentroidWeight {left} middle = 1 / 2 := by
  have h (x y : ℤ) : gridInfectedIndicator {left} x y = if x = 0 ∧ y = 0 then 1 else 0 := by
    simp [gridInfectedIndicator, eq_comm]
  simp [gridCentroidWeight, h]

/-- With `left` infected, the frozen-neighbor masses at `middle` are both `1 / 2`: the infection
rate `1 + 1` times the weight `1 / 2` equals the recovery rate. The second value follows from the
first by the normalization in `reverseTimeSISSourceProposal`. -/
example : labelMass (gridGraph 1 3) 1 1 1 gridCentroidWeight {left} middle true = 1 / 2 ∧
    labelMass (gridGraph 1 3) 1 1 1 gridCentroidWeight {left} middle false = 1 / 2 := by
  have h : labelMass (gridGraph 1 3) 1 1 1 gridCentroidWeight {left} middle true = 1 / 2 := by
    classical
    simp only [labelMass, gridCentroidWeight_middle]
    simp [Finset.filter_singleton, adj_iff]
    norm_num
  have hsum := ((reverseTimeSISSourceProposal (gridGraph 1 3) 1 1 1 1 zero_le_one one_pos one_pos
    one_pos gridCentroidWeight gridCentroidWeight_pos 2 one_le_two {left, middle} (by decide)
    forward forward_apply (Measure.dirac ∅) rfl observation_pos).1 {left} middle).2.2
  exact ⟨h, by linarith⟩

end DomainsTest.Biology.ReverseTimeSISSource
