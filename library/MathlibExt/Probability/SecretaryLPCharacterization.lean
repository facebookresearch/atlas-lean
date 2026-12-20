/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SecretaryLP
public import Mathlib.Analysis.SpecialFunctions.Exp

import MathlibExt.Probability.OptimalStopping.SecretaryModel
import all MathlibExt.Probability.OptimalStopping.SecretaryOptimality

/-!
# Linear-programming characterization of the classical secretary problem

For `n` candidates arriving in uniformly random order with no advice, the optimal win
probability equals the value of the Buchbinder--Jain--Singh linear program, is attained by a
threshold rule, and tends to `1/e` as `n → ∞`.

## Proof outline

Write `r₁ = optimalThreshold n` and `P = winProb n r₁` for the optimal threshold of the classical
secretary problem and the win probability of its threshold rule
(`MathlibExt.Probability.OptimalStopping.Secretary`).

* **The value of the linear program is `P`.** The backward induction of
  `MathlibExt.Probability.OptimalStopping.SecretaryOptimality` bounds the objective of every
  feasible point by `P`. The point that is zero before `r₁` and meets its bound from `r₁` on is
  feasible, and its objective is `P`.
* **The threshold rule with cutoff `r₁` wins with probability `P`.** Its decision to hire at time
  `i` depends only on the relative order of the first `i + 1` arrivals, so it is admissible, and
  its win event is the set of arrival orders counted by
  `MathlibExt.Probability.Secretary.card_thresholdRule_wins_div_factorial`.
* **No admissible rule wins with probability above `P`.** Fix the seed. Hiring the last candidate
  whenever the rule hires nobody gives a rule based on relative ranks that wins at least as
  often, so `MathlibExt.Probability.Secretary.card_rankRule_wins_div_factorial_le` bounds the
  win probability for that seed by `P`; integrating over the seed gives the bound.
* **The limit.** `P → 1/e` is `MathlibExt.Probability.Secretary.tendsto_winProb_optimalThreshold`.
-/

namespace MathlibExt.Probability.SecretaryLP

open MathlibExt.Probability.SecretaryWithAdvice
open MeasureTheory Filter Topology
open scoped ENNReal

section Helpers

open MathlibExt.Probability.Secretary Finset

/-! ### The linear program -/

/-- A sum over the positions before `i` is a sum over `range i`. -/
private theorem sum_filter_val_lt {n : ℕ} (f : ℕ → ℝ) (i : Fin n) :
    ∑ j ∈ univ.filter (fun j : Fin n => j.val < i.val), f j.val = ∑ t ∈ range i.val, f t := by
  have hi := i.isLt
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun t => if t < i.val then f t else 0) n,
    ← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  omega

/-- Every feasible point has objective at most `winProb n (optimalThreshold n)`, by the backward
induction of `MathlibExt.Probability.OptimalStopping.SecretaryOptimality`. -/
private theorem secretaryLPObjective_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : secretaryLPFeasible n x) :
    secretaryLPObjective n x ≤ winProb n (optimalThreshold n) := by
  let y : ℕ → ℝ := fun t => if h : t < n then x ⟨t, h⟩ else 0
  have hxy : ∀ i : Fin n, x i = y i.val := fun i => by simp [y, i.isLt]
  have hsum : ∀ i : Fin n,
      ∑ j ∈ univ.filter (fun j : Fin n => j.val < i.val), x j = ∑ t ∈ range i.val, y t :=
    fun i => by
      rw [← sum_filter_val_lt y i]
      exact sum_congr rfl fun j _ => hxy j
  have hobj : secretaryLPObjective n x = ∑ t ∈ range n, ((t : ℝ) + 1) * y t / n := by
    rw [secretaryLPObjective, ← Fin.sum_univ_eq_sum_range (fun t => ((t : ℝ) + 1) * y t / n) n]
    refine sum_congr rfl fun i _ => ?_
    rw [hxy i]
    push_cast
    ring
  rw [hobj]
  refine sum_le_winProb_optimalThreshold hn y (fun t ht => ?_) (fun t ht => ?_)
  · simpa [y, ht] using hx.1 ⟨t, ht⟩
  · have h := hx.2 ⟨t, ht⟩
    rw [secretaryLPBound, hsum, hxy] at h
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    push_cast at h
    rw [one_div_mul_eq_div, le_div_iff₀ hpos] at h
    linarith

/-- The threshold solution of the secretary LP at the `0`-based position `t` for the `1`-based
threshold `r`: zero before `r`, `1 / r` at `r`, and `(r - 1)/((p - 1) p)` at every later
`1`-based position `p = t + 1`. -/
private noncomputable def thresholdSol (r t : ℕ) : ℝ :=
  if t + 1 < r then 0 else if t + 1 = r then 1 / r else ((r : ℝ) - 1) / (t * (t + 1))

private theorem sum_thresholdSol_of_le {r t : ℕ} (ht : t + 1 ≤ r) :
    ∑ t' ∈ range t, thresholdSol r t' = 0 :=
  sum_eq_zero fun t' ht' => by
    rw [mem_range] at ht'
    simp [thresholdSol, show t' + 1 < r by omega]

private theorem sum_thresholdSol {r t : ℕ} (hr : 1 ≤ r) (ht : r ≤ t) :
    ∑ t' ∈ range t, thresholdSol r t' = 1 - ((r : ℝ) - 1) / t := by
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [sum_range_succ, sum_thresholdSol_of_le le_rfl]
    simp only [thresholdSol, lt_self_iff_false, ↓reduceIte]
    push_cast
    field_simp
    ring
  | succ t ht ih =>
    rw [sum_range_succ, ih]
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    simp only [thresholdSol, show ¬(t + 1 < r) by omega, show t + 1 ≠ r by omega, ↓reduceIte]
    push_cast
    field_simp
    ring

private theorem thresholdSol_eq {r t : ℕ} (hr : 1 ≤ r) (ht : r ≤ t + 1) :
    thresholdSol r t = 1 / ((t : ℝ) + 1) * (1 - ∑ t' ∈ range t, thresholdSol r t') := by
  rcases Nat.lt_or_ge t r with h | h
  · obtain rfl : r = t + 1 := by omega
    rw [sum_thresholdSol_of_le le_rfl]
    simp [thresholdSol]
  · rw [sum_thresholdSol hr h]
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    simp only [thresholdSol, show ¬(t + 1 < r) by omega, show t + 1 ≠ r by omega, ↓reduceIte]
    field_simp
    ring

private theorem secretaryLPBound_thresholdSol (n r : ℕ) (i : Fin n) :
    secretaryLPBound n (fun j => thresholdSol r j.val) i =
      1 / ((i.val : ℝ) + 1) * (1 - ∑ t ∈ range i.val, thresholdSol r t) := by
  simp only [secretaryLPBound]
  rw [sum_filter_val_lt]
  push_cast
  rfl

private theorem thresholdSol_feasible {n r : ℕ} (hr : 1 ≤ r) :
    secretaryLPFeasible n (fun i => thresholdSol r i.val) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [thresholdSol]
    split_ifs
    · exact le_rfl
    · positivity
    · exact div_nonneg (by linarith) (by positivity)
  · rw [secretaryLPBound_thresholdSol]
    rcases Nat.lt_or_ge (i.val + 1) r with h | h
    · rw [sum_thresholdSol_of_le h.le]
      simp only [thresholdSol, h, ↓reduceIte]
      positivity
    · exact (thresholdSol_eq hr h).le

private theorem secretaryLPObjective_thresholdSol {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    secretaryLPObjective n (fun i => thresholdSol r i.val) = winProb n r := by
  simp only [secretaryLPObjective]
  rw [Fin.sum_univ_eq_sum_range (fun t => ((t + 1 : ℕ) : ℝ) / n * thresholdSol r t) n]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [← sum_range_add_sum_Ico _ hrn, sum_range_succ]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : ∑ t ∈ range k, ((t + 1 : ℕ) : ℝ) / n * thresholdSol (k + 1) t = 0 :=
    sum_eq_zero fun t ht => by
      rw [mem_range] at ht
      simp [thresholdSol, show t + 1 < k + 1 by omega]
  have h1 : ∑ t ∈ Ico (k + 1) n, ((t + 1 : ℕ) : ℝ) / n * thresholdSol (k + 1) t =
      (k : ℝ) / n * harmonicTail n (k + 1) := by
    rw [harmonicTail, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ht' := (mem_Ico.mp ht).1
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    simp only [thresholdSol, show ¬(t + 1 < k + 1) by omega, show t + 1 ≠ k + 1 by omega,
      ↓reduceIte]
    push_cast
    field_simp
    ring
  rw [h0, h1, zero_add]
  simp only [thresholdSol, lt_self_iff_false, ↓reduceIte, winProb]
  push_cast
  field_simp
  ring

/-- The value of the linear program is the win probability of the optimal threshold rule. -/
private theorem secretaryLPValue_eq {n : ℕ} (hn : 0 < n) :
    secretaryLPValue n = winProb n (optimalThreshold n) := by
  refine IsGreatest.csSup_eq ⟨⟨fun i => thresholdSol (optimalThreshold n) i.val,
    thresholdSol_feasible (one_le_optimalThreshold n),
    secretaryLPObjective_thresholdSol (one_le_optimalThreshold n) (optimalThreshold_le hn)⟩, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact secretaryLPObjective_le hn hx

/-! ### The probability model -/

/-- The rank σ-algebra is pulled back from the finite space of maps `Fin n → Fin n`, so its
singletons are measurable. -/
private theorem measurableSingletonClass_perm (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun σ => ⟨{⇑σ}, measurableSet_singleton _, by ext τ; simp [DFunLike.coe_fn_eq]⟩⟩

attribute [local instance] measurableSingletonClass_perm

/-- Under a uniform arrival law, an event of the arrival order has probability its number of
permutations divided by `n!`. -/
private theorem measure_setOf_fst {n : ℕ} (μ : Measure (Arrival n Unit))
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q] :
    μ {x | Q x.1} = ENNReal.ofReal ((univ.filter Q).card / n.factorial) := by
  have hset : {x : Arrival n Unit | Q x.1} = ⋃ σ ∈ univ.filter Q, {x | x.1 = σ} := by
    ext x
    simp
  rw [hset, measure_biUnion_finset]
  · simp only [hμ, sum_const, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, mul_one_div]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x hxa hxb => hab (hxa.symm.trans hxb)
  · intro σ _
    exact measurable_fst (measurableSet_singleton σ)

/-- The threshold rule hires at `i` exactly when `i` is a record at or after the cutoff and no
earlier position is. -/
private theorem thresholdPolicy_eq_some_iff {n : ℕ} {R : Type*} (t : ℕ)
    (z : Arrival n Unit × R) (i : Fin n) :
    thresholdPolicy t z = some i ↔
      (t ≤ i.val + 1 ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i) ∧
        ∀ k : Fin n, k < i →
          ¬(t ≤ k.val + 1 ∧ ∀ j : Fin n, j.val ≤ k.val → z.1.1 j ≤ z.1.1 k) := by
  unfold thresholdPolicy
  split_ifs with h
  · rw [Option.some_inj, Finset.min'_eq_iff]
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ =>
      ⟨fun hmin k hk hk' => absurd (hmin k hk') (not_le.mpr hk),
        fun hmin k hk' => not_lt.mp fun hk => hmin k hk hk'⟩
  · simp only [false_iff, not_and]
    intro hi
    exact absurd ⟨i, by simpa using hi⟩ h

/-- The win event of the threshold rule, in the form that
`MathlibExt.Probability.Secretary.card_thresholdRule_wins_div_factorial` counts. -/
private theorem thresholdPolicy_win_iff {n : ℕ} {R : Type*} (t : ℕ) (z : Arrival n Unit × R) :
    (∃ i : Fin n, thresholdPolicy t z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i) ↔
      ∃ i : Fin n, t - 1 ≤ (i : ℕ) ∧ (∀ j, j < i → z.1.1 j < z.1.1 i) ∧
        (∀ k : Fin n, t - 1 ≤ (k : ℕ) → k < i → ∃ j, j < k ∧ z.1.1 k < z.1.1 j) ∧
          ∀ j, z.1.1 j ≤ z.1.1 i := by
  refine exists_congr fun i => ?_
  rw [thresholdPolicy_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨hti, -⟩, hmin⟩, hbest⟩
    refine ⟨by omega, fun j hj => lt_of_le_of_ne (hbest j) fun h => hj.ne (z.1.1.injective h),
      fun k hk hki => ?_, hbest⟩
    have hk' := hmin k hki
    simp only [not_and, not_forall, not_le] at hk'
    obtain ⟨j, hjk, hlt⟩ := hk' (by omega)
    refine ⟨j, lt_of_le_of_ne hjk fun h => ?_, hlt⟩
    subst h
    exact lt_irrefl _ hlt
  · rintro ⟨hti, -, hnot, hbest⟩
    refine ⟨⟨⟨by omega, fun j _ => hbest j⟩, fun k hki ⟨_, hk⟩ => ?_⟩, hbest⟩
    obtain ⟨j, hjk, hlt⟩ := hnot k (by omega) hki
    exact absurd (hk j hjk.le) (not_le.mpr hlt)

/-- Under a uniform arrival law, the threshold rule with cutoff `1 ≤ t ≤ n` wins with probability
`winProb n t`. -/
private theorem winProbability_thresholdPolicy {n : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    winProbability μ ν (thresholdPolicy (n := n) (R := R) t) = ENNReal.ofReal (winProb n t) := by
  have hset : {z : Arrival n Unit × R | ∃ i : Fin n, thresholdPolicy t z = some i ∧
      ∀ j : Fin n, z.1.1 j ≤ z.1.1 i} =
      {x : Arrival n Unit | ∃ i : Fin n, t - 1 ≤ (i : ℕ) ∧ (∀ j, j < i → x.1 j < x.1 i) ∧
        (∀ k : Fin n, t - 1 ≤ (k : ℕ) → k < i → ∃ j, j < k ∧ x.1 k < x.1 j) ∧
          ∀ j, x.1 j ≤ x.1 i} ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    exact thresholdPolicy_win_iff t z
  rw [winProbability, hset, Measure.prod_prod, measure_univ, mul_one,
    measure_setOf_fst μ hμ (fun σ => ∃ i : Fin n, t - 1 ≤ (i : ℕ) ∧ (∀ j, j < i → σ j < σ i) ∧
      (∀ k : Fin n, t - 1 ≤ (k : ℕ) → k < i → ∃ j, j < k ∧ σ k < σ j) ∧ ∀ j, σ j ≤ σ i)]
  congr 1
  exact card_thresholdRule_wins_div_factorial ht htn

private theorem lt_iff_lt_of_history_eq {n : ℕ} {S : Type*} {i : Fin n} {x x' : Arrival n S}
    (h : history i x = history i x') {j k : Fin n} (hj : j ≤ i) (hk : k ≤ i) :
    x.1 j < x.1 k ↔ x'.1 j < x'.1 k := by
  have := congrFun (congrFun (congrArg Prod.snd h) ⟨j, Nat.lt_succ_of_le hj⟩)
    ⟨k, Nat.lt_succ_of_le hk⟩
  simpa [history, decide_eq_decide] using this

private theorem history_eq_of_lt_iff {n : ℕ} {i : Fin n} {x x' : Arrival n Unit}
    (h : ∀ j k : Fin n, j ≤ i → k ≤ i → (x.1 j < x.1 k ↔ x'.1 j < x'.1 k)) :
    history i x = history i x' :=
  Prod.ext (Subsingleton.elim _ _) (funext fun j => funext fun k =>
    decide_eq_decide.mpr (h _ _ (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt)))

/-- With unit signals, a set of (arrival, seed) pairs that is saturated for the history at time
`i` and ignores the seed is measurable for the σ-algebra generated by that history and the seed. -/
private theorem measurableSet_comap_history {n : ℕ} {R : Type*} [MeasurableSpace R]
    (i : Fin n) {A : Set (Arrival n Unit × R)}
    (hA : ∀ z z' : Arrival n Unit × R, history i z.1 = history i z'.1 → z ∈ A → z' ∈ A) :
    MeasurableSet[MeasurableSpace.comap (fun z : Arrival n Unit × R => (history i z.1, z.2))
      inferInstance] A := by
  refine MeasurableSpace.measurableSet_comap.mpr ⟨((fun z => history i z.1) '' A) ×ˢ Set.univ,
    (Set.toFinite _).measurableSet.prod MeasurableSet.univ, ?_⟩
  ext z
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_image, Set.mem_univ, and_true]
  exact ⟨fun ⟨w, hw, hwz⟩ => hA w z hwz hw, fun hz => ⟨z, hz, rfl⟩⟩

/-- The threshold rule decides at each time from the relative ranks seen so far. -/
private theorem admissible_thresholdPolicy {n : ℕ} {R : Type*} [MeasurableSpace R] (t : ℕ) :
    Admissible (thresholdPolicy (n := n) (R := R) t) := by
  refine fun i => measurableSet_comap_history i fun z z' h hz => ?_
  simp only [Set.mem_ofPred_eq, thresholdPolicy_eq_some_iff] at hz ⊢
  obtain ⟨⟨hti, hrec⟩, hmin⟩ := hz
  have hle : ∀ j k : Fin n, j ≤ i → k ≤ i → (z.1.1 j ≤ z.1.1 k ↔ z'.1.1 j ≤ z'.1.1 k) :=
    fun j k hj hk => by rw [← not_lt, ← not_lt, lt_iff_lt_of_history_eq h hk hj]
  exact ⟨⟨hti, fun j hj => (hle j i hj le_rfl).mp (hrec j hj)⟩, fun k hki ⟨htk, hk⟩ =>
    hmin k hki ⟨htk, fun j hj => (hle j k (le_trans hj hki.le) hki.le).mpr (hk j hj)⟩⟩

/-- An admissible rule hires at `i` either on both or on neither of two inputs with the same
history at `i` and the same seed. -/
private theorem eq_some_iff_of_history_eq {n : ℕ} {S R : Type*} [MeasurableSpace S]
    [MeasurableSpace R] {τ : Arrival n S × R → Option (Fin n)} (hτ : Admissible τ) (i : Fin n)
    {z z' : Arrival n S × R} (h1 : history i z.1 = history i z'.1) (h2 : z.2 = z'.2) :
    τ z = some i ↔ τ z' = some i := by
  obtain ⟨s, -, hs⟩ := MeasurableSpace.measurableSet_comap.mp (hτ i)
  have key : ∀ w : Arrival n S × R, τ w = some i ↔ (history i w.1, w.2) ∈ s := fun w => by
    change w ∈ {z | τ z = some i} ↔ w ∈ (fun z : Arrival n S × R => (history i z.1, z.2)) ⁻¹' s
    rw [hs]
  rw [key, key, h1, h2]

/-- Under a uniform arrival law, no admissible rule wins with probability above
`winProb n (optimalThreshold n)`. -/
private theorem winProbability_le {n : ℕ} (hn : 0 < n) {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {τ : Arrival n Unit × R → Option (Fin n)} (hτ : Admissible τ) :
    winProbability μ ν τ ≤ ENNReal.ofReal (winProb n (optimalThreshold n)) := by
  set W := {z : Arrival n Unit × R | ∃ i : Fin n, τ z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i}
    with hW
  have hmeas : MeasurableSet W := by
    have hWi : W = ⋃ i : Fin n, {z | τ z = some i} ∩
        Prod.fst ⁻¹' {x : Arrival n Unit | ∀ j, x.1 j ≤ x.1 i} := by
      ext z
      simp [hW]
    rw [hWi]
    refine MeasurableSet.iUnion fun i =>
      MeasurableSet.inter ?_ (measurable_fst (Set.toFinite _).measurableSet)
    obtain ⟨s, hs, hpre⟩ := MeasurableSpace.measurableSet_comap.mp (hτ i)
    rw [← hpre]
    exact (((measurable_of_finite (history i)).comp measurable_fst).prodMk measurable_snd) hs
  have hslice : ∀ y : R,
      μ ((fun x => (x, y)) ⁻¹' W) ≤ ENNReal.ofReal (winProb n (optimalThreshold n)) := by
    intro y
    let L : Fin n := ⟨n - 1, by omega⟩
    let s : Equiv.Perm (Fin n) → Fin n := fun σ => (τ ((σ, fun _ => ()), y)).getD L
    have hs : ∀ σ σ' : Equiv.Perm (Fin n),
        (∀ j k : Fin n, j ≤ s σ → k ≤ s σ → (σ j < σ k ↔ σ' j < σ' k)) → s σ' = s σ := by
      intro σ σ' h
      have hiff : ∀ i : Fin n, i ≤ s σ →
          (τ ((σ, fun _ => ()), y) = some i ↔ τ ((σ', fun _ => ()), y) = some i) :=
        fun i hi => eq_some_iff_of_history_eq hτ i
          (history_eq_of_lt_iff fun j k hj hk => h j k (hj.trans hi) (hk.trans hi)) rfl
      rcases hσ : τ ((σ, fun _ => ()), y) with _ | i
      · have hsσ : s σ = L := by simp only [s, hσ, Option.getD_none]
        have hσ' : τ ((σ', fun _ => ()), y) = none := by
          refine Option.eq_none_iff_forall_ne_some.mpr fun i hi => ?_
          have := (hiff i (by rw [hsσ]; exact Nat.le_sub_one_of_lt i.isLt)).mpr hi
          rw [hσ] at this
          exact absurd this.symm (Option.some_ne_none i)
        simp only [s, hσ', hσ, Option.getD_none]
      · have hsσ : s σ = i := by simp only [s, hσ, Option.getD_some]
        have hσ' := (hiff i hsσ.ge).mp hσ
        simp only [s, hσ', hσ, Option.getD_some]
    calc μ ((fun x => (x, y)) ⁻¹' W)
        ≤ μ {x | ∀ j, x.1 j ≤ x.1 (s x.1)} := by
          refine measure_mono fun x hx => ?_
          obtain ⟨i, hi, hbest⟩ := hx
          have hx2 : ((x.1, fun _ => ()) : Arrival n Unit) = x :=
            Prod.ext rfl (Subsingleton.elim _ _)
          have hsx : s x.1 = i := by simp only [s, hx2, hi, Option.getD_some]
          change ∀ j, x.1 j ≤ x.1 (s x.1)
          rw [hsx]
          exact hbest
      _ = ENNReal.ofReal ((univ.filter fun σ : Equiv.Perm (Fin n) => ∀ j, σ j ≤ σ (s σ)).card /
          n.factorial) := measure_setOf_fst μ hμ (fun σ => ∀ j, σ j ≤ σ (s σ))
      _ ≤ _ := ENNReal.ofReal_le_ofReal (card_rankRule_wins_div_factorial_le hn s hs)
  calc winProbability μ ν τ = ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' W) ∂ν :=
        Measure.prod_apply_symm hmeas
    _ ≤ ∫⁻ _y, ENNReal.ofReal (winProb n (optimalThreshold n)) ∂ν := lintegral_mono hslice
    _ = ENNReal.ofReal (winProb n (optimalThreshold n)) := by
        rw [lintegral_const, measure_univ, mul_one]

end Helpers

/-- **A threshold hiring rule attains the classical secretary LP value, which tends to $1/e$.** For
`n ≥ 1` candidates arriving in uniformly random order with no advice (unit signals), the optimal win
probability `secretaryWithAdvice` equals the value `secretaryLPValue n` of the linear program
`max ∑_{i=1}^n (i/n) xᵢ` subject to `xᵢ ≤ (1/i)(1 - ∑_{j<i} xⱼ)` and `xᵢ ≥ 0`. The LP optimum is
attained at a threshold-structured solution (zero before some threshold `t`, tight afterwards), and
a threshold hiring rule is admissible and attains the optimal win probability. The optimal value
tends to `1/e` as `n → ∞`.

Positions are 1-based on the page and `i.val + 1` here. Uniformly random arrival order is the
source's standing hypothesis for the classical problem, supplied here since the page leaves
the arrival law implicit; no advice is encoded by unit signals, and the random seed space is
arbitrary since a deterministic threshold rule attains the optimum.

Source: Niv Buchbinder, Kamal Jain and Mohit Singh, *Secretary Problems via Linear Programming*,
Mathematics of Operations Research 39(1) (2014); IPCO (2010).

Source: Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries with
Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726v1, Example 1,
Figure 1, Propositions 9–10 and §4. -/
public theorem classical_secretary_lp_characterization
    (n : ℕ) (hn : 0 < n)
    {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)) :
    (secretaryWithAdvice hn μ ν).val = ENNReal.ofReal (secretaryLPValue n) ∧
    (∃ x : Fin n → ℝ, secretaryLPFeasible n x ∧
      secretaryLPObjective n x = secretaryLPValue n ∧
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧
        (∀ i : Fin n, i.val + 1 < t → x i = 0) ∧
        ∀ i : Fin n, t ≤ i.val + 1 →
          x i = secretaryLPBound n x i) ∧
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧
      Admissible (thresholdPolicy (n := n) (R := R) t) ∧
      winProbability μ ν (thresholdPolicy (n := n) (R := R) t) =
        (secretaryWithAdvice hn μ ν).val) ∧
    Tendsto (fun k : ℕ => secretaryLPValue (k + 1)) atTop (nhds (1 / Real.exp 1)) := by
  have hr1 := Secretary.one_le_optimalThreshold n
  have hrn := Secretary.optimalThreshold_le hn
  have hLP := secretaryLPValue_eq hn
  have hwin := winProbability_thresholdPolicy (R := R) μ ν hμ hr1 hrn
  have hval : (secretaryWithAdvice hn μ ν).val =
      ENNReal.ofReal (Secretary.winProb n (Secretary.optimalThreshold n)) :=
    (secretaryWithAdvice hn μ ν).2.unique (IsGreatest.isLUB
      ⟨⟨⟨_, admissible_thresholdPolicy _⟩, hwin⟩, by
        rintro _ ⟨τ, rfl⟩
        exact winProbability_le hn μ ν hμ τ.2⟩)
  refine ⟨by rw [hval, hLP], ⟨fun i => thresholdSol (Secretary.optimalThreshold n) i.val,
      thresholdSol_feasible hr1, by rw [secretaryLPObjective_thresholdSol hr1 hrn, hLP],
      Secretary.optimalThreshold n, hr1, by omega, fun i hi => by simp [thresholdSol, hi],
      fun i hi => by rw [secretaryLPBound_thresholdSol]; exact thresholdSol_eq hr1 hi⟩,
    ⟨Secretary.optimalThreshold n, hr1, by omega, admissible_thresholdPolicy _,
      by rw [hwin, hval]⟩, ?_⟩
  rw [show (1 : ℝ) / Real.exp 1 = Real.exp (-1) by rw [Real.exp_neg, one_div]]
  exact ((tendsto_add_atTop_iff_nat 1).mpr Secretary.tendsto_winProb_optimalThreshold).congr
    fun k => (secretaryLPValue_eq (n := k + 1) (by omega)).symm

end MathlibExt.Probability.SecretaryLP
