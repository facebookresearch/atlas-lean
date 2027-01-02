/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adaptive Monte Carlo recovery of full-MC Benjamini–Hochberg discoveries

If batch `L` exhausts every pool, each step with a nonempty uncertain set advances a hypothesis.
Only hypotheses whose lower endpoints are at or below the current cutoff can change stage, under the
theorem's exhaustion hypothesis, so the descending rank update preserves its counting identity.
Simultaneous coverage then sandwiches the full-pool BH cutoff. A union bound over hypotheses and
batches controls failure, also after conditioning on the full-pool p-values.

## References

* [M. J. Zhang, J. Zou and D. Tse, *Adaptive Monte Carlo Multiple Testing via Multi-Armed
  Bandits* (Algorithm 1, §4.1, Theorem 1 and Remark 1)][zhang2019adaptiveMC].
* [M. J. Zhang, J. Zou and D. Tse, *Adaptive Monte Carlo Multiple Testing via Multi-Armed
  Bandits* (arXiv preprint)][zhang2019adaptiveMCpreprint].
-/

namespace WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting

@[expose] public section

abbrev SamplePool (m n : ℕ) := Fin m → Fin n → Bool

abbrev RevealOrder (m n : ℕ) := Fin m → Equiv.Perm (Fin n)

instance (m n : ℕ) : MeasurableSpace (RevealOrder m n) := ⊤

/-- Independent uniform permutations reveal each hypothesis's finite pool without replacement. -/
noncomputable def revealLaw (m n : ℕ) : Measure (RevealOrder m n) := uniformOn Set.univ

/-- The add-one full-Monte-Carlo p-value of hypothesis `i`: one plus the number of `j` with
`B i j = true`, divided by `n + 1`. -/
noncomputable def fullMonteCarloPValue {m n : ℕ} (B : SamplePool m n) (i : Fin m) : ℝ :=
  (1 + ∑ j : Fin n, if B i j then (1 : ℝ) else 0) / (n + 1 : ℕ)

/-- Cumulative samples after batches `1, …, l`: `min(n, ⌈γ⌉ + … + ⌈γ^l⌉)`. -/
noncomputable def sampleCount (γ : ℝ) (n l : ℕ) : ℕ :=
  min n (∑ j ∈ Finset.range l, Nat.ceil (γ ^ (j + 1)))

/-- The number of positive indicators among the first `s` entries of hypothesis `i`'s pool in
the reveal order `σ i`: the number of `j : Fin n` with `j < s` and `B i (σ i j) = true`. -/
def observedCount {m n : ℕ} (B : SamplePool m n) (σ : RevealOrder m n)
    (i : Fin m) (s : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < s ∧ B i (σ i j) = true then 1 else 0

/-- A confidence-bound rule: for each hypothesis `i`, batch index `l` and revealed positive count
`k`, a pair `(lower, upper)` of real numbers. -/
abbrev ConfidenceBounds (m : ℕ) := Fin m → ℕ → ℕ → ℝ × ℝ

/-- The bounds of hypothesis `i` after batch `l`. With `s = sampleCount γ n l` entries revealed in
the order `σ i` and `k` positives among them, both endpoints equal the add-one p-value
`(1 + k) / (n + 1)` when `s = n`; otherwise the bounds are `(0, 1)` when `l = 0` and
`bounds i l k` when `l > 0`. -/
noncomputable def interval {m n : ℕ} (γ : ℝ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (i : Fin m) (l : ℕ) : ℝ × ℝ :=
  let s := sampleCount γ n l
  let k := observedCount B σ i s
  if s = n then
    let p := (1 + (k : ℝ)) / (n + 1 : ℕ)
    (p, p)
  else if l = 0 then (0, 1) else bounds i l k

structure AMTState (m : ℕ) where
  stage : Fin m → ℕ
  rank : ℕ

noncomputable def stateBounds {m n : ℕ} (γ : ℝ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (st : AMTState m) : Fin m → ℝ × ℝ :=
  fun i => interval γ bounds B σ i (st.stage i)

noncomputable def uncertain {m : ℕ} (α : ℝ) (c : Fin m → ℝ × ℝ)
    (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (c i).1 ≤ α * r / m ∧ α * r / m < (c i).2

/-- The rank update from `r`: apply `k ↦ min k (numBelow lb (α * k / m))` `m + 1` times starting
at `r`, where `numBelow lb t` is the number of `i` with `lb i ≤ t`. -/
noncomputable def lowerRank {m : ℕ} (α : ℝ) (lb : Fin m → ℝ) (r : ℕ) : ℕ :=
  (fun k => min k (numBelow lb (α * k / m)))^[m + 1] r

noncomputable def amtStep {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (st : AMTState m) : AMTState m := by
  classical
  let U := uncertain α (stateBounds γ bounds B σ st) st.rank
  exact if U = ∅ then st else
    let stages := fun i => if i ∈ U then min L (st.stage i + 1) else st.stage i
    let lb := fun i => (interval γ bounds B σ i (stages i)).1
    ⟨stages, lowerRank α lb st.rank⟩

/-- The AMT state after `m * L + 1` applications of `amtStep α γ L bounds B σ`, starting from
stage `0` for every hypothesis and rank `m`. -/
noncomputable def amtFinalState {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) : AMTState m :=
  (amtStep α γ L bounds B σ)^[m * L + 1] ⟨fun _ => 0, m⟩

noncomputable def amtRejections {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) : Finset (Fin m) :=
  let st := amtFinalState α γ L bounds B σ
  let c := stateBounds γ bounds B σ st
  Finset.univ.filter fun i => (c i).2 ≤ α * st.rank / m

/-- Benjamini–Hochberg at a level `α ∈ [0, 1]` on the add-one full-Monte-Carlo p-values: if, under
a probability law `ν` of the pool, these p-values are measurable and independent and those of the
true nulls `H0` are valid (super-uniform), then the false discovery rate is at most
`α * |H0| / m`. -/
theorem fullMonteCarlo_bh_fdr_le {m n : ℕ} (ν : Measure (SamplePool m n))
    [IsProbabilityMeasure ν] (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hp : ∀ i, Measurable fun B : SamplePool m n => fullMonteCarloPValue B i)
    (hindep : iIndepFun (fun i B => fullMonteCarloPValue B i) ν)
    (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsValidPValue ν (fun B => fullMonteCarloPValue B i)) :
    ∫ B, falseDiscoveryProportion H0 (bhRejections α (fullMonteCarloPValue B)) ∂ν ≤
      α * H0.card / m :=
  integral_falseDiscoveryProportion_bhRejections_le_of_isValidPValue ν
    (fun i B => fullMonteCarloPValue B i) hp hindep H0 hnull α hα₀ hα₁

end

-- A stopped state is absorbing; before stopping each step spends at least one unit of fuel.
private theorem iterate_until {X : Type*} (step : X → X) (fuel : X → ℕ) (P D : X → Prop)
    (stop : ∀ x, D x → step x = x)
    (advance : ∀ x, P x → ¬ D x → P (step x) ∧ fuel (step x) < fuel x)
    (t : ℕ) (x : X) (hx : P x) (ht : fuel x < t) : P (step^[t] x) ∧ D (step^[t] x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    by_cases hd : D x
    · rw [Function.iterate_fixed (stop x hd)]
      exact ⟨hx, hd⟩
    · obtain ⟨hp, hlt⟩ := advance x hx hd
      exact ih (step x) hp (by omega)

-- Starting above the count, descend to a fixed point without crossing any qualifying rank b.
private theorem lowerRank_spec {m r b : ℕ} {α : ℝ} (ha : 0 ≤ α) (lb : Fin m → ℝ)
    (hr : r ≤ m) (hc : numBelow lb (α * r / m) ≤ r) (hb : b ≤ r)
    (hq : b ≤ numBelow lb (α * b / m)) :
    let k := lowerRank α lb r
    b ≤ k ∧ k ≤ m ∧ k = numBelow lb (α * k / m) := by
  let c (k : ℕ) := numBelow lb (α * k / m)
  have mono : Monotone c := fun i j hij => numBelow_mono lb (by gcongr)
  let f (k : ℕ) := min k (c k)
  let P (k : ℕ) := b ≤ k ∧ k ≤ m ∧ c k ≤ k
  have h := iterate_until f id P (fun k => k = c k)
    (fun k hk => min_eq_left hk.le) (t := m + 1) (x := r)
  obtain ⟨hp, he⟩ := h (by
    intro k ⟨hbk, hkm, hck⟩ hne
    have hf : f k = c k := min_eq_right hck
    rw [hf]
    exact ⟨⟨hq.trans (mono hbk), hck.trans hkm, mono hck⟩, lt_of_le_of_ne hck (Ne.symm hne)⟩)
    ⟨hb, hr, hc⟩ (by simpa using Nat.lt_succ_of_le hr)
  exact ⟨hp.1, hp.2.1, he⟩

-- An uncertain hypothesis has not exhausted its pool. At least one summand drops strictly.
private theorem stage_progress {m L : ℕ} (s : Fin m → ℕ) (U : Finset (Fin m))
    (hu : U.Nonempty) (hs : ∀ i ∈ U, s i < L) :
    (∑ i, (L - (if i ∈ U then min L (s i + 1) else s i))) < ∑ i, (L - s i) := by
  obtain ⟨j, hj⟩ := hu
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i ∈ U
    · have h := hs i hi
      simp only [hi, ite_true]
      omega
    · simp [hi]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    have h := hs j hj
    simp only [hj, ite_true]
    omega

-- Any rank that qualifies at every allowed stage is a lower bound throughout the run.
-- Taking b = 0 proves termination even on reveal orders with a confidence error.
private theorem finalState_spec {m n L b : ℕ} {α γ : ℝ} (ha : 0 ≤ α) (hn : 0 < n)
    (hfull : sampleCount γ n L = n) (bounds : ConfidenceBounds m) (B : SamplePool m n)
    (σ : RevealOrder m n) (hb : b ≤ m)
    (hq : ∀ s : Fin m → ℕ, (∀ i, s i ≤ L) →
      b ≤ numBelow (fun i => (interval γ bounds B σ i (s i)).1) (α * b / m)) :
    let st := amtFinalState α γ L bounds B σ
    let c := stateBounds γ bounds B σ st
    (∀ i, st.stage i ≤ L) ∧ b ≤ st.rank ∧ st.rank ≤ m ∧
      st.rank = numBelow (fun i => (c i).1) (α * st.rank / m) ∧ uncertain α c st.rank = ∅ := by
  classical
  let I := interval γ bounds B σ
  let t (k : ℕ) := α * k / m
  let U (x : AMTState m) := uncertain α (stateBounds γ bounds B σ x) x.rank
  let P (x : AMTState m) := (∀ i, x.stage i ≤ L) ∧ b ≤ x.rank ∧ x.rank ≤ m ∧
    x.rank = numBelow (fun i => (I i (x.stage i)).1) (t x.rank)
  let F := amtStep α γ L bounds B σ
  let fuel (x : AMTState m) := ∑ i, (L - x.stage i)
  have step (x : AMTState m) (hx : P x) (hu : U x ≠ ∅) : P (F x) ∧ fuel (F x) < fuel x := by
    obtain ⟨hs, hbx, hxm, hcount⟩ := hx
    let s (i : Fin m) := if i ∈ U x then min L (x.stage i + 1) else x.stage i
    let lb (i : Fin m) := (I i (s i)).1
    have hstep : F x = ⟨s, lowerRank α lb x.rank⟩ := ite_eq_right hu
    have hs' (i) : s i ≤ L := by
      dsimp [s]
      split <;> simp [hs]
    have hc : numBelow lb (t x.rank) ≤ x.rank := by
      refine le_trans ?_ hcount.ge
      apply Finset.card_le_card
      intro i hi
      by_cases h : i ∈ U x
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · simpa [lb, s, h] using hi
    obtain ⟨hb', hm', hc'⟩ := lowerRank_spec ha lb hxm hc hbx (hq s hs')
    rw [hstep]
    refine ⟨⟨hs', hb', hm', hc'⟩, stage_progress _ _ (Finset.nonempty_iff_ne_empty.mpr hu) ?_⟩
    intro i hi
    apply lt_of_le_of_ne (hs i)
    intro he
    have hh := (Finset.mem_filter.mp hi).2
    change (I i (x.stage i)).1 ≤ t x.rank ∧ t x.rank < (I i (x.stage i)).2 at hh
    simp only [he, I, interval, hfull, ite_true] at hh
    exact (not_lt_of_ge hh.1) hh.2
  let x₀ : AMTState m := ⟨fun _ => 0, m⟩
  have h₀ : P x₀ := by
    refine ⟨fun _ => Nat.zero_le _, hb, le_rfl, ?_⟩
    have ht : 0 ≤ t m := by dsimp [t]; positivity
    simp [x₀, I, interval, sampleCount, Ne.symm hn.ne', numBelow, ht]
  have ⟨hp, hd⟩ := iterate_until F fuel P (fun x => U x = ∅)
    (fun _ h => ite_eq_left h) step (m * L + 1) x₀ h₀ (by simp [fuel, x₀])
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hd⟩

private theorem fullPValue_mem_unit {m n : ℕ} (B : SamplePool m n) (i : Fin m) :
    fullMonteCarloPValue B i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fullMonteCarloPValue
  have hsum : (∑ j, if B i j then (1 : ℝ) else 0) ≤ ∑ _ : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => by split <;> norm_num
  constructor
  · exact div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by split <;> norm_num))
      (by positivity)
  · apply (div_le_one (by positivity)).mpr
    simpa [add_comm] using add_le_add_left hsum 1

private theorem rejections_of_coverage {m n L : ℕ} {α γ : ℝ} (ha : 0 ≤ α) (hn : 0 < n)
    (hfull : sampleCount γ n L = n) (bounds : ConfidenceBounds m) (B : SamplePool m n)
    (σ : RevealOrder m n) (cover : ∀ i l, l ≤ L →
      fullMonteCarloPValue B i ∈ Set.Icc (interval γ bounds B σ i l).1
        (interval γ bounds B σ i l).2) :
    amtRejections α γ L bounds B σ = bhRejections α (fullMonteCarloPValue B) := by
  let p := fullMonteCarloPValue B
  let st := amtFinalState α γ L bounds B σ
  let c := stateBounds γ bounds B σ st
  let t := α * st.rank / m
  obtain ⟨hs, hbr, hrm, hc, hu⟩ := finalState_spec ha hn hfull bounds B σ (bhIndex_le α p) (by
    intro s hs
    refine (bhIndex_le_numBelow α p).trans (Finset.card_le_card ?_)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (cover i (s i) (hs i)).1.trans (Finset.mem_filter.mp hi).2⟩)
  have classify (i : Fin m) : (c i).1 ≤ t → (c i).2 ≤ t := by
    intro hl
    by_contra! hh
    have hi : i ∈ uncertain α c st.rank := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hh⟩
    rw [hu] at hi
    exact Finset.notMem_empty _ hi
  have cov (i) : p i ∈ Set.Icc (c i).1 (c i).2 := cover i _ (hs i)
  have hr : st.rank = bhIndex α p := le_antisymm (le_bhIndex hrm (hc.le.trans
    (Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (cov i).2.trans (classify i (Finset.mem_filter.mp hi).2)⟩))) hbr
  ext i
  change i ∈ Finset.univ.filter (fun j => (c j).2 ≤ t) ↔ i ∈ bhRejections α p
  simp only [bhRejections, Finset.mem_filter, Finset.mem_univ, true_and, ← hr]
  exact ⟨(cov i).2.trans, fun h => classify i ((cov i).1.trans h)⟩

-- At the logarithmic horizon the last geometric batch alone suffices to exhaust the pool.
private theorem geometric_exhaustion {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 1 < γ) :
    sampleCount γ n ⌈Real.log (n + 1 : ℕ) / Real.log γ⌉₊ = n := by
  let k := ⌈Real.log (n + 1 : ℕ) / Real.log γ⌉₊
  have hgp : 0 < γ := zero_lt_one.trans hγ
  have hpow : ((n + 1 : ℕ) : ℝ) ≤ γ ^ k := by
    apply (Real.log_le_log_iff (by positivity) (pow_pos hgp _)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos hγ)).mp (Nat.le_ceil _)
  change min n (∑ j ∈ Finset.range k, ⌈γ ^ (j + 1)⌉₊) = n
  apply min_eq_left
  cases hk : k with
  | zero => simp [hk] at hpow; omega
  | succ j =>
    rw [hk] at hpow
    have hceil := hpow.trans (Nat.le_ceil (γ ^ (j + 1)))
    have hle : n + 1 ≤ ⌈γ ^ (j + 1)⌉₊ := by exact_mod_cast hceil
    rw [Finset.sum_range_succ]
    omega

private theorem interval_exact {m n l : ℕ} {γ : ℝ} (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (i : Fin m) (he : sampleCount γ n l = n) :
    interval γ bounds B σ i l = (fullMonteCarloPValue B i, fullMonteCarloPValue B i) := by
  have h : (observedCount B σ i n : ℝ) = ∑ j, if B i j then (1 : ℝ) else 0 := by
    simpa [observedCount, Nat.cast_sum, apply_ite Nat.cast, Fin.isLt] using
      Equiv.sum_comp (σ i) (fun j => if B i j then (1 : ℝ) else 0)
  simp [interval, he, h, fullMonteCarloPValue]

private theorem observedCount_le {m n : ℕ} (B : SamplePool m n) (σ : RevealOrder m n)
    (i : Fin m) (s : ℕ) : observedCount B σ i s ≤ s := by
  classical
  rw [observedCount, Finset.sum_boole]
  calc
    _ ≤ (Finset.range s).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
      · exact Fin.val_injective.injOn
    _ = s := Finset.card_range _

-- Only batches strictly before both exhaustion horizons can contribute a confidence error.
private theorem fixedPool_recovery {m n L K : ℕ} {α γ δ : ℝ} (ha : 0 ≤ α) (hm : 0 < m)
    (hn : 0 < n) (hL : 0 < L) (hδ : 0 ≤ δ) (hlog : L ≤ K + 1)
    (hfull : sampleCount γ n L = n) (hcap : sampleCount γ n K = n) (bounds : ConfidenceBounds m)
    (hordered : ∀ i l k, l ≤ L → k ≤ sampleCount γ n l → (bounds i l k).1 ≤ (bounds i l k).2)
    (B : SamplePool m n)
    (hl : ∀ i l, 1 ≤ l → l < min L K → (revealLaw m n).real
      {σ | fullMonteCarloPValue B i < (interval γ bounds B σ i l).1} ≤ δ / (2 * m * L))
    (hu : ∀ i l, 1 ≤ l → l < min L K → (revealLaw m n).real
      {σ | (interval γ bounds B σ i l).2 < fullMonteCarloPValue B i} ≤ δ / (2 * m * L)) :
    1 - δ ≤ (revealLaw m n).real
      {σ | amtRejections α γ L bounds B σ = bhRejections α (fullMonteCarloPValue B)} := by
  classical
  let μ := revealLaw m n
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (uniformOn Set.univ))
  let N := min L K - 1
  let bad (ij : Fin m × Fin N) : Set (RevealOrder m n) :=
    {σ | fullMonteCarloPValue B ij.1 < (interval γ bounds B σ ij.1 (ij.2.val + 1)).1} ∪
    {σ | (interval γ bounds B σ ij.1 (ij.2.val + 1)).2 < fullMonteCarloPValue B ij.1}
  let ε := δ / (2 * m * L)
  have hbad (ij) : μ.real (bad ij) ≤ ε + ε := by
    obtain ⟨i, j⟩ := ij
    have hj : j.val + 1 < min L K := by
      have := j.isLt
      dsimp [N] at this
      omega
    have ordered (σ : RevealOrder m n) :
        (interval γ bounds B σ i (j.val + 1)).1 ≤ (interval γ bounds B σ i (j.val + 1)).2 := by
      simp only [interval, Nat.add_one_ne_zero, ite_false]
      split
      · exact le_rfl
      · exact hordered _ _ _ (hj.le.trans (min_le_left _ _)) (observedCount_le ..)
    refine le_of_eq_of_le ?_ (add_le_add (hl i _ (Nat.succ_pos _) hj) (hu i _ (Nat.succ_pos _) hj))
    apply measureReal_union (μ := μ)
    · exact Set.disjoint_left.mpr fun σ hlo hhi => (not_lt_of_ge (ordered σ)) (lt_trans hhi hlo)
    · exact MeasurableSpace.measurableSet_top
  have hsum : μ.real (⋃ ij, bad ij) ≤ δ := calc
    _ ≤ ∑ ij, μ.real (bad ij) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : Fin m × Fin N, (ε + ε) := Finset.sum_le_sum fun i _ => hbad i
    _ = (m : ℝ) * N * (ε + ε) := by simp [Finset.sum_const, nsmul_eq_mul, mul_add]
    _ ≤ (m : ℝ) * L * (ε + ε) := by
      have hN : N ≤ L := (Nat.sub_le ..).trans (min_le_left _ _)
      have : 0 ≤ ε := by dsimp [ε]; positivity
      gcongr
    _ = δ := by
      dsimp [ε]
      field_simp
      ring
  refine le_trans (b := μ.real (⋃ ij, bad ij)ᶜ) ?_ (measureReal_mono ?_)
  · rw [probReal_compl_eq_one_sub MeasurableSpace.measurableSet_top]
    linarith
  · intro σ hσ
    apply rejections_of_coverage ha hn hfull
    intro i l hle
    cases l with
    | zero => simpa [interval, sampleCount, Ne.symm hn.ne'] using fullPValue_mem_unit B i
    | succ j =>
      by_cases hj : j < N
      · have h := fun hmem => hσ (Set.mem_iUnion.mpr ⟨(i, (⟨j, hj⟩ : Fin N)), hmem⟩)
        exact ⟨le_of_not_gt fun he => h (Or.inl he), le_of_not_gt fun he => h (Or.inr he)⟩
      · have he : j + 1 = L ∨ j + 1 = K := by dsimp [N] at hj; omega
        have hf : sampleCount γ n (j + 1) = n := he.elim (fun h => h ▸ hfull) (fun h => h ▸ hcap)
        rw [interval_exact bounds B σ i hf]
        exact ⟨le_rfl, le_rfl⟩

-- Integrate the success indicator over the reveal order first. An almost-everywhere
-- fiber bound suffices, so the same argument works under a conditioned pool law.
private theorem prod_success {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Finite X] [Finite Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (ν : Measure X) (μ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (E : Set (X × Y)) {c : ℝ} (h : ∀ᵐ x ∂ν, c ≤ μ.real (Prod.mk x ⁻¹' E)) :
    c ≤ (ν.prod μ).real E := by
  calc
    c = ∫ _ : X, c ∂ν := by simp
    _ ≤ ∫ x, μ.real (Prod.mk x ⁻¹' E) ∂ν := integral_mono_ae (integrable_const _) .of_finite h
    _ = ∫ z, E.indicator 1 z ∂(ν.prod μ) := by
      rw [integral_prod _ Integrable.of_finite]
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simpa [Set.indicator, Set.preimage] using
        (integral_indicator_one (μ := μ) (s := Prod.mk x ⁻¹' E) .of_discrete).symm
    _ = _ := integral_indicator_one .of_discrete

private theorem fdp_transfer {X : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ} (H0 : Finset (Fin m))
    (A R : X → Finset (Fin m)) {δ : ℝ} (h : 1 - δ ≤ μ.real {x | A x = R x}) :
    ∫ x, falseDiscoveryProportion H0 (A x) ∂μ ≤
      (∫ x, falseDiscoveryProportion H0 (R x) ∂μ) + δ := by
  classical
  let E := {x | A x = R x}
  have hbad : μ.real Eᶜ ≤ δ := by rw [probReal_compl_eq_one_sub .of_discrete]; linarith
  calc
    _ ≤ ∫ x, falseDiscoveryProportion H0 (R x) + Eᶜ.indicator 1 x ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      by_cases hx : A x = R x
      · simp [E, hx]
      · simp only [Set.indicator_of_mem (show x ∈ Eᶜ from hx), Pi.one_apply]
        exact (falseDiscoveryProportion_le_one H0 _).trans
          (le_add_of_nonneg_left (falseDiscoveryProportion_nonneg H0 _))
    _ ≤ _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_indicator_one .of_discrete]
      exact add_le_add_right hbad _

/-- **Adaptive Monte Carlo multiple testing recovers the full-MC BH discoveries.**
For `m, n > 0`, a nominal level `α ∈ [0,1]`, `γ > 1` and any `δ > 0`, AMT reveals uniformly
permuted finite Boolean pools in `L ≥ 1` geometric batches with cumulative sizes
`min(n, ⌈γ⌉ + … + ⌈γ^l⌉)`, where `L ≤ ⌈log(n+1)/log γ⌉ + 1` and each pool would be exhausted
if sampled through batch `L`; the procedure can stop earlier. For every fixed pool, hypothesis and
batch `1 ≤ l ≤ L`, each one-sided confidence error, `P(p_i < lower)` and `P(upper < p_i)` over the
reveal order, is at most `δ/(2mL)`. The bounds use only the hypothesis, the batch and the revealed
positive count, satisfy `0 ≤ lower ≤ upper ≤ 1`, start at `[0,1]`, and become exact at exhaustion.

Then AMT ends with no uncertain hypothesis and with its rank equal to the number of lower bounds
at most `α * rank / m`. For every fixed pool it returns exactly `bhRejections α` of the add-one
full-Monte-Carlo p-values with probability at least `1 - δ` over the reveal order; the same
bound holds for every probability law of the pool, with the reveal order independent of it, and
conditionally on every full-Monte-Carlo p-value vector of positive probability. If moreover the
full-Monte-Carlo p-values are measurable and independent under the pool law and those of the
true nulls `H0` are valid (super-uniform), the false discovery rate is at most
`α * |H0| / m + δ`.

Source: M. J. Zhang, J. Zou and D. Tse, "Adaptive Monte Carlo Multiple Testing via
Multi-Armed Bandits", PMLR 97 (ICML 2019), 7512–7522, Section 2, Algorithm 1, Section 3.1,
Theorem 1 and Remark 1, https://proceedings.mlr.press/v97/zhang19t.html;
https://doi.org/10.48550/arXiv.1902.00197. -/
public theorem amt_recovers_fullMonteCarlo_bh (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (α γ δ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ : 1 < γ) (hδ : 0 < δ)
    (L : ℕ) (hL : 0 < L)
    (hlog : L ≤ Nat.ceil (Real.log (n + 1 : ℕ) / Real.log γ) + 1)
    (hfull : sampleCount γ n L = n) (bounds : ConfidenceBounds m)
    (hordered : ∀ i l k, l ≤ L → k ≤ sampleCount γ n l →
      0 ≤ (bounds i l k).1 ∧ (bounds i l k).1 ≤ (bounds i l k).2 ∧
        (bounds i l k).2 ≤ 1)
    (hlower : ∀ (B : SamplePool m n) (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ L →
      (revealLaw m n).real {σ | fullMonteCarloPValue B i < (interval γ bounds B σ i l).1}
        ≤ δ / (2 * m * L))
    (hupper : ∀ (B : SamplePool m n) (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ L →
      (revealLaw m n).real {σ | (interval γ bounds B σ i l).2 < fullMonteCarloPValue B i}
        ≤ δ / (2 * m * L)) :
    (∀ (B : SamplePool m n) (σ : RevealOrder m n),
      let st := amtFinalState α γ L bounds B σ
      let c := stateBounds γ bounds B σ st
      uncertain α c st.rank = ∅ ∧ st.rank = numBelow (fun i => (c i).1) (α * st.rank / m)) ∧
    (∀ B : SamplePool m n,
      1 - δ ≤ (revealLaw m n).real
        {σ | amtRejections α γ L bounds B σ = bhRejections α (fullMonteCarloPValue B)}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      1 - δ ≤ (ν.prod (revealLaw m n)).real
        {x | amtRejections α γ L bounds x.1 x.2 =
          bhRejections α (fullMonteCarloPValue x.1)}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      ∀ p : Fin m → ℝ,
      ν {B | fullMonteCarloPValue B = p} ≠ 0 →
      1 - δ ≤ ((ν.prod (revealLaw m n))[|{x | fullMonteCarloPValue x.1 = p}]).real
        {x | amtRejections α γ L bounds x.1 x.2 = bhRejections α p}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      (∀ i, Measurable fun B : SamplePool m n => fullMonteCarloPValue B i) →
      iIndepFun (fun i B => fullMonteCarloPValue B i) ν →
      ∀ H0 : Finset (Fin m),
      (∀ i ∈ H0, IsValidPValue ν (fun B => fullMonteCarloPValue B i)) →
      ∫ x, falseDiscoveryProportion H0 (amtRejections α γ L bounds x.1 x.2)
          ∂(ν.prod (revealLaw m n)) ≤ α * H0.card / m + δ) := by
  classical
  let μ := revealLaw m n
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (uniformOn Set.univ))
  let : DiscreteMeasurableSpace (RevealOrder m n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let A := amtRejections (n := n) α γ L bounds
  let R (B : SamplePool m n) := bhRejections α (fullMonteCarloPValue B)
  have fixed (B : SamplePool m n) : 1 - δ ≤ μ.real {σ | A B σ = R B} :=
    fixedPool_recovery hα₀ hm hn hL hδ.le hlog hfull (geometric_exhaustion hn hγ) bounds
      (fun i l k hl hk => (hordered i l k hl hk).2.1) B
      (fun i l h1 hl => hlower B i l h1 (hl.le.trans (min_le_left _ _)))
      (fun i l h1 hl => hupper B i l h1 (hl.le.trans (min_le_left _ _)))
  have joint (ν : Measure (SamplePool m n)) [IsProbabilityMeasure ν] :
      1 - δ ≤ (ν.prod μ).real {x | A x.1 x.2 = R x.1} :=
    prod_success ν μ _ (Filter.Eventually.of_forall fixed)
  refine ⟨?_, fixed, fun ν _ => joint ν, ?_, ?_⟩
  · intro B σ
    obtain ⟨_, _, _, hr, hu⟩ := finalState_spec hα₀ hn hfull bounds B σ (Nat.zero_le m)
      (fun _ _ => Nat.zero_le _)
    exact ⟨hu, hr⟩
  · intro ν hν p hp
    let S := {B : SamplePool m n | fullMonteCarloPValue B = p}
    have hS : {x : SamplePool m n × RevealOrder m n | fullMonteCarloPValue x.1 = p} =
        S ×ˢ Set.univ := by ext; simp [S]
    have hcond : (ν.prod μ)[|S ×ˢ Set.univ] = (ν[|S]).prod μ := by
      simp [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ]
    change 1 - δ ≤ ((ν.prod μ)[|_]).real {x | A x.1 x.2 = bhRejections α p}
    rw [hS, hcond]
    have : IsProbabilityMeasure ν[|S] := cond_isProbabilityMeasure hp
    apply prod_success
    filter_upwards [ae_cond_mem (μ := ν) (s := S) .of_discrete] with B hB
    change fullMonteCarloPValue B = p at hB
    rw [← hB]
    exact fixed B
  · intro ν hν hp hindep H0 hnull
    refine (fdp_transfer (ν.prod μ) H0 (fun x => A x.1 x.2) (fun x => R x.1) (joint ν)).trans ?_
    rw [integral_fun_fst (fun B => falseDiscoveryProportion H0 (R B)), probReal_univ, one_smul]
    exact add_le_add_left (fullMonteCarlo_bh_fdr_le ν α hα₀ hα₁ hp hindep H0 hnull) δ

end WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted
