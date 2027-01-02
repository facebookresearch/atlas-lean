/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Probability.ConditionalProbability

/-!
# Extinction and explosion of nonnegative processes

A uniform lower bound on extinction probabilities conditional on small size yields a
limit in probability. Conditioning also on the number of earlier small observations
yields an almost sure dichotomy. Time starts at zero throughout.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma mul_prob_le_inter {A B : Set Ω} (hA : MeasurableSet A) {δ : ℝ≥0}
    (h : 0 < μ A → (δ : ℝ≥0∞) ≤ μ[B | A]) : (δ : ℝ≥0∞) * μ A ≤ μ (A ∩ B) := by
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · simp [h0]
  rw [← cond_mul_eq_inter hA]
  exact mul_le_mul_left (h (pos_iff_ne_zero.mpr h0)) _

-- The part of B n in the union can only come from events not yet observed by n.
private lemma tendsto_prob_zero {E B : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hm : Monotone E) (hd : ∀ n, B n ⊆ (E n)ᶜ) {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ n, (δ : ℝ≥0∞) * μ (B n) ≤ μ (B n ∩ ⋃ r, E r)) :
    Tendsto (fun n => μ (B n)) atTop (𝓝 0) := by
  have h0 : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hδ.ne'
  have ht : Tendsto (fun n => μ ((⋃ r, E r) \ E n)) atTop (𝓝 0) := by
    have ha : Antitone (fun n => (⋃ r, E r) \ E n) :=
      fun _ _ hij => sdiff_subset_sdiff_right (hm hij)
    have hl := tendsto_measure_iInter_atTop (μ := μ)
      (fun i => ((MeasurableSet.iUnion hE).diff (hE i)).nullMeasurableSet) ha
      ⟨0, measure_ne_top _ _⟩
    simpa only [← sdiff_iUnion, sdiff_self, measure_empty, Function.comp_def] using hl
  have hu := ENNReal.Tendsto.const_mul (a := (δ : ℝ≥0∞)⁻¹) ht
    (Or.inr (ENNReal.inv_ne_top.mpr h0))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => zero_le) fun n => ?_
  calc
    μ (B n) = (δ : ℝ≥0∞)⁻¹ * (δ * μ (B n)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top, one_mul]
    _ ≤ _ := by
      apply mul_le_mul_right
      exact (h n).trans (measure_mono fun _ hx => ⟨hx.2, hd n hx.1⟩)

/-- For increasing measurable events $E_n$ on a probability space, let $E$ be their union.
If $P(E \mid E_n^c)$ has a common positive lower bound for all $n$ with $P(E_n^c)>0$,
then $P(E)=1$.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§2, Lemma 1)][steel2014extinction] (not read; unverified). -/
public theorem prob_iUnion_eq_one_of_cond_ge {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hm : Monotone E) {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ n, 0 < μ (E n)ᶜ → (δ : ℝ≥0∞) ≤ μ[⋃ r, E r | (E n)ᶜ]) :
    μ (⋃ r, E r) = 1 := by
  have ht := tendsto_prob_zero (B := fun n => (E n)ᶜ) hE hm (fun _ => Subset.rfl) hδ
    (fun n => mul_prob_le_inter (hE n).compl (h n))
  apply (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE)).mp
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun i =>
    measure_mono (compl_subset_compl.mpr (subset_iUnion E i)))) (zero_le)

/-- Let $E_n$ be increasing measurable events on a probability space, indexed from zero.
Their union has probability one if and only if at least one of the following holds:
$P(E_0)=1$; some $P(E_{n+1}\mid E_n^c)=1$ with $P(E_n^c)>0$; or there are strictly
increasing indices $t_i$ with every $P(E_{t_i}^c)>0$ and
$\sum_{i\ge0}P(E_{t_{i+1}}\mid E_{t_i}^c)=\infty$.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§2, Lemma 1)][steel2014extinction] (not read; unverified). -/
public theorem prob_iUnion_eq_one_iff_cond {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hm : Monotone E) :
    μ (⋃ r, E r) = 1 ↔ μ (E 0) = 1 ∨
      (∃ n, 0 < μ (E n)ᶜ ∧ μ[E (n + 1) | (E n)ᶜ] = 1) ∨
      ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i, 0 < μ (E (t i))ᶜ) ∧
        ∑' i, μ[E (t (i + 1)) | (E (t i))ᶜ] = ∞ := by
  have hU := MeasurableSet.iUnion hE
  constructor
  · intro hu
    by_cases hex : ∃ n, μ (E n)ᶜ = 0
    · classical
      have hz := Nat.find_spec hex
      cases he : Nat.find hex with
      | zero => exact .inl ((prob_compl_eq_zero_iff (hE 0)).mp (he ▸ hz))
      | succ n =>
        have hn := Nat.find_min hex (show n < Nat.find hex by rw [he]; exact Nat.lt_succ_self n)
        have := cond_isProbabilityMeasure hn
        refine .inr (.inl ⟨n, pos_iff_ne_zero.mpr hn, ?_⟩)
        exact (prob_compl_eq_zero_iff (hE (n + 1))).mp (cond_absolutelyContinuous (he ▸ hz))
    have hp (n) : μ (E n)ᶜ ≠ 0 := fun hn => hex ⟨n, hn⟩
    -- After each selected time we can capture at least half the remaining mass.
    have step (n) : ∃ j, n < j ∧ 1 / 2 < μ[E j | (E n)ᶜ] := by
      have := cond_isProbabilityMeasure (hp n)
      have hfull : μ[⋃ r, E r | (E n)ᶜ] = 1 := (prob_compl_eq_zero_iff hU).mp
        (cond_absolutelyContinuous ((prob_compl_eq_zero_iff hU).mpr hu))
      have ht := tendsto_measure_iUnion_atTop (μ := μ[|(E n)ᶜ]) hm
      rw [hfull] at ht
      exact ((eventually_gt_atTop n).and
        (ht.eventually_const_lt (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))).exists
    choose f hf using step
    let t : ℕ → ℕ := Nat.rec 0 fun _ j => f j
    refine .inr (.inr ⟨t, strictMono_nat_of_lt_succ (fun i => (hf (t i)).1),
      fun i => pos_iff_ne_zero.mpr (hp _), ?_⟩)
    apply top_unique
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (ENNReal.half_pos one_ne_zero).ne']
    exact tsum_le_tsum fun i => (hf (t i)).2.le
  · rintro (h0 | ⟨n, hn, hc⟩ | ⟨t, ht, _, hs⟩)
    · exact le_antisymm prob_le_one (h0 ▸ measure_mono (subset_iUnion E 0))
    · have := cond_isProbabilityMeasure hn.ne'
      have hz := (prob_compl_eq_zero_iff (hE (n + 1))).mpr hc
      have hi := cond_mul_eq_inter (hE n).compl (E (n + 1))ᶜ μ
      rw [hz, zero_mul] at hi
      apply (prob_compl_eq_zero_iff hU).mp
      exact measure_mono_null (subset_inter (compl_subset_compl.mpr (subset_iUnion E n))
        (compl_subset_compl.mpr (subset_iUnion E (n + 1)))) hi.symm
    · apply (prob_compl_eq_zero_iff hU).mp
      by_contra hne
      -- A positive mass outside the union would make the disjoint increments sum to infinity.
      let D := fun i => (E (t i))ᶜ ∩ E (t (i + 1))
      have hd : Pairwise (Function.onFun Disjoint D) := by
        intro i j hij
        apply disjoint_left.mpr
        intro ω hi hj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hj.1 (hm (ht.monotone hlt) hi.2)
        · exact hi.1 (hm (ht.monotone hgt) hj.2)
      have hle : ∞ ≤ μ (⋃ i, D i) := by
        rw [measure_iUnion hd (fun i => (hE _).compl.inter (hE _)),
          ← ENNReal.top_mul hne, ← hs, ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun i => ?_
        dsimp only [D]
        rw [← cond_mul_eq_inter (hE _).compl]
        exact mul_le_mul_right (measure_mono (compl_subset_compl.mpr (subset_iUnion E _))) _
      exact measure_ne_top _ _ (top_unique hle)

namespace PopulationProcess

variable {X : ℕ → Ω → ℝ≥0}

/-- Let $X_n$ be nonnegative random variables on a probability space, bounded by $M$
and absorbing at zero. Suppose the probability of ever hitting zero given $X_n\ne0$
is at least a fixed $δ>0$ whenever $P(X_n\ne0)>0$. Almost surely all sufficiently
late observations are zero. The bound $M$ is retained for the bounded population
statement but is not needed for this conclusion.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§2, Corollary 2)][steel2014extinction] (not read; unverified). -/
public theorem ae_eventually_zero_of_cond_ge (hX : ∀ n, Measurable (X n))
    (habs : ∀ ω i j, i ≤ j → X i ω = 0 → X j ω = 0) {M : ℝ≥0} (_hM : ∀ n ω, X n ω ≤ M)
    {δ : ℝ≥0} (hδ : 0 < δ) (h : ∀ n, 0 < μ {ω | X n ω ≠ 0} →
      (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ≠ 0}]) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω = 0 := by
  have hE : ∀ n, MeasurableSet {ω | X n ω = 0} :=
    fun n => measurableSet_eq_fun (hX n) measurable_const
  have hp := prob_iUnion_eq_one_of_cond_ge hE (fun i j hij ω => habs ω i j hij) hδ h
  apply ae_iff.mpr
  refine measure_mono_null ?_ ((prob_compl_eq_zero_iff (MeasurableSet.iUnion hE)).mpr hp)
  intro ω hω he
  obtain ⟨i, hi⟩ := mem_iUnion.mp he
  exact hω ((eventually_ge_atTop i).mono fun j hj => habs ω i j hj hi)

/-- Let $X_n$ be nonnegative random variables on a probability space, absorbing at zero.
For each real $m\ge1$, suppose the probability of ever reaching zero given $0<X_n\le m$
has a positive lower bound independent of $n$, ignoring null conditioning events.
Then $P(X_n=0\text{ or } X_n>m)$ tends to one for each nonnegative real $m$.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§3, Propositions 1 and 2)][steel2014extinction] (not read; unverified). -/
public theorem tendsto_prob_zero_or_gt (hX : ∀ n, Measurable (X n))
    (habs : ∀ ω i j, i ≤ j → X i ω = 0 → X j ω = 0)
    (h : ∀ m : ℝ≥0, 1 ≤ m → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, 0 < μ {ω | X n ω ∈ Ioc 0 m} →
      (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ∈ Ioc 0 m}]) (m : ℝ≥0) :
    Tendsto (fun n => μ {ω | X n ω = 0 ∨ m < X n ω}) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hc⟩ := h (max 1 m) (le_max_left _ _)
  have ht := tendsto_prob_zero (E := fun n => {ω | X n ω = 0})
    (B := fun n => {ω | X n ω ∈ Ioc 0 (max 1 m)})
    (fun n => measurableSet_eq_fun (hX n) measurable_const)
    (fun i j hij ω => habs ω i j hij) (fun _ _ hx => hx.1.ne') hδ
    (fun n => mul_prob_le_inter (hX n measurableSet_Ioc) (hc n))
  have hu := ENNReal.Tendsto.sub (a := 1) tendsto_const_nhds ht (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds ?_ (fun _ => prob_le_one)
  intro n
  dsimp only
  rw [← prob_compl_eq_one_sub (s := {ω | X n ω ∈ Ioc 0 (max 1 m)}) (hX n measurableSet_Ioc)]
  apply measure_mono
  intro ω hω
  exact or_iff_not_imp_left.mpr fun hn => lt_of_not_ge fun hle =>
    hω ⟨pos_iff_ne_zero.mpr hn, hle.trans (le_max_right _ _)⟩

private lemma measurable_count_le (hX : ∀ n, Measurable (X n)) (m : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => Nat.count (fun i => X i ω ≤ m) n) := by
  induction n with
  | zero => simp only [Nat.count_zero]; exact measurable_const
  | succ n ih =>
    simp only [Nat.count_succ]
    exact ih.add (Measurable.ite (measurableSet_le (hX n) measurable_const)
      measurable_const measurable_const)

-- Group the possible times of visit k + 1. On survival every infinite sequence of
-- visits realizes every k, but the mass of this union tends to zero as k grows.
private lemma ae_eventually_gt_of_survival (hX : ∀ n, Measurable (X n))
    (habs : ∀ ω i j, i ≤ j → X i ω = 0 → X j ω = 0) (m : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ n k : ℕ, let A := {ω | X n ω ∈ Ioc 0 m ∧ Nat.count (fun i => X i ω ≤ m) n = k}
      0 < μ A → (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | A]) :
    ∀ᵐ ω ∂μ, (∀ i, X i ω ≠ 0) → ∀ᶠ n in atTop, m < X n ω := by
  let A := fun k n : ℕ => {ω | X n ω ∈ Ioc 0 m ∧ Nat.count (fun i => X i ω ≤ m) n = k}
  have hA (k n) : MeasurableSet (A k n) :=
    (hX n measurableSet_Ioc).inter (measurableSet_eq_fun (measurable_count_le hX m n)
      measurable_const)
  have hd (k) : Pairwise (Function.onFun Disjoint (A k)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro ω hi hj
    have eq (n) (hn : ω ∈ A k n) : Nat.nth (fun r => X r ω ≤ m) k = n := by
      rw [← hn.2]
      exact Nat.nth_count (p := fun r => X r ω ≤ m) hn.1.2
    exact hij ((eq i hi).symm.trans (eq j hj))
  let E := fun n => {ω | X n ω = 0}
  have hE (n) : MeasurableSet (E n) := measurableSet_eq_fun (hX n) measurable_const
  have ht : Tendsto (fun k => μ (⋃ n, A k n)) atTop (𝓝 0) := by
    refine tendsto_prob_zero hE (fun i j hij ω => habs ω i j hij) ?_ hδ ?_
    · intro k ω hw hk
      obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      have hkn : k ≤ n := hn.2 ▸ Nat.count_le (fun i => X i ω ≤ m) (n := n)
      exact hn.1.1.ne' (habs ω k n hkn hk)
    · intro k
      rw [measure_iUnion (hd k) (hA k), iUnion_inter,
        measure_iUnion (fun i j hij => (hd k hij).mono inter_subset_left inter_subset_left)
          (fun n => (hA k n).inter (MeasurableSet.iUnion hE)), ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun n => mul_prob_le_inter (hA k n) (h n k)
  have hnull : μ (⋂ k, ⋃ n, A k n) = 0 :=
    le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun k =>
      measure_mono (iInter_subset _ k))) zero_le
  refine ae_iff.mpr (measure_mono_null ?_ hnull)
  intro ω hw
  change ¬((∀ i, X i ω ≠ 0) → ∀ᶠ n in atTop, m < X n ω) at hw
  obtain ⟨hs, hf⟩ := not_imp.mp hw
  have hi : (Set.ofPred (fun i => X i ω ≤ m)).Infinite := by
    apply Nat.frequently_atTop_iff_infinite.mp
    exact fun he => hf (he.mono fun _ hn => lt_of_not_ge hn)
  exact mem_iInter.mpr fun k => mem_iUnion.mpr ⟨_,
    ⟨pos_iff_ne_zero.mpr (hs _), Nat.nth_mem_of_infinite hi k⟩, Nat.count_nth_of_infinite hi k⟩

/-- **Extended extinction–explosion dichotomy.** Let $X_n$ be nonnegative random variables
on a probability space, with zero absorbing. Time $n=0$ denotes the first observation.
For each real $m\ge1$, assume a positive lower bound on the conditional probability of
ever hitting zero given $0<X_n\le m$ and exactly $k$ earlier observations at most $m$.
The bound is uniform in $n,k$ and applies only to events of positive probability.
Almost surely the sizes tend to infinity or are eventually zero.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§4, Theorem 3)][steel2014extinction] (not read; unverified). -/
public theorem ae_tendsto_or_eventually_zero (hX : ∀ n, Measurable (X n))
    (habs : ∀ ω i j, i ≤ j → X i ω = 0 → X j ω = 0)
    (h : ∀ m : ℝ≥0, 1 ≤ m → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n k : ℕ,
      let A := {ω | X n ω ∈ Ioc 0 m ∧ Nat.count (fun i => X i ω ≤ m) n = k}
      0 < μ A → (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | A]) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop atTop ∨ ∀ᶠ n in atTop, X n ω = 0 := by
  have ht (k : ℕ) : ∀ᵐ ω ∂μ, (∀ i, X i ω ≠ 0) → ∀ᶠ n in atTop, (k : ℝ≥0) + 1 < X n ω := by
    obtain ⟨δ, hδ, hc⟩ := h (k + 1) (le_add_self)
    exact ae_eventually_gt_of_survival hX habs _ hδ hc
  filter_upwards [ae_all_iff.mpr ht] with ω hω
  by_cases hs : ∀ i, X i ω ≠ 0
  · left
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt b
    exact (hω k hs).mono fun _ hn => hk.le.trans (le_self_add.trans hn.le)
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    exact Or.inr ((eventually_ge_atTop i).mono fun j hj => habs ω i j hj hi)

end PopulationProcess
end ProbabilityTheory
