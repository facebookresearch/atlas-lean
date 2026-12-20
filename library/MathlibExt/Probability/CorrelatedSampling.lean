/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.FiniteTransport

/-!
# Shared-seed correlated sampling

Each party uses the same seed but tests membership only in its own acceptance region. If the
first point in the union is in the intersection, both parties select that point. This sufficient
condition need not be necessary for agreement of the *labels* of the selected points.

## References

* Thomas Holenstein, *Parallel Repetition: Simplifications and the No-Signaling Case*,
  Theory of Computing 5 (2009), 141–172, doi:10.4086/toc.2009.v005a008, proof of Lemma 5.2
  and Figure 1. The result here isolates the two-law calculation in that proof, not the
  published embedding lemma.
* Andrei Z. Broder, Steven C. Glassman, Mark S. Manasse, and Geoffrey Zweig,
  *Syntactic clustering of the Web*, Computer Networks and ISDN Systems 29 (1997), 1157–1166,
  [Section 3](https://cadmo.ethz.ch/education/lectures/FS18/SDBS/papers/broder.pdf).
  Taking one minimum under a uniform permutation gives the exact min-wise cell-collision
  probability $|A ∩ B| / |A ∪ B|$ for nonempty cell sets $A$ and $B$. The finite sampler applies
  this construction to the parties' cells; their labels can also agree when the cells differ.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval
open MathlibExt.Probability.FiniteStatisticalDistance (sum_min_eq_one_sub_tvDist)
open MathlibExt.Probability.FiniteTransport (tvDist_nonneg)

namespace MathlibExt.Probability.CorrelatedSampling

variable {β : Type*}

open Classical in
/-- Select the first point of the sequence in `s`, or `none` if the sequence never enters `s`. -/
noncomputable def firstHit (s : Set β) (z : ℕ → β) : Option β :=
  if h : ∃ n, z n ∈ s then some (z (Nat.find h)) else none

lemma firstHit_eq_none_iff {s : Set β} {z : ℕ → β} :
    firstHit s z = none ↔ ¬ ∃ n, z n ∈ s := by
  classical
  by_cases h : ∃ n, z n ∈ s <;> simp [firstHit, h]

lemma firstHit_eq_some_iff {s : Set β} {z : ℕ → β} {b : β} :
    firstHit s z = some b ↔ ∃ n, z n ∈ s ∧ (∀ i < n, z i ∉ s) ∧ z n = b := by
  classical
  by_cases h : ∃ n, z n ∈ s
  · rw [firstHit, dite_eq_left h, Option.some.injEq]
    constructor
    · exact fun hb ↦ ⟨Nat.find h, Nat.find_spec h, fun _ hi ↦ Nat.find_min h hi, hb⟩
    · rintro ⟨n, hn, hmin, rfl⟩
      rw [(Nat.find_eq_iff _).2 ⟨hn, hmin⟩]
  · rw [firstHit, dite_eq_right h]
    constructor
    · exact fun hb ↦ by cases hb
    · rintro ⟨n, hn, _⟩
      exact (h ⟨n, hn⟩).elim

private lemma firstHit_of_firstHit_union {s t : Set β} {z : ℕ → β} {b : β}
    (h : firstHit (s ∪ t) z = some b) (hb : b ∈ s ∩ t) :
    firstHit s z = some b ∧ firstHit t z = some b := by
  obtain ⟨n, -, hmin, rfl⟩ := firstHit_eq_some_iff.mp h
  exact ⟨firstHit_eq_some_iff.mpr ⟨n, hb.1, fun i hi h ↦ hmin i hi (Or.inl h), rfl⟩,
    firstHit_eq_some_iff.mpr ⟨n, hb.2, fun i hi h ↦ hmin i hi (Or.inr h), rfl⟩⟩

/-- The law of an infinite stream of independent draws from the point law `μ`. -/
@[expose] noncomputable def iidSeed [MeasurableSpace β] (μ : Measure β) : Measure (ℕ → β) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ)

instance [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidSeed μ) := by
  unfold iidSeed
  infer_instance

/-- Seeds on which no point before index `n` belongs to `s` and point `n` belongs to `t`. -/
private def hitAt (s t : Set β) (n : ℕ) : Set (ℕ → β) :=
  {z | (∀ i < n, z i ∉ s) ∧ z n ∈ t}

private lemma hitAt_eq_pi (s t : Set β) (n : ℕ) :
    hitAt s t n = (↑(Finset.range (n + 1)) : Set ℕ).pi (fun i ↦ if i = n then t else sᶜ) := by
  ext z
  constructor
  · rintro ⟨hmin, hn⟩ i hi
    simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hi
    rcases hi.eq_or_lt with rfl | hi
    · simp [hn]
    · simp [hi.ne, hmin i hi]
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [hi.ne] using h i (Finset.mem_range.mpr (hi.trans (Nat.lt_succ_self n)))
    · simpa using h n (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma measurableSet_hitAt [MeasurableSpace β] {s t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (n : ℕ) : MeasurableSet (hitAt s t n) := by
  rw [hitAt_eq_pi]
  refine (measurableSet_pi (Finset.finite_toSet _).countable).mpr (Or.inl ?_)
  intro i _
  split_ifs <;> first | exact ht | exact hs.compl

private lemma hitAt_disjoint {s t : Set β} (hts : t ⊆ s) :
    Pairwise (fun n m ↦ Disjoint (hitAt s t n) (hitAt s t m)) := by
  intro n m hne
  rw [Set.disjoint_left]
  intro z hn hm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hm.1 n hlt (hts hn.2)
  · exact hn.1 m hlt (hts hm.2)

private lemma iidSeed_hitAt [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    {s t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) (n : ℕ) :
    iidSeed μ (hitAt s t n) = μ t * μ sᶜ ^ n := by
  rw [hitAt_eq_pi, iidSeed, Measure.infinitePi_pi, Finset.prod_range_succ, ite_eq_left rfl,
    mul_comm]
  · congr 1
    have h (i) (hi : i ∈ Finset.range n) : μ (if i = n then t else sᶜ) = μ sᶜ :=
      by simp [(Finset.mem_range.mp hi).ne]
    rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]
  · intro i _
    split_ifs <;> first | exact ht | exact hs.compl

private lemma firstHit_mem_eq_iUnion {s t : Set β} (hts : t ⊆ s) :
    {z | ∃ b ∈ t, firstHit s z = some b} = ⋃ n, hitAt s t n := by
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨n, -, hmin, rfl⟩ := firstHit_eq_some_iff.mp h
    exact ⟨n, hmin, hb⟩
  · rintro ⟨n, hmin, hn⟩
    exact ⟨z n, hn, firstHit_eq_some_iff.mpr ⟨n, hts hn, hmin, rfl⟩⟩

/-- The first point in a measurable region `s` of positive mass has the one-draw law conditioned
on `s`: it lies in a measurable subset `t` with probability `μ t / μ s`. -/
theorem iidSeed_firstHit_mem [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    {s t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    iidSeed μ {z | ∃ b ∈ t, firstHit s z = some b} = μ t / μ s := by
  rw [firstHit_mem_eq_iUnion hts, measure_iUnion (hitAt_disjoint hts)
    (measurableSet_hitAt hs ht)]
  simp only [iidSeed_hitAt μ hs ht, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    prob_compl_eq_one_sub hs, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := μ)),
    div_eq_mul_inv]

private lemma measurableSet_firstHit_mem [MeasurableSpace β] {s t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    MeasurableSet {z | ∃ b ∈ t, firstHit s z = some b} := by
  rw [firstHit_mem_eq_iUnion hts]
  exact MeasurableSet.iUnion (measurableSet_hitAt hs ht)

private lemma noHit_eq_compl {s : Set β} :
    {z | firstHit s z = none} = {z | ∃ b ∈ s, firstHit s z = some b}ᶜ := by
  ext z
  classical
  by_cases h : ∃ n, z n ∈ s
  · simp [firstHit, h, Nat.find_spec h]
  · simpa [firstHit, h] using (not_exists.mp h)

/-- A positive-mass region is hit almost surely; a default value used on no-hit seeds cannot
change the output law. -/
theorem iidSeed_noHit [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    {s : Set β} (hs : MeasurableSet s) (hμ : μ s ≠ 0) :
    iidSeed μ {z | firstHit s z = none} = 0 := by
  rw [noHit_eq_compl, prob_compl_eq_one_sub (measurableSet_firstHit_mem hs hs Subset.rfl),
    iidSeed_firstHit_mem μ hs hs Subset.rfl, ENNReal.div_self hμ (measure_ne_top μ s), tsub_self]

private lemma firstHit_mem_of_eq_some {s : Set β} {z : ℕ → β} {b : β}
    (h : firstHit s z = some b) : b ∈ s := by
  obtain ⟨n, hn, -, rfl⟩ := firstHit_eq_some_iff.mp h
  exact hn

private lemma toReal_disagreement_le {Ω α : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f g : Ω → α) {good : Set Ω}
    (hgood : MeasurableSet good) (heq : ∀ z ∈ good, f z = g z) :
    (ν {z | f z ≠ g z}).toReal ≤ 1 - (ν good).toReal := by
  calc
    (ν {z | f z ≠ g z}).toReal ≤ (ν goodᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz h ↦ hz (heq z h))
    _ = 1 - (ν good).toReal := by
      rw [prob_compl_eq_one_sub hgood,
        ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma one_sub_div_eq_tvBound {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - (1 - δ) / (1 + δ) = 2 * δ / (1 + δ) := by
  have hden : 1 + δ ≠ 0 := by positivity
  field_simp
  ring

private lemma sum_max_eq {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    ∑ a, max (p a) (q a) = 1 + MarkovMixing.tvDist p q := by
  have h (a : α) : min (p a) (q a) + max (p a) (q a) = p a + q a := min_add_max ..
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) (fun a _ ↦ h a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_min_eq_one_sub_tvDist hp hq,
    hp, hq] at hsum
  linarith

/-- The sharper correlated-sampling bound implies the bound by twice total variation. -/
theorem tvBound_le_twice_tv {α : Type*} [Fintype α] (p q : α → ℝ) :
    2 * MarkovMixing.tvDist p q / (1 + MarkovMixing.tvDist p q) ≤ 2 * MarkovMixing.tvDist p q :=
  div_le_self (mul_nonneg (by norm_num) (tvDist_nonneg p q)) (by linarith [tvDist_nonneg p q])

section Continuous

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]

/-- One uniform point of `α × [0,1]`, with independent uniform label and height. -/
@[expose] noncomputable def pointLaw (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure (α × I) := (PMF.uniformFintype α).toMeasure.prod volume

instance : IsProbabilityMeasure (pointLaw α) := by
  unfold pointLaw
  infer_instance

/-- The continuous shared seed. Its law does not take either party's probability vector
as input. -/
@[expose] noncomputable def continuousSeed (α : Type*)
    [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure (ℕ → α × I) :=
  iidSeed (pointLaw α)

instance : IsProbabilityMeasure (continuousSeed α) :=
  inferInstanceAs (IsProbabilityMeasure (iidSeed (pointLaw α)))

/-- The shared seed coordinates are independent, and each has the uniform point law. -/
theorem continuousSeed_iid :
    ProbabilityTheory.iIndepFun (fun n (z : ℕ → α × I) ↦ z n) (continuousSeed α) ∧
    ∀ n : ℕ, (continuousSeed α).map (fun z ↦ z n) = pointLaw α := by
  exact ⟨ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id),
    Measure.infinitePi_map_eval _⟩

/-- The region below a party's probability vector. Acceptance uses a strict inequality. -/
def below {α : Type*} (p : α → I) : Set (α × I) := {z | z.2 < p z.1}

private lemma measurableSet_below {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : α → I) : MeasurableSet (below p) :=
  measurableSet_lt measurable_snd ((Measurable.of_discrete (f := p)).comp measurable_fst)

private lemma below_inter {α : Type*} (p q : α → I) :
    below p ∩ below q = below (fun a ↦ min (p a) (q a)) := by
  ext z
  change (z.2 < p z.1 ∧ z.2 < q z.1) ↔ z.2 < min (p z.1) (q z.1)
  exact lt_min_iff.symm

private lemma below_union {α : Type*} (p q : α → I) :
    below p ∪ below q = below (fun a ↦ max (p a) (q a)) := by
  ext z
  change (z.2 < p z.1 ∨ z.2 < q z.1) ↔ z.2 < max (p z.1) (q z.1)
  exact lt_max_iff.symm

variable [DiscreteMeasurableSpace α]

private lemma pointLaw_below_label (p : α → I) (a : α) :
    pointLaw α (below p ∩ Prod.fst ⁻¹' {a}) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * ENNReal.ofReal (p a : ℝ) := by
  have heq : below p ∩ Prod.fst ⁻¹' {a} = {a} ×ˢ Iio (p a) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_Iio, below,
      mem_ofPred_eq]
    aesop
  rw [heq, pointLaw, Measure.prod_prod, unitInterval.volume_Iio,
    PMF.toMeasure_apply_singleton _ a (MeasurableSet.singleton _), PMF.uniformFintype_apply]

private lemma pointLaw_below (p : α → I) :
    (pointLaw α (below p)).toReal = (∑ a, (p a : ℝ)) / Fintype.card α := by
  classical
  have heq : below p = ⋃ a ∈ (Finset.univ : Finset α), below p ∩ Prod.fst ⁻¹' {a} := by
    ext z
    simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨z.1, hz, rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  rw [heq, measure_biUnion_finset, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  · simp_rw [pointLaw_below_label, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      fun a ↦ ENNReal.toReal_ofReal (p a).2.1]
    rw [← Finset.mul_sum, div_eq_inv_mul]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun z hz ha ↦ hab (hz.2.symm.trans ha.2)
  · exact fun a _ ↦ (measurableSet_below p).inter (measurable_fst (MeasurableSet.singleton a))

private lemma pointLaw_below_ne_zero (p : α → I) (hp : ∑ a, (p a : ℝ) = 1) :
    pointLaw α (below p) ≠ 0 := by
  intro h
  have H := pointLaw_below p
  rw [h, ENNReal.toReal_zero, hp] at H
  exact (one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero) H.symm)

/-- Return the first accepted label in the shared stream. The fixed value `d` is used only
when the stream never hits the party's region. For a normalized input this event is null. -/
noncomputable def continuousSample {α : Type*} (d : α) (p : α → I) (z : ℕ → α × I) : α :=
  ((firstHit (below p) z).map Prod.fst).getD d

/-- The continuous sampler returns the selected point's label when a hit exists. -/
lemma continuousSample_of_hit {α : Type*} {d : α} {p : α → I} {z : ℕ → α × I} {b : α × I}
    (h : firstHit (below p) z = some b) : continuousSample d p z = b.1 := by
  simp [continuousSample, h]

/-- On a stream with no hit, the continuous sampler returns the fixed default. -/
lemma continuousSample_of_noHit {α : Type*} (d : α) {p : α → I} {z : ℕ → α × I}
    (h : firstHit (below p) z = none) : continuousSample d p z = d := by
  simp [continuousSample, h]

lemma mem_below {α : Type*} {p : α → I} {z : α × I} : z ∈ below p ↔ z.2 < p z.1 := Iff.rfl

private lemma continuousSample_preimage {α : Type*} (d : α) (p : α → I) (s : Set α) :
    continuousSample d p ⁻¹' s =
      {z | ∃ b ∈ below p ∩ Prod.fst ⁻¹' s, firstHit (below p) z = some b} ∪
        {z | firstHit (below p) z = none ∧ d ∈ s} := by
  ext z
  cases h : firstHit (below p) z with
  | none => simp [continuousSample, h]
  | some b =>
    have hb := firstHit_mem_of_eq_some h
    simp only [mem_preimage, continuousSample, h, Option.map_some, Option.getD_some, mem_union,
      mem_ofPred_eq, Option.some.injEq, reduceCtorEq, false_and, or_false]
    exact ⟨fun hx ↦ ⟨b, ⟨hb, hx⟩, rfl⟩, fun ⟨_, hx, heq⟩ ↦ heq ▸ hx.2⟩

private lemma measurableSet_fallback {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (d : α) (p : α → I) (s : Set α) :
    MeasurableSet {z | firstHit (below p) z = none ∧ d ∈ s} := by
  classical
  by_cases hs : d ∈ s
  · simp only [hs, and_true, noHit_eq_compl]
    have h := measurableSet_below p
    exact (measurableSet_firstHit_mem h h Subset.rfl).compl
  · simp [hs]

/-- The continuous sampler is measurable in the shared seed. -/
theorem measurable_continuousSample {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (d : α) (p : α → I) : Measurable (continuousSample d p) := by
  intro s hs
  rw [continuousSample_preimage]
  have hp := measurableSet_below p
  exact (measurableSet_firstHit_mem hp (hp.inter (measurable_fst hs)) inter_subset_left).union
    (measurableSet_fallback d p s)

/-- The sampler almost surely finds a point for each normalized probability vector. -/
theorem continuousSeed_noHit (p : α → I) (hp : ∑ a, (p a : ℝ) = 1) :
    continuousSeed α {z | firstHit (below p) z = none} = 0 :=
  iidSeed_noHit (pointLaw α) (measurableSet_below p) (pointLaw_below_ne_zero p hp)

/-- Exact marginal of the continuous sampler, evaluated on a singleton. -/
theorem continuousSeed_marginal (d : α) (p : α → I) (hp : ∑ a, (p a : ℝ) = 1) (a : α) :
    ((continuousSeed α).map (continuousSample d p) {a}).toReal = (p a : ℝ) := by
  have hpmeas := measurableSet_below p
  have hnull : continuousSeed α {z | firstHit (below p) z = none ∧ d ∈ ({a} : Set α)} = 0 :=
    measure_mono_null (fun _ hz ↦ hz.1) (continuousSeed_noHit p hp)
  have hgood := measurableSet_firstHit_mem hpmeas
    (hpmeas.inter (measurable_fst (MeasurableSet.singleton a))) inter_subset_left
  rw [Measure.map_apply (measurable_continuousSample d p) (MeasurableSet.singleton a),
    continuousSample_preimage, union_comm, measure_union _ hgood, hnull, zero_add]
  swap
  · rw [Set.disjoint_left]
    rintro z hz ⟨b, -, hb⟩
    cases hb.symm.trans hz.1
  change (iidSeed (pointLaw α) _).toReal = _
  rw [iidSeed_firstHit_mem _ hpmeas (hpmeas.inter (measurable_fst (MeasurableSet.singleton a)))
    inter_subset_left, ENNReal.toReal_div, pointLaw_below_label, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (p a).2.1,
    pointLaw_below, hp]
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- For normalized probability vectors `p` and `q` on the same finite nonempty label set,
the first hit of the union of their acceptance regions lies in the intersection with probability
`(1 - δ) / (1 + δ)`, where `δ` is the total variation distance between `p` and `q`. -/
theorem continuousSeed_firstHit_inter (p q : α → I)
    (hp : ∑ a, (p a : ℝ) = 1) (hq : ∑ a, (q a : ℝ) = 1) :
    (continuousSeed α {z | ∃ b ∈ below p ∩ below q,
      firstHit (below p ∪ below q) z = some b}).toReal =
      (1 - MarkovMixing.tvDist (fun a ↦ (p a : ℝ)) (fun a ↦ (q a : ℝ))) /
        (1 + MarkovMixing.tvDist (fun a ↦ (p a : ℝ)) (fun a ↦ (q a : ℝ))) := by
  change (iidSeed (pointLaw α) _).toReal = _
  rw [iidSeed_firstHit_mem _ ((measurableSet_below p).union (measurableSet_below q))
    ((measurableSet_below p).inter (measurableSet_below q))
    (inter_subset_left.trans subset_union_left), ENNReal.toReal_div, below_inter, below_union,
    pointLaw_below, pointLaw_below]
  change ((∑ a, min (p a : ℝ) (q a : ℝ)) / _) / ((∑ a, max (p a : ℝ) (q a : ℝ)) / _) = _
  rw [sum_min_eq_one_sub_tvDist hp hq, sum_max_eq _ _ hp hq]
  exact div_div_div_cancel_right₀ (by exact_mod_cast Fintype.card_ne_zero) _ _

/-- **Continuous shared-seed correlated sampling.** For normalized probability vectors `p` and `q`
on the same finite nonempty label set, the two local outputs disagree with probability at most
`2 * δ / (1 + δ)`, where `δ` is the total variation distance between `p` and `q`. -/
theorem continuousSeed_disagreement_le (d : α) (p q : α → I)
    (hp : ∑ a, (p a : ℝ) = 1) (hq : ∑ a, (q a : ℝ) = 1) :
    let δ := MarkovMixing.tvDist (fun a ↦ (p a : ℝ)) (fun a ↦ (q a : ℝ))
    (continuousSeed α {z | continuousSample d p z ≠ continuousSample d q z}).toReal ≤
      2 * δ / (1 + δ) := by
  dsimp only
  have hgood := measurableSet_firstHit_mem ((measurableSet_below p).union (measurableSet_below q))
    ((measurableSet_below p).inter (measurableSet_below q))
    (inter_subset_left.trans subset_union_left)
  refine (toReal_disagreement_le _ _ _ hgood ?_).trans_eq ?_
  · rintro z ⟨b, hb, hh⟩
    obtain ⟨hp', hq'⟩ := firstHit_of_firstHit_union hh hb
    simp [continuousSample, hp', hq']
  · rw [continuousSeed_firstHit_inter p q hp hq, one_sub_div_eq_tvBound (tvDist_nonneg _ _)]

end Continuous

section Ranking

variable {β : Type*} [Fintype β]

/-- A ranking assigns the cells positions `0, …, card β - 1` bijectively. -/
abbrev Ranking (β : Type*) [Fintype β] := β ≃ Fin (Fintype.card β)

/-- The uniform law on all orderings of the entire cell type, with no dependence on an
acceptance set. -/
@[expose] noncomputable def rankingSeed (β : Type*) [Fintype β] [DecidableEq β] : PMF (Ranking β) :=
  letI : Nonempty (Ranking β) := ⟨Fintype.equivFin β⟩
  PMF.uniformFintype (Ranking β)

private def rankStream (r : Ranking β) (hβ : Nonempty β) (n : ℕ) : β :=
  r.symm ⟨n % Fintype.card β, Nat.mod_lt _ (@Fintype.card_pos β _ hβ)⟩

private lemma rankStream_at (r : Ranking β) (hβ : Nonempty β) (b : β) :
    rankStream r hβ (r b).val = b := by
  apply r.injective
  simp [rankStream, Nat.mod_eq_of_lt (r b).isLt]

private lemma rankStream_rank (r : Ranking β) (hβ : Nonempty β)
    {n : ℕ} (hn : n < Fintype.card β) : (r (rankStream r hβ n)).val = n := by
  simp [rankStream, Nat.mod_eq_of_lt hn]

private lemma rankStream_hits {s : Set β} (hs : s.Nonempty) (r : Ranking β) :
    ∃ n, rankStream r (hs.to_subtype.map Subtype.val) n ∈ s := by
  obtain ⟨b, hb⟩ := hs
  refine ⟨(r b).val, ?_⟩
  rwa [rankStream_at]

open Classical in
/-- Read a ranking until its first cell in `s`, using the same least-index rule as `firstHit`.
The hit exists in the initial traversal, so no default is necessary. -/
noncomputable def rankedFirst (s : Set β) (hs : s.Nonempty) (r : Ranking β) : s :=
  ⟨rankStream r (hs.to_subtype.map Subtype.val) (Nat.find (rankStream_hits hs r)),
    Nat.find_spec (rankStream_hits hs r)⟩

private lemma rankedFirst_firstHit (s : Set β) (hs : s.Nonempty) (r : Ranking β) :
    firstHit s (rankStream r (hs.to_subtype.map Subtype.val)) =
      some (rankedFirst s hs r).val := by
  classical
  rw [firstHit, dite_eq_left (rankStream_hits hs r)]
  rfl

private lemma rankedFirst_le (s : Set β) (hs : s.Nonempty) (r : Ranking β)
    (b : s) : r (rankedFirst s hs r).val ≤ r b.val := by
  classical
  let hβ := hs.to_subtype.map Subtype.val
  have hb : rankStream r hβ (r b.val).val ∈ s := by rw [rankStream_at]; exact b.property
  obtain ⟨n, -, hbefore, hhit⟩ := firstHit_eq_some_iff.mp (rankedFirst_firstHit s hs r)
  have hmin : n ≤ (r b.val).val := Nat.le_of_not_gt fun hlt ↦ hbefore _ hlt hb
  change (r (rankedFirst s hs r).val).val ≤ (r b.val).val
  rw [← hhit, rankStream_rank r hβ (hmin.trans_lt (r b.val).isLt)]
  exact hmin

/-- The least-ranked cell is characterized by its position among the accepted cells. -/
theorem rankedFirst_eq_iff (s : Set β) (hs : s.Nonempty) (r : Ranking β) (b : s) :
    rankedFirst s hs r = b ↔ ∀ a : s, r b.val ≤ r a.val := by
  constructor
  · rintro rfl a
    exact rankedFirst_le s hs r a
  · intro h
    exact Subtype.ext (r.injective (le_antisymm (rankedFirst_le s hs r b) (h _)))

open Classical in
private lemma rankedFirst_swap [DecidableEq β] (s : Set β) (hs : s.Nonempty)
    (a b : s) (r : Ranking β) :
    rankedFirst s hs (Equiv.equivCongr (Equiv.swap a.val b.val) (Equiv.refl _) r) = b ↔
      rankedFirst s hs r = a := by
  classical
  have hmem (x : β) (hx : x ∈ s) : Equiv.swap a.val b.val x ∈ s := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | exact a.property | exact b.property | exact hx
  simp only [rankedFirst_eq_iff, Equiv.equivCongr_apply_apply, Equiv.refl_apply,
    Equiv.symm_swap, Equiv.swap_apply_right]
  constructor
  · intro h x
    simpa only [Equiv.swap_apply_self] using h ⟨Equiv.swap a.val b.val x.val, hmem x.val x.2⟩
  · intro h x
    exact h ⟨Equiv.swap a.val b.val x.val, hmem x.val x.2⟩

/-- The first cell in a nonempty subset under a uniformly random full ordering is uniform
on that subset. -/
theorem rankingSeed_rankedFirst [DecidableEq β] (s : Set β) [Fintype s] (hs : s.Nonempty) :
    @PMF.map _ _ (rankedFirst s hs) (rankingSeed β) = @PMF.uniformFintype s _ hs.to_subtype := by
  classical
  let p := (rankingSeed β).map (rankedFirst s hs)
  have hconst (a b : s) : p a = p b := by
    let e : Ranking β ≃ Ranking β := Equiv.equivCongr (Equiv.swap a.val b.val) (Equiv.refl _)
    simp only [p, PMF.map_apply, tsum_fintype]
    refine Fintype.sum_equiv e _ _ (fun r ↦ ?_)
    have h := (rankedFirst_swap s hs a b r).eq
    rw [eq_comm (a := a), eq_comm (a := b), ← h]
    rfl
  ext a
  change p a = _
  have hsum : ∑ x, p x = 1 := (tsum_fintype _).symm.trans p.tsum_coe
  simp_rw [fun x ↦ hconst x a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [@PMF.uniformFintype_apply s _ hs.to_subtype]
  have h0 : (Fintype.card s : ℝ≥0∞) ≠ 0 := by
    let hne := hs.to_subtype
    exact_mod_cast (@Fintype.card_ne_zero s _ hne)
  have ht := ENNReal.natCast_ne_top (Fintype.card s)
  exact (ENNReal.mul_right_inj h0 ht).mp (hsum.trans (ENNReal.mul_inv_cancel h0 ht).symm)

/-- Under a uniformly random full ordering, the first cell in a nonempty set `s` belongs to
`t ⊆ s` with probability `card t / card s`. -/
theorem rankingSeed_rankedFirst_mem [DecidableEq β] (s t : Set β) [Fintype s] [Fintype t]
    (hs : s.Nonempty) (hts : t ⊆ s) :
    (rankingSeed β).toOuterMeasure {r | (rankedFirst s hs r).val ∈ t} =
      (Fintype.card t : ℝ≥0∞) / Fintype.card s := by
  classical
  let u : Set s := {a | a.val ∈ t}
  let _ : Fintype u := Fintype.ofFinite _
  have e : u ≃ t :=
    ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.val, hts a.2⟩, a.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  change (rankingSeed β).toOuterMeasure (rankedFirst s hs ⁻¹' u) = _
  rw [← PMF.toOuterMeasure_map_apply, rankingSeed_rankedFirst s hs,
    @PMF.toOuterMeasure_uniformFintype_apply s _ hs.to_subtype, Fintype.card_congr e]

private lemma rankedFirst_subset {s t : Set β} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s ⊆ t) (r : Ranking β) (h : (rankedFirst t ht r).val ∈ s) :
    (rankedFirst s hs r).val = (rankedFirst t ht r).val := by
  have hmin (a : s) : r (rankedFirst t ht r).val ≤ r a.val :=
    rankedFirst_le t ht r ⟨a.val, hst a.2⟩
  exact congrArg Subtype.val ((rankedFirst_eq_iff s hs r ⟨_, h⟩).2 hmin)

private lemma pmf_toReal_disagreement_le {Ω α : Type*} (ν : PMF Ω) (f g : Ω → α)
    {good : Set Ω} (heq : ∀ z ∈ good, f z = g z) :
    (ν.toOuterMeasure {z | f z ≠ g z}).toReal ≤ 1 - (ν.toOuterMeasure good).toReal := by
  let _ : MeasurableSpace Ω := ⊤
  have h (s : Set Ω) : ν.toMeasure s = ν.toOuterMeasure s :=
    ν.toMeasure_apply_eq_toOuterMeasure_apply (MeasurableSpace.measurableSet_top (s := s))
  simpa only [h] using
    toReal_disagreement_le ν.toMeasure f g (MeasurableSpace.measurableSet_top (s := good)) heq

end Ranking

section Finite

variable {α : Type*} [Fintype α] {L : ℕ}

/-- The `c a` cells below the integer height at each label `a`, clipped at height `L`. -/
def cells {α : Type*} {L : ℕ} (c : α → ℕ) : Set (α × Fin L) := {b | b.2.val < c b.1}

lemma mem_cells {α : Type*} {L : ℕ} {c : α → ℕ} {b : α × Fin L} :
    b ∈ cells c ↔ b.2.val < c b.1 := Iff.rfl

private lemma cells_nonempty (c : α → ℕ) (hL : 0 < L) (hc : ∑ a, c a = L) :
    (cells (L := L) c).Nonempty := by
  by_contra h
  have hz (a : α) : c a = 0 := by
    apply Nat.eq_zero_of_not_pos
    exact fun ha ↦ h ⟨(a, ⟨0, hL⟩), ha⟩
  simp [hz] at hc
  omega

private lemma count_le_total {c : α → ℕ} (hc : ∑ a, c a = L) (a : α) : c a ≤ L := by
  classical
  rw [← hc]
  exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (c b)) (Finset.mem_univ a)

/-- A party uses its own counts and the shared ordering of all cells. Positive total count
ensures that the scan always finds a cell, so no fallback is needed. -/
noncomputable def finiteSample (c : α → ℕ) (hL : 0 < L) (hc : ∑ a, c a = L)
    (r : Ranking (α × Fin L)) : α :=
  (rankedFirst (cells c) (cells_nonempty c hL hc) r).val.1

/-- The finite sampler returns the label of the least-ranked cell in its own acceptance set,
regardless of which proof of nonemptiness is used to describe that cell. -/
theorem finiteSample_eq_rankedFirst (c : α → ℕ) (hL : 0 < L) (hc : ∑ a, c a = L)
    (r : Ranking (α × Fin L)) (hs : (cells (L := L) c).Nonempty) :
    finiteSample c hL hc r = (rankedFirst (cells c) hs r).val.1 := by
  unfold finiteSample
  rfl

/-- Finite sampling returns a label with strictly positive count. -/
theorem finiteSample_count_pos (c : α → ℕ) (hL : 0 < L) (hc : ∑ a, c a = L)
    (r : Ranking (α × Fin L)) : 0 < c (finiteSample c hL hc r) :=
  Nat.zero_le _ |>.trans_lt (rankedFirst (cells c) (cells_nonempty c hL hc) r).property

private lemma cells_card (c : α → ℕ) (hc : ∀ a, c a ≤ L) [Fintype (cells (L := L) c)] :
    Fintype.card (cells (L := L) c) = ∑ a, c a := by
  let e : cells (L := L) c ≃ Σ a, Fin (c a) :=
    ⟨fun x ↦ ⟨x.val.1, ⟨x.val.2.val, x.2⟩⟩,
      fun x ↦ ⟨(x.1, ⟨x.2.val, x.2.isLt.trans_le (hc x.1)⟩), x.2.isLt⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]

private lemma cells_label_card {α : Type*} (c : α → ℕ) (a : α) (hc : c a ≤ L)
    [Fintype (cells (L := L) c ∩ Prod.fst ⁻¹' {a} : Set (α × Fin L))] :
    Fintype.card (cells (L := L) c ∩ Prod.fst ⁻¹' {a} : Set (α × Fin L)) = c a := by
  let e : (cells (L := L) c ∩ Prod.fst ⁻¹' {a} : Set (α × Fin L)) ≃ Fin (c a) :=
    { toFun := fun x ↦ ⟨x.val.2.val, by
        have ha : x.val.1 = a := x.2.2
        have hx : x.val.2.val < c x.val.1 := x.2.1
        rwa [ha] at hx⟩
      invFun := fun u ↦ ⟨(a, ⟨u.val, u.isLt.trans_le hc⟩), ⟨u.isLt, rfl⟩⟩
      left_inv := fun ⟨⟨b, u⟩, h⟩ ↦ by
        have hb : b = a := h.2
        subst b
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma cells_inter {α : Type*} (c d : α → ℕ) :
    cells (L := L) c ∩ cells d = cells (fun a ↦ min (c a) (d a)) := by
  ext b
  change (b.2.val < c b.1 ∧ b.2.val < d b.1) ↔ b.2.val < min (c b.1) (d b.1)
  exact lt_min_iff.symm

private lemma cells_union {α : Type*} (c d : α → ℕ) :
    cells (L := L) c ∪ cells d = cells (fun a ↦ max (c a) (d a)) := by
  ext b
  change (b.2.val < c b.1 ∨ b.2.val < d b.1) ↔ b.2.val < max (c b.1) (d b.1)
  exact lt_max_iff.symm

/-- Exact finite marginal: label `a` has probability `c a / L` under a uniform ordering of
all cells. -/
theorem finiteSeed_marginal [DecidableEq α] (c : α → ℕ) (hL : 0 < L) (hc : ∑ a, c a = L) (a : α) :
    ((rankingSeed (α × Fin L)).map (finiteSample c hL hc) a).toReal = (c a : ℝ) / L := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have heq : finiteSample c hL hc ⁻¹' ({a} : Set α) =
      {r | (rankedFirst (cells c) (cells_nonempty c hL hc) r).val ∈
        cells c ∩ Prod.fst ⁻¹' {a}} := by
    ext r
    exact ⟨fun ha ↦ ⟨(rankedFirst _ _ r).2, ha⟩, fun ha ↦ ha.2⟩
  rw [heq, rankingSeed_rankedFirst_mem _ _ _ inter_subset_left, cells_label_card c a
    (count_le_total hc a), cells_card c (count_le_total hc), hc, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]

private lemma cast_min_sum_div (c d : α → ℕ) :
    (∑ a, min (c a) (d a) : ℕ) / (L : ℝ) =
      ∑ a, min ((c a : ℝ) / L) ((d a : ℝ) / L) := by
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [div_eq_mul_inv, min_mul_of_nonneg _ _ (by positivity : 0 ≤ (L : ℝ)⁻¹)]

private lemma cast_max_sum_div (c d : α → ℕ) :
    (∑ a, max (c a) (d a) : ℕ) / (L : ℝ) =
      ∑ a, max ((c a : ℝ) / L) ((d a : ℝ) / L) := by
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity : 0 ≤ (L : ℝ)⁻¹)]

private lemma sum_counts_div (c : α → ℕ) (hL : 0 < L) (hc : ∑ a, c a = L) :
    ∑ a, (c a : ℝ) / L = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self (by positivity)]

/-- A union contains an accepted cell whenever the left input has positive total count. -/
lemma cells_union_nonempty {c d : α → ℕ} (hL : 0 < L) (hc : ∑ a, c a = L) :
    (cells (L := L) c ∪ cells d).Nonempty := (cells_nonempty c hL hc).mono subset_union_left

variable [DecidableEq α]

/-- In the finite sampler the first cell of the union belongs to the intersection with
probability `(1 - δ) / (1 + δ)`. Here `δ` is total variation between the normalized counts. -/
theorem finiteSeed_firstHit_inter (c d : α → ℕ) (hL : 0 < L)
    (hc : ∑ a, c a = L) (hd : ∑ a, d a = L) :
    let δ := MarkovMixing.tvDist (fun a ↦ (c a : ℝ) / L) (fun a ↦ (d a : ℝ) / L)
    ((rankingSeed (α × Fin L)).toOuterMeasure {r |
      (rankedFirst (cells c ∪ cells d) (cells_union_nonempty hL hc) r).val ∈
        cells c ∩ cells d}).toReal = (1 - δ) / (1 + δ) := by
  classical
  dsimp only
  rw [rankingSeed_rankedFirst_mem _ _ _ (inter_subset_left.trans subset_union_left),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hmin : Fintype.card (cells (L := L) c ∩ cells d : Set (α × Fin L)) =
      ∑ a, min (c a) (d a) := by
    calc
      _ = Fintype.card (cells (L := L) (fun a ↦ min (c a) (d a))) :=
        Fintype.card_congr' (congrArg Set.Elem (cells_inter c d))
      _ = _ := cells_card _ fun a ↦ (min_le_left _ _).trans (count_le_total hc a)
  have hmax : Fintype.card (cells (L := L) c ∪ cells d : Set (α × Fin L)) =
      ∑ a, max (c a) (d a) := by
    calc
      _ = Fintype.card (cells (L := L) (fun a ↦ max (c a) (d a))) :=
        Fintype.card_congr' (congrArg Set.Elem (cells_union c d))
      _ = _ := cells_card _ fun a ↦ max_le (count_le_total hc a) (count_le_total hd a)
  have hL' : (L : ℝ) ≠ 0 := by positivity
  rw [hmin, hmax, ← div_div_div_cancel_right₀ hL' (↑(∑ a, min (c a) (d a)))
    (↑(∑ a, max (c a) (d a))),
    cast_min_sum_div c d, cast_max_sum_div c d,
    sum_min_eq_one_sub_tvDist (sum_counts_div c hL hc) (sum_counts_div d hL hd),
    sum_max_eq _ _ (sum_counts_div c hL hc) (sum_counts_div d hL hd)]

/-- **Finite shared-seed correlated sampling.** The two parties use one uniformly random
ordering of the full `α × Fin L`. Their outputs disagree with probability at most
`2 * δ / (1 + δ)`, for total variation `δ` between the normalized counts. -/
theorem finiteSeed_disagreement_le (c d : α → ℕ) (hL : 0 < L)
    (hc : ∑ a, c a = L) (hd : ∑ a, d a = L) :
    let δ := MarkovMixing.tvDist (fun a ↦ (c a : ℝ) / L) (fun a ↦ (d a : ℝ) / L)
    ((rankingSeed (α × Fin L)).toOuterMeasure {r |
      finiteSample c hL hc r ≠ finiteSample d hL hd r}).toReal ≤ 2 * δ / (1 + δ) := by
  dsimp only
  refine (pmf_toReal_disagreement_le _ _ _
    (good := {r | (rankedFirst (cells c ∪ cells d) (cells_union_nonempty hL hc) r).val ∈
      cells c ∩ cells d}) ?_).trans_eq ?_
  · intro r hr
    have hp := rankedFirst_subset (cells_nonempty c hL hc) (cells_union_nonempty hL hc)
      subset_union_left r hr.1
    have hq := rankedFirst_subset (cells_nonempty d hL hd) (cells_union_nonempty hL hc)
      subset_union_right r hr.2
    exact congrArg Prod.fst (hp.trans hq.symm)
  · rw [finiteSeed_firstHit_inter c d hL hc hd, one_sub_div_eq_tvBound (tvDist_nonneg _ _)]

end Finite

/-- **Shared-seed correlated sampling.** Let $p,q$ be probability vectors on a finite
nonempty discrete set with decidable equality, and let $δ$ be their total variation distance.
On a shared stream of independent uniform pairs $(x,u)$ of a label and a height in $[0,1]$,
take the first label with $u < p(x)$ or, for the other party, $u < q(x)$. Each party uses
`d` only on a null event. The outputs have laws $p,q$ and disagree with probability at most
$2δ/(1+δ) ≤ 2δ$.

If $p=c/L$ and $q=e/L$ for natural counts and a positive integer $L$, each party owns $L$
cells: those with integer height below its count. Taking the first such label in a shared
uniform ordering of all label-height pairs with heights $0, …, L-1$ also gives laws $p,q$,
with disagreement probability at most $2δ$. Both seed laws are independent of the vectors.

Derived here from the marginal and disagreement theorems for the two samplers. -/
theorem sharedSeed {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [DecidableEq α] (d : α) (p q : α → I)
    (hp : ∑ a, (p a : ℝ) = 1) (hq : ∑ a, (q a : ℝ) = 1) :
    let δ := MarkovMixing.tvDist (fun a ↦ (p a : ℝ)) (fun a ↦ (q a : ℝ))
    continuousSeed α {z | firstHit (below p) z = none} = 0 ∧
    continuousSeed α {z | firstHit (below q) z = none} = 0 ∧
    (∀ a, ((continuousSeed α).map (continuousSample d p) {a}).toReal = (p a : ℝ)) ∧
    (∀ a, ((continuousSeed α).map (continuousSample d q) {a}).toReal = (q a : ℝ)) ∧
    (continuousSeed α {z | continuousSample d p z ≠ continuousSample d q z}).toReal ≤
      2 * δ / (1 + δ) ∧
    2 * δ / (1 + δ) ≤ 2 * δ ∧
    ∀ (L : ℕ) (hL : 0 < L) (c e : α → ℕ),
      (∀ a, (c a : ℝ) / L = (p a : ℝ)) → (∀ a, (e a : ℝ) / L = (q a : ℝ)) →
      ∃ (hc : ∑ a, c a = L) (he : ∑ a, e a = L),
        Nat.card (cells (L := L) c) = L ∧ Nat.card (cells (L := L) e) = L ∧
        (∀ a, ((rankingSeed (α × Fin L)).map (finiteSample c hL hc) a).toReal = (p a : ℝ)) ∧
        (∀ a, ((rankingSeed (α × Fin L)).map (finiteSample e hL he) a).toReal = (q a : ℝ)) ∧
        ((rankingSeed (α × Fin L)).toOuterMeasure {r |
          finiteSample c hL hc r ≠ finiteSample e hL he r}).toReal ≤ 2 * δ := by
  refine ⟨continuousSeed_noHit p hp, continuousSeed_noHit q hq,
    continuousSeed_marginal d p hp, continuousSeed_marginal d q hq,
    continuousSeed_disagreement_le d p q hp hq, tvBound_le_twice_tv _ _, ?_⟩
  intro L hL c e hcp heq
  have total (v : α → ℕ) (w : α → I) (hw : ∑ a, (w a : ℝ) = 1)
      (hv : ∀ a, (v a : ℝ) / L = (w a : ℝ)) : ∑ a, v a = L := by
    simp_rw [← hv] at hw
    rw [← Finset.sum_div, div_eq_iff (by positivity : (L : ℝ) ≠ 0), one_mul] at hw
    exact_mod_cast hw
  have hc := total c p hp hcp
  have he := total e q hq heq
  refine ⟨hc, he, ?_, ?_, fun a ↦ (finiteSeed_marginal c hL hc a).trans (hcp a),
    fun a ↦ (finiteSeed_marginal e hL he a).trans (heq a), ?_⟩
  · classical
    rw [Nat.card_eq_fintype_card, cells_card c (count_le_total hc), hc]
  · classical
    rw [Nat.card_eq_fintype_card, cells_card e (count_le_total he), he]
  · have h := (finiteSeed_disagreement_le c e hL hc he).trans (tvBound_le_twice_tv _ _)
    simpa only [hcp, heq] using h

end MathlibExt.Probability.CorrelatedSampling
