/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SignalStrengthening
import Mathlib.MeasureTheory.Measure.Real

/-!
# Strong Blackwell dominance is reveal-or-refine

On a nonempty finite state space with positive state weights, the strengthening of value
dominance over any discriminating class of decision problems is the reveal-or-refine relation,
and so is the strengthening of Blackwell dominance. When reveal-or-refine fails, a signal
refining the first one witnesses the failure.

The value of an event in a decision problem is attained by some payoff vector, by compactness,
and it is subadditive over any partition of the event. If every realization of `π` reveals the
state or lies in a realization of `π'` up to a null set, then on each realization of `π` one
payoff vector is optimal on all of its intersections with realizations of `π'`, so `π` is worth
at least as much as `π'` in every decision problem. Reveal-or-refine is preserved by joining
both signals with a third one, which gives sufficiency.

Conversely, a realization `s` of `π` that neither reveals the state nor lies in a realization
of `π'` up to a null set meets two distinct realizations `t₁` and `t₂` of `π'` with positive
probability at two distinct states `ω₁` and `ω₂`. Splitting off the part `q` of `s` that lies
in `t₁` at `ω₁` or in `t₂` at `ω₂` gives a signal `πh` refining `π`. In a problem of the class
in which no action is optimal at both `ω₁` and `ω₂`, observing `π'` in addition to `πh` strictly
raises the value of `q`, since `π'` tells the two states apart on `q`.

## Main results

* `strongBlackwellDominance_iff_revealOrRefine_of_pos`: for positive state weights that need
  not sum to `1`, the strengthening of value dominance over any discriminating class is
  reveal-or-refine, with a witnessing signal when reveal-or-refine fails, and the
  strengthening of Blackwell dominance is reveal-or-refine.
* `strongBlackwellDominance_iff_revealOrRefine`: the same for a full-support prior, the
  source's setting.

## References

* [B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals* (Section II.B, Theorem 1
  and the strengthened converse after its proof; Section IV, Theorem 1′ and its
  proof)][brooks2024comparisons]
-/

public section

namespace MathlibExt.Economics.StrongBlackwellDominanceWanted

open Domains.Economics.SignalStrengthening MeasureTheory

/-- The expected payoff of the payoff vector `a` on the event `c`. -/
private noncomputable def payoff (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (c : Set (Ω × ℝ))
    (a : Ω → ℝ) : ℝ :=
  ∑ ω, μ ω * sectionProbability Ω c ω * a ω

/-- The value of the event `c` in the decision problem `D`. -/
private noncomputable def cellValue (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) : ℝ :=
  sSup (payoff Ω μ c '' D.val)

private theorem signalValue_eq (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (π : Signal Ω) :
    signalValue Ω μ D π = ∑ s ∈ π.realizations, cellValue Ω μ D s :=
  rfl

private theorem continuous_payoff (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (c : Set (Ω × ℝ)) :
    Continuous (payoff Ω μ c) :=
  continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_apply ω)

private theorem payoff_le_cellValue (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) {a : Ω → ℝ} (ha : a ∈ D.val) :
    payoff Ω μ c a ≤ cellValue Ω μ D c :=
  le_csSup (D.2.2.bddAbove_image (continuous_payoff Ω μ c).continuousOn) ⟨a, ha, rfl⟩

private theorem cellValue_le (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (D : DecisionProblem Ω)
    (c : Set (Ω × ℝ)) {M : ℝ} (h : ∀ a ∈ D.val, payoff Ω μ c a ≤ M) :
    cellValue Ω μ D c ≤ M :=
  csSup_le (D.2.1.image _) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

private theorem exists_cellValue_eq (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) :
    ∃ a ∈ D.val, cellValue Ω μ D c = payoff Ω μ c a := by
  obtain ⟨a, ha, hmax⟩ := D.2.2.exists_isMaxOn D.2.1 (continuous_payoff Ω μ c).continuousOn
  exact ⟨a, ha, le_antisymm (cellValue_le Ω μ D c fun b hb => isMaxOn_iff.mp hmax b hb)
    (payoff_le_cellValue Ω μ D c ha)⟩

private theorem payoff_eq_sum (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) {ι : Type*} (I : Finset ι)
    (f : ι → Set (Ω × ℝ)) (c : Set (Ω × ℝ))
    (h : ∀ ω, sectionProbability Ω c ω = ∑ i ∈ I, sectionProbability Ω (f i) ω)
    (a : Ω → ℝ) : payoff Ω μ c a = ∑ i ∈ I, payoff Ω μ (f i) a := by
  simp only [payoff, h, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem payoff_eq_mul (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) {c d : Set (Ω × ℝ)} {k : ℝ}
    (h : ∀ ω, sectionProbability Ω c ω = k * sectionProbability Ω d ω) (a : Ω → ℝ) :
    payoff Ω μ c a = k * payoff Ω μ d a := by
  simp only [payoff, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

private theorem payoff_eq_single (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) {c : Set (Ω × ℝ)}
    {ω₀ : Ω} (h : ∀ ω, ω ≠ ω₀ → sectionProbability Ω c ω = 0) (a : Ω → ℝ) :
    payoff Ω μ c a = μ ω₀ * sectionProbability Ω c ω₀ * a ω₀ :=
  Finset.sum_eq_single ω₀ (fun ω _ hω => by rw [h ω hω, mul_zero, zero_mul])
    (fun h' => absurd (Finset.mem_univ ω₀) h')

/-- On an event whose mass sits at the single state `ω₀`, a payoff vector that is beaten at
`ω₀` is not optimal. -/
private theorem payoff_lt_cellValue (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    (D : DecisionProblem Ω) {c : Set (Ω × ℝ)} {ω₀ : Ω}
    (h : ∀ ω, ω ≠ ω₀ → sectionProbability Ω c ω = 0) (hpos : 0 < sectionProbability Ω c ω₀)
    {a b : Ω → ℝ} (hb : b ∈ D.val) (hab : a ω₀ < b ω₀) :
    payoff Ω μ c a < cellValue Ω μ D c := by
  refine lt_of_lt_of_le ?_ (payoff_le_cellValue Ω μ D c hb)
  rw [payoff_eq_single Ω μ h, payoff_eq_single Ω μ h]
  exact mul_lt_mul_of_pos_left hab (mul_pos (hμ ω₀) hpos)

/-- The value of an event is at most the total value of the pieces of a partition of it. -/
private theorem cellValue_le_sum (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (D : DecisionProblem Ω)
    {ι : Type*} (I : Finset ι) (f : ι → Set (Ω × ℝ)) (c : Set (Ω × ℝ))
    (h : ∀ ω, sectionProbability Ω c ω = ∑ i ∈ I, sectionProbability Ω (f i) ω) :
    cellValue Ω μ D c ≤ ∑ i ∈ I, cellValue Ω μ D (f i) := by
  obtain ⟨a, ha, hca⟩ := exists_cellValue_eq Ω μ D c
  rw [hca, payoff_eq_sum Ω μ I f c h]
  exact Finset.sum_le_sum fun i _ => payoff_le_cellValue Ω μ D (f i) ha

/-- The inequality of `cellValue_le_sum` is strict if no payoff vector is optimal on every
piece. -/
private theorem cellValue_lt_sum (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (D : DecisionProblem Ω)
    {ι : Type*} (I : Finset ι) (f : ι → Set (Ω × ℝ)) (c : Set (Ω × ℝ))
    (h : ∀ ω, sectionProbability Ω c ω = ∑ i ∈ I, sectionProbability Ω (f i) ω)
    (hlt : ∀ a ∈ D.val, ∃ i ∈ I, payoff Ω μ (f i) a < cellValue Ω μ D (f i)) :
    cellValue Ω μ D c < ∑ i ∈ I, cellValue Ω μ D (f i) := by
  obtain ⟨a, ha, hca⟩ := exists_cellValue_eq Ω μ D c
  rw [hca, payoff_eq_sum Ω μ I f c h]
  exact Finset.sum_lt_sum (fun i _ => payoff_le_cellValue Ω μ D (f i) ha) (hlt a ha)

private theorem volume_ne_top (Ω : Type*) {c : Set (Ω × ℝ)}
    (hc : c ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    volume {x : ℝ | (ω, x) ∈ c} ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ hx => (hc hx).2)

private theorem sectionProbability_mono (Ω : Type*) {c d : Set (Ω × ℝ)} {ω : Ω}
    (h : ∀ x, (ω, x) ∈ c → (ω, x) ∈ d) (hd : d ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :
    sectionProbability Ω c ω ≤ sectionProbability Ω d ω :=
  measureReal_mono h (volume_ne_top Ω hd ω)

private theorem sectionProbability_nonneg (Ω : Type*) (c : Set (Ω × ℝ)) (ω : Ω) :
    0 ≤ sectionProbability Ω c ω :=
  measureReal_nonneg

private theorem nullMeasurableSet_inter (Ω : Type*) {c d : Set (Ω × ℝ)} {ω : Ω}
    (hc : NullMeasurableSet {x : ℝ | (ω, x) ∈ c} volume)
    (hd : NullMeasurableSet {x : ℝ | (ω, x) ∈ d} volume) :
    NullMeasurableSet {x : ℝ | (ω, x) ∈ c ∩ d} volume := by
  -- The equation is definitional; rewriting with it first is far cheaper than unifying the two
  -- sets under `NullMeasurableSet`, which times out (likewise below).
  have h : {x : ℝ | (ω, x) ∈ c ∩ d} = {x : ℝ | (ω, x) ∈ c} ∩ {x : ℝ | (ω, x) ∈ d} := rfl
  rw [h]
  exact hc.inter hd

private theorem nullMeasurableSet_sdiff (Ω : Type*) {c d : Set (Ω × ℝ)} {ω : Ω}
    (hc : NullMeasurableSet {x : ℝ | (ω, x) ∈ c} volume)
    (hd : NullMeasurableSet {x : ℝ | (ω, x) ∈ d} volume) :
    NullMeasurableSet {x : ℝ | (ω, x) ∈ c \ d} volume := by
  have h : {x : ℝ | (ω, x) ∈ c \ d} = {x : ℝ | (ω, x) ∈ c} \ {x : ℝ | (ω, x) ∈ d} := rfl
  rw [h]
  exact hc.diff hd

private theorem sectionProbability_empty (Ω : Type*) (ω : Ω) :
    sectionProbability Ω ∅ ω = 0 := by
  simp [sectionProbability]

private theorem nonempty_of_sectionProbability_pos (Ω : Type*) {c : Set (Ω × ℝ)} {ω : Ω}
    (h : 0 < sectionProbability Ω c ω) : c.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  rw [sectionProbability_empty] at h
  exact lt_irrefl 0 h

private theorem eventProbability_nonneg (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (c : Set (Ω × ℝ)) : 0 ≤ eventProbability Ω μ c :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω).le (sectionProbability_nonneg Ω _ _)

private theorem eventProbability_mono (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) {c d : Set (Ω × ℝ)} (h : c ⊆ d)
    (hd : d ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :
    eventProbability Ω μ c ≤ eventProbability Ω μ d :=
  Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (sectionProbability_mono Ω (fun _ hx => h hx) hd) (hμ ω).le

private theorem eventProbability_eq_zero_iff (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (c : Set (Ω × ℝ)) :
    eventProbability Ω μ c = 0 ↔ ∀ ω, sectionProbability Ω c ω = 0 := by
  rw [eventProbability, Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
    mul_nonneg (hμ ω).le (sectionProbability_nonneg Ω _ _)]
  refine ⟨fun h ω => ?_, fun h ω _ => by rw [h ω, mul_zero]⟩
  exact (mul_eq_zero.mp (h ω (Finset.mem_univ ω))).resolve_left (hμ ω).ne'

/-- The conditional probability of an event is the sum of those of its intersections with
the realizations of a signal. -/
private theorem sectionProbability_eq_sum (Ω : Type*) [Fintype Ω] [Nonempty Ω] (σ : Signal Ω)
    {c : Set (Ω × ℝ)} (hc : c ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hcm : ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ c} volume) (ω : Ω) :
    sectionProbability Ω c ω = ∑ t ∈ σ.realizations, sectionProbability Ω (c ∩ t) ω := by
  have hU : {x : ℝ | (ω, x) ∈ c} = ⋃ t ∈ σ.realizations, {x : ℝ | (ω, x) ∈ c ∩ t} := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      have hx' : (ω, x) ∈ ⋃ t ∈ σ.realizations, t := by
        rw [σ.covers]
        exact hc hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx'
      exact ⟨t, ht, hx, hxt⟩
    · rintro ⟨t, -, hx, -⟩
      exact hx
  have hd : (σ.realizations : Set (Set (Ω × ℝ))).Pairwise
      (Function.onFun (AEDisjoint volume) fun t => {x : ℝ | (ω, x) ∈ c ∩ t}) := by
    intro t ht t' ht' htt'
    exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hx hx' =>
      Set.disjoint_left.mp (σ.pairwise_disjoint t ht t' ht' htt') hx.2 hx'.2)
  have hm : ∀ t ∈ σ.realizations, NullMeasurableSet {x : ℝ | (ω, x) ∈ c ∩ t} volume :=
    fun t ht => nullMeasurableSet_inter Ω (hcm ω) (σ.mem_measurable t ht ω)
  have hfin : ∀ t ∈ σ.realizations, volume {x : ℝ | (ω, x) ∈ c ∩ t} ≠ ⊤ :=
    fun t _ => volume_ne_top Ω (Set.inter_subset_left.trans hc) ω
  unfold sectionProbability
  rw [hU, measureReal_biUnion_finset₀ hd hm hfin]

private theorem sectionProbability_eq_sum_inter (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π₁ π₂ : Signal Ω) {t : Set (Ω × ℝ)} (ht : t ∈ π₂.realizations) (ω : Ω) :
    sectionProbability Ω t ω = ∑ s ∈ π₁.realizations, sectionProbability Ω (s ∩ t) ω := by
  rw [sectionProbability_eq_sum Ω π₁ (π₂.mem_subset t ht) (π₂.mem_measurable t ht) ω]
  exact Finset.sum_congr rfl fun s _ => by rw [Set.inter_comm]

/-- A signal is worth at most the total value of its intersections with another signal. -/
private theorem signalValue_le_sum (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (π₁ π₂ : Signal Ω) :
    signalValue Ω μ D π₂ ≤
      ∑ t ∈ π₂.realizations, ∑ s ∈ π₁.realizations, cellValue Ω μ D (s ∩ t) := by
  rw [signalValue_eq]
  exact Finset.sum_le_sum fun t ht => cellValue_le_sum Ω μ D π₁.realizations (· ∩ t) t
    (sectionProbability_eq_sum_inter Ω π₁ π₂ ht)

private theorem signalValue_lt_sum (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (π₁ π₂ : Signal Ω) {t₀ : Set (Ω × ℝ)}
    (ht₀ : t₀ ∈ π₂.realizations)
    (hlt : ∀ a ∈ D.val, ∃ s ∈ π₁.realizations,
      payoff Ω μ (s ∩ t₀) a < cellValue Ω μ D (s ∩ t₀)) :
    signalValue Ω μ D π₂ <
      ∑ t ∈ π₂.realizations, ∑ s ∈ π₁.realizations, cellValue Ω μ D (s ∩ t) := by
  rw [signalValue_eq]
  refine Finset.sum_lt_sum (fun t ht => cellValue_le_sum Ω μ D π₁.realizations (· ∩ t) t
    (sectionProbability_eq_sum_inter Ω π₁ π₂ ht)) ⟨t₀, ht₀, ?_⟩
  exact cellValue_lt_sum Ω μ D π₁.realizations (· ∩ t₀) t₀
    (sectionProbability_eq_sum_inter Ω π₁ π₂ ht₀) hlt

private theorem exists_eq_zero_of_subsingleton (Ω : Type*) [Nonempty Ω] {s : Set (Ω × ℝ)}
    (h : Set.Subsingleton {ω : Ω | 0 < sectionProbability Ω s ω}) :
    ∃ ω₀ : Ω, ∀ ω, ω ≠ ω₀ → sectionProbability Ω s ω = 0 := by
  by_cases hex : ∃ ω₀, 0 < sectionProbability Ω s ω₀
  · obtain ⟨ω₀, h₀⟩ := hex
    exact ⟨ω₀, fun ω hω =>
      le_antisymm (not_lt.mp fun hpos => hω (h hpos h₀)) (sectionProbability_nonneg Ω _ _)⟩
  · simp only [not_exists, not_lt] at hex
    obtain ⟨ω₀⟩ := (inferInstance : Nonempty Ω)
    exact ⟨ω₀, fun ω _ => le_antisymm (hex ω) (sectionProbability_nonneg Ω _ _)⟩

/-- Under reveal-or-refine, the conditional probabilities of the intersection of a realization
of `π₁` with a realization of `π₂` are proportional to those of the realization of `π₁`. -/
private theorem exists_mul_of_revealOrRefine (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (π₁ π₂ : Signal Ω) (h : revealOrRefine Ω μ π₁ π₂)
    {s : Set (Ω × ℝ)} (hs : s ∈ π₁.realizations) {t : Set (Ω × ℝ)}
    (ht : t ∈ π₂.realizations) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ ω, sectionProbability Ω (s ∩ t) ω = k * sectionProbability Ω s ω := by
  have hss := π₁.mem_subset s hs
  have hmono : ∀ ω, sectionProbability Ω (s ∩ t) ω ≤ sectionProbability Ω s ω :=
    fun ω => sectionProbability_mono Ω (fun x hx => hx.1) hss
  have hcase : Set.Subsingleton {ω : Ω | 0 < sectionProbability Ω s ω} ∨
      ∃ s' ∈ π₂.realizations, eventProbability Ω μ (s \ s') = 0 := by
    rcases (eventProbability_nonneg Ω hμ s).lt_or_eq with hpos | hzero
    · exact h s hs hpos
    · refine Or.inl fun ω (hω : 0 < sectionProbability Ω s ω) => ?_
      rw [(eventProbability_eq_zero_iff Ω hμ s).mp hzero.symm ω] at hω
      exact absurd hω (lt_irrefl 0)
  rcases hcase with hsing | ⟨s', hs', hzero⟩
  · obtain ⟨ω₀, h₀⟩ := exists_eq_zero_of_subsingleton Ω hsing
    refine ⟨sectionProbability Ω (s ∩ t) ω₀ / sectionProbability Ω s ω₀,
      div_nonneg (sectionProbability_nonneg Ω _ _) (sectionProbability_nonneg Ω _ _),
      fun ω => ?_⟩
    by_cases hω : sectionProbability Ω s ω = 0
    · rw [hω, mul_zero]
      exact le_antisymm ((hmono ω).trans_eq hω) (sectionProbability_nonneg Ω _ _)
    · obtain rfl : ω = ω₀ := by
        by_contra hne
        exact hω (h₀ ω hne)
      rw [div_mul_cancel₀ _ hω]
  · have hz := (eventProbability_eq_zero_iff Ω hμ _).mp hzero
    have hnull : ∀ r ∈ π₂.realizations, r ≠ s' →
        ∀ ω, sectionProbability Ω (s ∩ r) ω = 0 := by
      intro r hr hrs' ω
      refine le_antisymm ((sectionProbability_mono Ω (c := s ∩ r) (d := s \ s')
        (fun x hx => ⟨hx.1, fun hx' =>
        Set.disjoint_left.mp (π₂.pairwise_disjoint r hr s' hs' hrs') hx.2 hx'⟩)
        (Set.sdiff_subset.trans hss)).trans_eq (hz ω)) (sectionProbability_nonneg Ω _ _)
    by_cases hts' : t = s'
    · refine ⟨1, zero_le_one, fun ω => ?_⟩
      rw [one_mul, sectionProbability_eq_sum Ω π₂ hss (π₁.mem_measurable s hs) ω,
        Finset.sum_eq_single t (fun r hr hrt => hnull r hr (by rwa [← hts']) ω)
          (fun h' => absurd ht h')]
    · exact ⟨0, le_rfl, fun ω => by rw [zero_mul]; exact hnull t ht hts' ω⟩

/-- Under reveal-or-refine, each realization of `π₁` is worth at least as much as its
intersections with the realizations of `π₂` together. -/
private theorem sum_le_signalValue (Ω : Type*) [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (D : DecisionProblem Ω) (π₁ π₂ : Signal Ω)
    (h : revealOrRefine Ω μ π₁ π₂) :
    ∑ s ∈ π₁.realizations, ∑ t ∈ π₂.realizations, cellValue Ω μ D (s ∩ t) ≤
      signalValue Ω μ D π₁ := by
  rw [signalValue_eq]
  refine Finset.sum_le_sum fun s hs => ?_
  obtain ⟨a, ha, hsa⟩ := exists_cellValue_eq Ω μ D s
  have hle : ∀ t ∈ π₂.realizations, cellValue Ω μ D (s ∩ t) ≤ payoff Ω μ (s ∩ t) a := by
    intro t ht
    obtain ⟨k, hk, hkω⟩ := exists_mul_of_revealOrRefine Ω hμ π₁ π₂ h hs ht
    refine cellValue_le Ω μ D _ fun b hb => ?_
    rw [payoff_eq_mul Ω μ hkω, payoff_eq_mul Ω μ hkω]
    exact mul_le_mul_of_nonneg_left ((payoff_le_cellValue Ω μ D s hb).trans hsa.le) hk
  calc ∑ t ∈ π₂.realizations, cellValue Ω μ D (s ∩ t)
      ≤ ∑ t ∈ π₂.realizations, payoff Ω μ (s ∩ t) a := Finset.sum_le_sum hle
    _ = payoff Ω μ s a := (payoff_eq_sum Ω μ π₂.realizations (s ∩ ·) s
        (sectionProbability_eq_sum Ω π₂ (π₁.mem_subset s hs) (π₁.mem_measurable s hs)) a).symm
    _ = cellValue Ω μ D s := hsa.symm

/-- Reveal-or-refine implies dominance in every decision problem. -/
private theorem signalValue_le_of_revealOrRefine (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (D : DecisionProblem Ω) (π₁ π₂ : Signal Ω)
    (h : revealOrRefine Ω μ π₁ π₂) : signalValue Ω μ D π₂ ≤ signalValue Ω μ D π₁ := by
  refine (signalValue_le_sum Ω μ D π₁ π₂).trans ?_
  rw [Finset.sum_comm]
  exact sum_le_signalValue Ω hμ D π₁ π₂ h

private theorem mem_join (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π π' : Signal Ω)
    {s t : Set (Ω × ℝ)} (hs : s ∈ π.realizations) (ht : t ∈ π'.realizations)
    (hne : (s ∩ t).Nonempty) : s ∩ t ∈ (Signal.join Ω π π').realizations := by
  simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, hne⟩

private theorem exists_of_mem_join (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π π' : Signal Ω)
    {u : Set (Ω × ℝ)} (h : u ∈ (Signal.join Ω π π').realizations) :
    ∃ s ∈ π.realizations, ∃ t ∈ π'.realizations, (s ∩ t).Nonempty ∧ u = s ∩ t := by
  simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨⟨⟨s, t⟩, hst, rfl⟩, hne⟩ := h
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  exact ⟨s, hs, t, ht, hne, rfl⟩

/-- Reveal-or-refine is preserved by joining both signals with a third one. -/
private theorem revealOrRefine_join (Ω : Type*) [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (π π' πh : Signal Ω) (h : revealOrRefine Ω μ π π') :
    revealOrRefine Ω μ (Signal.join Ω π πh) (Signal.join Ω π' πh) := by
  intro u hu hpos
  obtain ⟨s, hs, r, hr, -, rfl⟩ := exists_of_mem_join Ω π πh hu
  have hss := π.mem_subset s hs
  rcases h s hs (hpos.trans_le (eventProbability_mono Ω hμ Set.inter_subset_left hss)) with
    hsing | ⟨s', hs', hzero⟩
  · exact Or.inl (hsing.anti fun ω (hω : 0 < sectionProbability Ω (s ∩ r) ω) =>
      show 0 < sectionProbability Ω s ω from
        hω.trans_le (sectionProbability_mono Ω (fun _ hx => hx.1) hss))
  · right
    have hd : (s ∩ r) \ (s' ∩ r) ⊆ s \ s' := fun x hx => ⟨hx.1.1, fun hx' => hx.2 ⟨hx', hx.1.2⟩⟩
    have hle : eventProbability Ω μ ((s ∩ r) \ (s' ∩ r)) = 0 :=
      le_antisymm ((eventProbability_mono Ω hμ hd (Set.sdiff_subset.trans hss)).trans_eq hzero)
        (eventProbability_nonneg Ω hμ _)
    refine ⟨s' ∩ r, mem_join Ω π' πh hs' hr ?_, hle⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Set.sdiff_empty] at hle
    exact hpos.ne' hle

/-- `π ∨ πh` reveals-or-refines `πh`: each of its realizations lies in one of `πh`. -/
private theorem revealOrRefine_join_right (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (π πh : Signal Ω) : revealOrRefine Ω μ (Signal.join Ω π πh) πh := by
  intro u hu _
  obtain ⟨t, -, r, hr, -, rfl⟩ := exists_of_mem_join Ω π πh hu
  refine Or.inr ⟨r, hr, ?_⟩
  rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right]
  simp [eventProbability, sectionProbability_empty]

private theorem signal_ext (Ω : Type*) [Fintype Ω] [Nonempty Ω] {π π' : Signal Ω}
    (h : π.realizations = π'.realizations) : π = π' := by
  cases π
  cases π'
  cases h
  rfl

private theorem join_eq_of_forall_subset (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π πh : Signal Ω) (h : ∀ u ∈ πh.realizations, ∃ s ∈ π.realizations, u ⊆ s) :
    Signal.join Ω π πh = πh := by
  apply signal_ext Ω
  ext u
  constructor
  · intro hu
    obtain ⟨s, hs, v, hv, hne, rfl⟩ := exists_of_mem_join Ω π πh hu
    obtain ⟨s₀, hs₀, hvs₀⟩ := h v hv
    by_cases hss₀ : s = s₀
    · rw [hss₀, Set.inter_eq_right.mpr hvs₀]
      exact hv
    · obtain ⟨x, hxs, hxv⟩ := hne
      exact absurd (hvs₀ hxv)
        (Set.disjoint_left.mp (π.pairwise_disjoint s hs s₀ hs₀ hss₀) hxs)
  · intro hu
    obtain ⟨s₀, hs₀, hus₀⟩ := h u hu
    have hmem := mem_join Ω π πh hs₀ hu
      (by rw [Set.inter_eq_right.mpr hus₀]; exact πh.mem_nonempty u hu)
    rwa [Set.inter_eq_right.mpr hus₀] at hmem

/-- The realizations of the signal that splits the event `q` off the realizations of `π`. -/
private noncomputable def splitOffRealizations (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π : Signal Ω) (q : Set (Ω × ℝ)) : Finset (Set (Ω × ℝ)) := by
  classical
  exact (insert q (π.realizations.image (· \ q))).filter Set.Nonempty

private theorem mem_splitOffRealizations (Ω : Type*) [Fintype Ω] [Nonempty Ω] {π : Signal Ω}
    {q u : Set (Ω × ℝ)} :
    u ∈ splitOffRealizations Ω π q ↔
      (u = q ∨ ∃ r ∈ π.realizations, r \ q = u) ∧ u.Nonempty := by
  simp only [splitOffRealizations, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]

/-- The signal that splits the nonempty event `q` off the realizations of `π`. -/
private noncomputable def splitOff (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π : Signal Ω)
    (q : Set (Ω × ℝ)) (hq : q ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) (hqne : q.Nonempty)
    (hqm : ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ q} volume) : Signal Ω where
  realizations := splitOffRealizations Ω π q
  nonempty := ⟨q, (mem_splitOffRealizations Ω).mpr ⟨Or.inl rfl, hqne⟩⟩
  mem_subset := by
    intro u hu
    obtain ⟨rfl | ⟨r, hr, rfl⟩, -⟩ := (mem_splitOffRealizations Ω).mp hu
    · exact hq
    · exact Set.sdiff_subset.trans (π.mem_subset r hr)
  mem_nonempty := fun u hu => ((mem_splitOffRealizations Ω).mp hu).2
  mem_measurable := by
    intro u hu ω
    obtain ⟨rfl | ⟨r, hr, rfl⟩, -⟩ := (mem_splitOffRealizations Ω).mp hu
    · exact hqm ω
    · exact nullMeasurableSet_sdiff Ω (π.mem_measurable r hr ω) (hqm ω)
  pairwise_disjoint := by
    intro u hu v hv huv
    obtain ⟨rfl | ⟨r, hr, rfl⟩, -⟩ := (mem_splitOffRealizations Ω).mp hu <;>
      obtain ⟨rfl | ⟨r', hr', rfl⟩, -⟩ := (mem_splitOffRealizations Ω).mp hv
    · exact absurd rfl huv
    · exact Set.disjoint_sdiff_right
    · exact Set.disjoint_sdiff_left
    · refine (π.pairwise_disjoint r hr r' hr' ?_).mono Set.sdiff_subset Set.sdiff_subset
      rintro rfl
      exact huv rfl
  covers := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, hxu⟩
      obtain ⟨rfl | ⟨r, hr, rfl⟩, -⟩ := (mem_splitOffRealizations Ω).mp hu
      · exact hq hxu
      · exact π.mem_subset r hr hxu.1
    · intro hx
      have hxπ : x ∈ ⋃ r ∈ π.realizations, r := by
        rw [π.covers]
        exact hx
      obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxπ
      by_cases hxq : x ∈ q
      · exact ⟨q, (mem_splitOffRealizations Ω).mpr ⟨Or.inl rfl, hqne⟩, hxq⟩
      · exact ⟨r \ q, (mem_splitOffRealizations Ω).mpr ⟨Or.inr ⟨r, hr, rfl⟩, x, hxr, hxq⟩,
          hxr, hxq⟩

/-- A nonempty part `q` of a realization of `π`, with null-measurable sections, is a
realization of a signal `πh` with `π ∨ πh = πh`. -/
private theorem exists_refinement_mem (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π : Signal Ω)
    {s q : Set (Ω × ℝ)} (hs : s ∈ π.realizations) (hqs : q ⊆ s) (hqne : q.Nonempty)
    (hqm : ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ q} volume) :
    ∃ πh : Signal Ω, q ∈ πh.realizations ∧ Signal.join Ω π πh = πh := by
  refine ⟨splitOff Ω π q (hqs.trans (π.mem_subset s hs)) hqne hqm,
    (mem_splitOffRealizations Ω).mpr ⟨Or.inl rfl, hqne⟩, join_eq_of_forall_subset Ω π _ ?_⟩
  intro u hu
  obtain ⟨rfl | ⟨r, hr, rfl⟩, -⟩ := (mem_splitOffRealizations Ω).mp hu
  · exact ⟨s, hs, hqs⟩
  · exact ⟨r, hr, Set.sdiff_subset⟩

/-- A failure of reveal-or-refine gives a realization `s` of `π` meeting two distinct
realizations of `π'` with positive probability at two distinct states. -/
private theorem exists_separating_cells (Ω : Type*) [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (π π' : Signal Ω) (h : ¬ revealOrRefine Ω μ π π') :
    ∃ s ∈ π.realizations, ∃ ω₁ ω₂ : Ω, ω₁ ≠ ω₂ ∧
      ∃ t₁ ∈ π'.realizations, ∃ t₂ ∈ π'.realizations, t₁ ≠ t₂ ∧
        0 < sectionProbability Ω (s ∩ t₁) ω₁ ∧ 0 < sectionProbability Ω (s ∩ t₂) ω₂ := by
  simp only [revealOrRefine, not_forall, not_or, not_exists, not_and, exists_prop] at h
  obtain ⟨s, hs, -, hns, hout⟩ := h
  have hsub := π.mem_subset s hs
  have hmeas := π.mem_measurable s hs
  have hcell : ∀ (c : Set (Ω × ℝ)) (ω : Ω), c ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 →
      (∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ c} volume) →
      0 < sectionProbability Ω c ω →
      ∃ t ∈ π'.realizations, 0 < sectionProbability Ω (c ∩ t) ω := by
    intro c ω hc hcm hpos
    rw [sectionProbability_eq_sum Ω π' hc hcm ω] at hpos
    have h0 : ∑ t ∈ π'.realizations, (0 : ℝ) <
        ∑ t ∈ π'.realizations, sectionProbability Ω (c ∩ t) ω := by
      rwa [Finset.sum_const_zero]
    exact Finset.exists_lt_of_sum_lt h0
  obtain ⟨ωa, hωa, ωb, hωb, hab⟩ := Set.not_subsingleton_iff.mp hns
  obtain ⟨ta, hta, hpa⟩ := hcell s ωa hsub hmeas hωa
  obtain ⟨tb, htb, hpb⟩ := hcell s ωb hsub hmeas hωb
  by_cases htab : ta = tb
  · rw [← htab] at hpb
    obtain ⟨ω', hω'⟩ : ∃ ω', 0 < sectionProbability Ω (s \ ta) ω' := by
      by_contra hall
      simp only [not_exists, not_lt] at hall
      exact hout ta hta ((eventProbability_eq_zero_iff Ω hμ _).mpr fun ω =>
        le_antisymm (hall ω) (sectionProbability_nonneg Ω _ _))
    obtain ⟨t', ht', hpt'⟩ := hcell (s \ ta) ω' (Set.sdiff_subset.trans hsub)
      (fun ω => nullMeasurableSet_sdiff Ω (hmeas ω) (π'.mem_measurable ta hta ω)) hω'
    have hne : t' ≠ ta := by
      rintro rfl
      rw [Set.sdiff_inter_self, sectionProbability_empty] at hpt'
      exact lt_irrefl 0 hpt'
    have hpos' : 0 < sectionProbability Ω (s ∩ t') ω' :=
      hpt'.trans_le (sectionProbability_mono Ω (c := s \ ta ∩ t') (d := s ∩ t')
        (fun _ hx => ⟨hx.1.1, hx.2⟩) (Set.inter_subset_left.trans hsub))
    by_cases hωa' : ω' = ωa
    · rw [hωa'] at hpos'
      exact ⟨s, hs, ωb, ωa, Ne.symm hab, ta, hta, t', ht', hne.symm, hpb, hpos'⟩
    · exact ⟨s, hs, ωa, ω', Ne.symm hωa', ta, hta, t', ht', hne.symm, hpa, hpos'⟩
  · exact ⟨s, hs, ωa, ωb, hab, ta, hta, tb, htb, htab, hpa, hpb⟩

/-- If every point of `q` lies at the state `ω₀` or in a set `t₀'` disjoint from `t₀`, and `q`
contains the part of `s ∩ t₀` at `ω₀`, then `t₀ ∩ q ∩ q` (which is `t₀ ∩ q`) has all its
conditional mass at `ω₀`, and positive mass there if `s ∩ t₀` has. -/
private theorem sectionProbability_split_piece (Ω : Type*) {s q t₀ t₀' : Set (Ω × ℝ)} {ω₀ : Ω}
    (hqU : q ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) (hdisj : Disjoint t₀ t₀')
    (hin : ∀ x, (ω₀, x) ∈ s ∩ t₀ → (ω₀, x) ∈ q)
    (hout : ∀ ω x, (ω, x) ∈ q → ω = ω₀ ∨ (ω, x) ∈ t₀')
    (hpos : 0 < sectionProbability Ω (s ∩ t₀) ω₀) :
    (∀ ω, ω ≠ ω₀ → sectionProbability Ω (t₀ ∩ q ∩ q) ω = 0) ∧
      0 < sectionProbability Ω (t₀ ∩ q ∩ q) ω₀ := by
  refine ⟨fun ω hω => le_antisymm ((sectionProbability_mono Ω (c := t₀ ∩ q ∩ q) (d := ∅)
    (fun x hx => ?_) (Set.empty_subset _)).trans_eq (sectionProbability_empty Ω ω))
    (sectionProbability_nonneg Ω _ _),
    hpos.trans_le (sectionProbability_mono Ω (c := s ∩ t₀) (d := t₀ ∩ q ∩ q)
      (fun x hx => ⟨⟨hx.2, hin x hx⟩, hin x hx⟩) (Set.inter_subset_right.trans hqU))⟩
  rcases hout ω x hx.2 with h1 | h2
  · exact absurd h1 hω
  · exact absurd h2 (Set.disjoint_left.mp hdisj hx.1.1)

/-- **The strengthened converse.** If reveal-or-refine fails and `𝒟` is discriminating, some
signal `πh` with `π ∨ πh = πh` makes `π'` valuable: `π' ∨ πh` is worth strictly more than `πh`
in some problem of `𝒟`, and at least as much in every problem. -/
private theorem exists_auxiliary_signal (Ω : Type*) [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (𝒟 : Set (DecisionProblem Ω)) (h𝒟 : IsDiscriminating Ω 𝒟)
    (π π' : Signal Ω) (h : ¬ revealOrRefine Ω μ π π') :
    ∃ πh : Signal Ω, Signal.join Ω π πh = πh ∧
      (∃ D ∈ 𝒟, signalValue Ω μ D πh < signalValue Ω μ D (Signal.join Ω π' πh)) ∧
      (∀ D : DecisionProblem Ω, signalValue Ω μ D πh ≤
        signalValue Ω μ D (Signal.join Ω π' πh)) := by
  obtain ⟨s, hs, ω₁, ω₂, h₁₂, t₁, ht₁, t₂, ht₂, ht₁₂, hp₁, hp₂⟩ :=
    exists_separating_cells Ω hμ π π' h
  have hdisj := π'.pairwise_disjoint t₁ ht₁ t₂ ht₂ ht₁₂
  obtain ⟨q, hqs, hq₁, hq₂, hqmem, hqm⟩ : ∃ q : Set (Ω × ℝ), q ⊆ s ∧
      (∀ x, (ω₁, x) ∈ s ∩ t₁ → (ω₁, x) ∈ q) ∧ (∀ x, (ω₂, x) ∈ s ∩ t₂ → (ω₂, x) ∈ q) ∧
      (∀ ω x, (ω, x) ∈ q → (ω = ω₁ ∧ (ω, x) ∈ t₁) ∨ (ω = ω₂ ∧ (ω, x) ∈ t₂)) ∧
      (∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ q} volume) := by
    refine ⟨{p | p ∈ s ∧ ((p.1 = ω₁ ∧ p ∈ t₁) ∨ (p.1 = ω₂ ∧ p ∈ t₂))}, fun p hp => hp.1,
      fun x hx => ⟨hx.1, Or.inl ⟨rfl, hx.2⟩⟩, fun x hx => ⟨hx.1, Or.inr ⟨rfl, hx.2⟩⟩,
      fun ω x hx => hx.2, fun ω => ?_⟩
    have heq : {x : ℝ | (ω, x) ∈ {p : Ω × ℝ | p ∈ s ∧ ((p.1 = ω₁ ∧ p ∈ t₁) ∨
        (p.1 = ω₂ ∧ p ∈ t₂))}} = {x : ℝ | (ω, x) ∈ s} ∩ (({_x : ℝ | ω = ω₁} ∩
          {x : ℝ | (ω, x) ∈ t₁}) ∪ ({_x : ℝ | ω = ω₂} ∩ {x : ℝ | (ω, x) ∈ t₂})) := rfl
    rw [heq]
    exact (π.mem_measurable s hs ω).inter
      (((MeasurableSet.const (ω = ω₁)).nullMeasurableSet.inter
        (π'.mem_measurable t₁ ht₁ ω)).union
      ((MeasurableSet.const (ω = ω₂)).nullMeasurableSet.inter (π'.mem_measurable t₂ ht₂ ω)))
  have hqU := hqs.trans (π.mem_subset s hs)
  obtain ⟨hz₁, hpos₁⟩ := sectionProbability_split_piece Ω hqU hdisj hq₁
    (fun ω x hx => (hqmem ω x hx).imp And.left And.right) hp₁
  obtain ⟨hz₂, hpos₂⟩ := sectionProbability_split_piece Ω hqU hdisj.symm hq₂
    (fun ω x hx => (hqmem ω x hx).symm.imp And.left And.right) hp₂
  have hqne : q.Nonempty :=
    (nonempty_of_sectionProbability_pos Ω hpos₁).mono Set.inter_subset_right
  obtain ⟨πh, hq_mem, hjoin⟩ := exists_refinement_mem Ω π hs hqs hqne hqm
  have hRoR := revealOrRefine_join_right Ω μ π' πh
  refine ⟨πh, hjoin, ?_, fun D => signalValue_le_of_revealOrRefine Ω hμ D _ _ hRoR⟩
  obtain ⟨D, hD, hDdisc⟩ := h𝒟 ω₁ ω₂ h₁₂
  refine ⟨D, hD, ?_⟩
  have hlt : ∀ a ∈ D.val, ∃ u ∈ (Signal.join Ω π' πh).realizations,
      payoff Ω μ (u ∩ q) a < cellValue Ω μ D (u ∩ q) := by
    intro a ha
    by_cases h₁ : IsMaxOn (fun b : Ω → ℝ => b ω₁) D.val a
    · have h₂ : ¬ IsMaxOn (fun b : Ω → ℝ => b ω₂) D.val a := fun h₂ => hDdisc ⟨a, ha, h₁, h₂⟩
      simp only [isMaxOn_iff, not_forall, not_le, exists_prop] at h₂
      obtain ⟨b, hb, hab⟩ := h₂
      exact ⟨t₂ ∩ q, mem_join Ω π' πh ht₂ hq_mem
        ((nonempty_of_sectionProbability_pos Ω hpos₂).mono Set.inter_subset_left),
        payoff_lt_cellValue Ω hμ D hz₂ hpos₂ hb hab⟩
    · simp only [isMaxOn_iff, not_forall, not_le, exists_prop] at h₁
      obtain ⟨b, hb, hab⟩ := h₁
      exact ⟨t₁ ∩ q, mem_join Ω π' πh ht₁ hq_mem
        ((nonempty_of_sectionProbability_pos Ω hpos₁).mono Set.inter_subset_left),
        payoff_lt_cellValue Ω hμ D hz₁ hpos₁ hb hab⟩
  calc signalValue Ω μ D πh
      < ∑ t ∈ πh.realizations, ∑ u ∈ (Signal.join Ω π' πh).realizations,
          cellValue Ω μ D (u ∩ t) := signalValue_lt_sum Ω μ D _ πh hq_mem hlt
    _ = ∑ u ∈ (Signal.join Ω π' πh).realizations, ∑ t ∈ πh.realizations,
          cellValue Ω μ D (u ∩ t) := Finset.sum_comm
    _ ≤ signalValue Ω μ D (Signal.join Ω π' πh) := sum_le_signalValue Ω hμ D _ πh hRoR

/-- The class of all decision problems is discriminating. -/
private theorem isDiscriminating_univ (Ω : Type*) : IsDiscriminating Ω Set.univ := by
  classical
  intro ω₁ ω₂ hne
  refine ⟨⟨{Pi.single ω₁ 1, Pi.single ω₂ 1}, ⟨_, Set.mem_insert _ _⟩,
    (Set.toFinite _).isCompact⟩, Set.mem_univ _, ?_⟩
  rintro ⟨a, ha, h₁, h₂⟩
  have h₁' := isMaxOn_iff.mp h₁ (Pi.single ω₁ 1) (Set.mem_insert _ _)
  have h₂' := isMaxOn_iff.mp h₂ (Pi.single ω₂ 1) (Set.mem_insert_of_mem _ rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h₂'
    exact absurd h₂' (by norm_num)
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h₁'
    exact absurd h₁' (by norm_num)

/-- **Strong Blackwell dominance is reveal-or-refine, for positive state weights.** On a
nonempty finite state space, fix weights `μ` with `μ ω > 0` for every state, not required to
sum to `1`, and use Lebesgue measure on `[0, 1]` conditional on each state: `p(s | ω)` is the
Lebesgue measure of `{x | (ω, x) ∈ s}`. A decision problem is a nonempty compact set
`A ⊆ (Ω → ℝ)` of payoff vectors. Its signal value is
`∑ s ∈ π.realizations, max a ∈ A, ∑ ω, μ ω * p(s | ω) * a ω`, with the maximum written
as `sSup`; null realizations contribute zero. A class is discriminating if each pair of
distinct states has a problem in the class with no action optimal at both states.

Write `V_𝒟` for value dominance in every problem in `𝒟`, and `B` for value dominance in
all decision problems. A signal reveals-or-refines another if every realization `s` with
`∑ ω, μ ω * p(s | ω) > 0` either has `p(s | ω) > 0` for at most one state `ω` or satisfies
`∑ ω, μ ω * p(s \ s' | ω) = 0` for some realization `s'` of the other signal.
For every discriminating class, `strengthening V_𝒟` is exactly reveal-or-refine; in
particular `strengthening B` is this same relation. If reveal-or-refine fails, there is an
auxiliary signal `πh` with `π.join πh = πh` such that `π'.join πh` has strictly higher value
than `πh` in some problem in the class and at least its value in every decision problem.
Join equality is literal.

The source states this for a prior, with `∑ ω, μ ω = 1`, and writes the second case of
reveal-or-refine as literal containment `s ⊆ s'`; it is read here up to a null set, so that the
relation does not depend on null sets. The case of weights that need not sum to `1` is derived
here.

Source: [B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals* (Section II.B,
Theorem 1, p. 2987, and the strengthened converse following its proof, p. 2988; Section IV,
Theorem 1′ and its proof, p. 2994)][brooks2024comparisons]. -/
theorem strongBlackwellDominance_iff_revealOrRefine_of_pos
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) :
    (∀ (𝒟 : Set (DecisionProblem Ω)), IsDiscriminating Ω 𝒟 →
      (∀ π π' : Signal Ω,
        strengthening Ω (valueDominates Ω μ 𝒟) π π' ↔ revealOrRefine Ω μ π π') ∧
      (∀ π π' : Signal Ω, ¬ revealOrRefine Ω μ π π' →
        ∃ πh : Signal Ω, Signal.join Ω π πh = πh ∧
          (∃ D ∈ 𝒟, signalValue Ω μ D πh <
            signalValue Ω μ D (Signal.join Ω π' πh)) ∧
          (∀ D : DecisionProblem Ω, signalValue Ω μ D πh ≤
            signalValue Ω μ D (Signal.join Ω π' πh)))) ∧
    strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ := by
  have hmain : ∀ 𝒟 : Set (DecisionProblem Ω), IsDiscriminating Ω 𝒟 → ∀ π π' : Signal Ω,
      strengthening Ω (valueDominates Ω μ 𝒟) π π' ↔ revealOrRefine Ω μ π π' := by
    intro 𝒟 h𝒟 π π'
    constructor
    · intro hstr
      by_contra hn
      obtain ⟨πh, hjoin, ⟨D, hD, hlt⟩, -⟩ := exists_auxiliary_signal Ω hμ_pos 𝒟 h𝒟 π π' hn
      have hle := hstr πh D hD
      rw [hjoin] at hle
      exact absurd hlt (not_lt.mpr hle)
    · intro h πh D _
      exact signalValue_le_of_revealOrRefine Ω hμ_pos D _ _
        (revealOrRefine_join Ω hμ_pos π π' πh h)
  refine ⟨fun 𝒟 h𝒟 => ⟨hmain 𝒟 h𝒟, exists_auxiliary_signal Ω hμ_pos 𝒟 h𝒟⟩, ?_⟩
  funext π π'
  exact propext (hmain Set.univ (isDiscriminating_univ Ω) π π')

-- The statement keeps the normalization `hμ_sum` of the source's prior, which the proof does
-- not use: `strongBlackwellDominance_iff_revealOrRefine_of_pos` needs only `hμ_pos`.
set_option linter.unusedVariables false in
/-- **Strong Blackwell dominance is reveal-or-refine.** On a nonempty finite state space,
fix a full-support prior `μ`, with `μ ω > 0` and `∑ ω, μ ω = 1`, and use Lebesgue measure
on `[0, 1]` conditional on each state. A decision problem is a nonempty compact set
`A ⊆ (Ω → ℝ)` of payoff vectors: this represents compact action spaces with utilities
continuous in the action, by taking their payoff-vector image. Its signal value is
`∑ s ∈ π.realizations, max a ∈ A, ∑ ω, μ ω * p(s | ω) * a ω`, with the maximum written
as `sSup`; null realizations contribute zero. A class is discriminating if each pair of
distinct states has a problem in the class with no action optimal at both states.

Write `V_𝒟` for value dominance in every problem in `𝒟`, and `B` for value dominance in
all decision problems. A signal reveals-or-refines another if every positive-probability
realization either has positive conditional probability in at most one state or is contained
in a realization of the other signal modulo a `μ`-null set. For every discriminating class,
`strengthening V_𝒟` is exactly reveal-or-refine; in particular `strengthening B` is this
same relation. If reveal-or-refine fails, there is an auxiliary signal `πh` with
`π.join πh = πh` such that `π'.join πh` has strictly higher value than `πh` in some problem
in the class and at least its value in every decision problem. Join equality is literal.

Source: B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
American Economic Review 114(9) (2024), 2981–3006,
https://doi.org/10.1257/aer.20230430: Section II.B, Theorem 1 (p. 2987) and the
strengthened converse following its proof (p. 2988); Section IV, Theorem 1′ (p. 2994). -/
@[nolint unusedArguments]
theorem strongBlackwellDominance_iff_revealOrRefine
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1) :
    (∀ (𝒟 : Set (DecisionProblem Ω)), IsDiscriminating Ω 𝒟 →
      (∀ π π' : Signal Ω,
        strengthening Ω (valueDominates Ω μ 𝒟) π π' ↔ revealOrRefine Ω μ π π') ∧
      (∀ π π' : Signal Ω, ¬ revealOrRefine Ω μ π π' →
        ∃ πh : Signal Ω, Signal.join Ω π πh = πh ∧
          (∃ D ∈ 𝒟, signalValue Ω μ D πh <
            signalValue Ω μ D (Signal.join Ω π' πh)) ∧
          (∀ D : DecisionProblem Ω, signalValue Ω μ D πh ≤
            signalValue Ω μ D (Signal.join Ω π' πh)))) ∧
    strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ :=
  strongBlackwellDominance_iff_revealOrRefine_of_pos Ω μ hμ_pos

end MathlibExt.Economics.StrongBlackwellDominanceWanted
