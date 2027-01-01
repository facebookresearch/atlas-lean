/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Field.GeomSum

/-!
# Stopping self-consistency at the first unanimous window

A language model answers a question several times, in windows of $w \ge 1$ answers, and
early-stopping self-consistency stops at the first window whose $w$ answers agree, returning that
answer, after at most $N$ windows. The windows are independent, and the $w$ answers of a window are
independent with one law $p$ on a finite set of answers. Let $S = \sum_a p(a)^w$, the probability
that a window is unanimous; it is positive. Given an early stop, which has positive probability for
$N \ge 1$, the answer is $j$ with probability $p(j)^w / S$, whatever $N$: the rule returns an answer
with the law proportional to $p(j)^w$.

* `cond_stopsWith`: for $N \ge 1$, given an early stop within $N$ windows, the answer is $j$ with
  probability $p(j)^w / S$.
* `measureReal_stopsWith`: for every $N$, the early stop within $N$ windows happens with answer $j$
  with probability $p(j)^w (1 - (1 - S)^N) / S$, and with some answer with probability
  $1 - (1 - S)^N$; and $S > 0$.
* `integral_windowsDrawn`: for every $N$, the mean number of windows drawn is $(1 - (1 - S)^N) / S$.
* `IsUnanimous`, `StopsWith`, `windowsDrawn`: a unanimous window, the early stop within $N$ windows
  with a given answer, and the number of windows drawn among the first $N$, window $k$ being drawn
  if and only if no earlier window is unanimous.

**Reading.** Under the same assumptions, for three answers of probabilities $1/2$, $1/4$ and $1/4$
and windows of $w = 2$ answers, $S = 3/8$: given an early stop, the most likely answer is returned
with probability $2/3$, more than its $1/2$, whatever $N \ge 1$, and with $N = 1$ an early stop has
probability $3/8$ (tests).

## References

* Y. Li et al., *Escape Sky-high Cost: Early-stopping Self-Consistency for Multi-step Reasoning*,
  ICLR 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.EarlyStoppingSelfConsistency

open MeasureTheory ProbabilityTheory Finset

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {w : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A unanimous window.** A window $y$ of $w$ answers is unanimous when all its answers are equal:
$y = (a, \dots, a)$ for some answer $a$.

Source: the stopping condition of Y. Li et al., *Escape Sky-high Cost: Early-stopping
Self-Consistency for Multi-step Reasoning*, ICLR 2024; written here as notation. -/
def IsUnanimous (y : Fin w → α) : Prop := ∃ a, y = fun _ => a

/-- **Whether a window is unanimous is decidable.** For a finite set of answers with decidable
equality, unanimity of a window is decided by checking the finitely many constant windows.

Source: introduced here, as notation. -/
instance [DecidableEq α] : DecidablePred (IsUnanimous (α := α) (w := w)) := fun y => by
  unfold IsUnanimous
  infer_instance

/-- **The early stop within $N$ windows, with answer $j$.** For windows $W_0, W_1, \dots$ of $w$
answers, $N \in \mathbb{N}$ and an answer $j$, the rule stops early with answer $j$ when some window
$W_k$ with $k < N$ is $(j, \dots, j)$ and no earlier window is unanimous. What the rule returns when
no window among the first $N$ is unanimous is not part of the definition.

Source: the rule of Y. Li et al., *Escape Sky-high Cost: Early-stopping Self-Consistency for
Multi-step Reasoning*, ICLR 2024, with at most $N$ windows; written here as notation. -/
def StopsWith (W : ℕ → Ω → Fin w → α) (N : ℕ) (j : α) (ω : Ω) : Prop :=
  ∃ k < N, W k ω = (fun _ => j) ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)

/-- **The number of windows drawn.** For windows $W_0, W_1, \dots$ and $N \in \mathbb{N}$, the
number of $k < N$ such that no window before $W_k$ is unanimous: window $k$ is drawn if and only if
no earlier window is unanimous.

Source: the cost of the rule of Y. Li et al., *Escape Sky-high Cost: Early-stopping Self-Consistency
for Multi-step Reasoning*, ICLR 2024; written here as notation. -/
noncomputable def windowsDrawn [DecidableEq α] (W : ℕ → Ω → Fin w → α) (N : ℕ) (ω : Ω) : ℕ :=
  #{k ∈ range N | ∀ k' < k, ¬ IsUnanimous (W k' ω)}

-- the unanimous vectors form a measurable set
omit [Fintype α] in
private theorem measurableSet_unanimous [Finite α] :
    MeasurableSet {y : Fin w → α | IsUnanimous y} :=
  (Set.toFinite _).measurableSet

section Window

variable {W : ℕ → Ω → Fin w → α} {p : α → ℝ}

-- a unanimous window with a given answer has the probability `p j ^ w`
omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [IsProbabilityMeasure P] in
private theorem real_const (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i)) (k : ℕ) (j : α) :
    P.real (W k ⁻¹' {fun _ => j}) = p j ^ w := by
  rw [hp, prod_const, card_univ, Fintype.card_fin]

-- a window is unanimous with probability `S`
private theorem real_unanimous (hW : ∀ k, Measurable (W k))
    (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i)) (hw : 1 ≤ w) (k : ℕ) :
    P.real (W k ⁻¹' {y | IsUnanimous y}) = ∑ a, p a ^ w := by
  let _ : DecidableEq α := (Fintype.equivFin α).decidableEq
  have hinj : Function.Injective (fun a : α => (fun _ : Fin w => a)) := fun a b h =>
    congrFun h ⟨0, hw⟩
  have hset : {y : Fin w → α | IsUnanimous y} =
      ↑(univ.image fun a : α => (fun _ : Fin w => a)) := by
    ext y
    simp [IsUnanimous, eq_comm]
  rw [hset, ← sum_measureReal_preimage_singleton _ fun y _ => hW k (measurableSet_singleton y),
    sum_image fun a _ b _ h => hinj h]
  exact sum_congr rfl fun a _ => real_const hp k a

-- the probabilities of the unanimous windows sum to a positive number at most one
private theorem sum_pow_pos_le (hW : ∀ k, Measurable (W k))
    (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i)) (hw : 1 ≤ w) :
    0 < ∑ a, p a ^ w ∧ ∑ a, p a ^ w ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hsum : (∑ a, p a) ^ w = 1 := by
      have h1 : ∑ y : Fin w → α, P.real (W 0 ⁻¹' {y}) = 1 := by
        rw [sum_measureReal_preimage_singleton univ fun y _ => hW 0 (measurableSet_singleton y)]
        simp
      simp only [hp] at h1
      rw [← h1, ← Fintype.prod_sum (fun _ a => p a), prod_const, card_univ, Fintype.card_fin]
    have hnn : ∀ a, 0 ≤ p a ^ w := fun a => by
      rw [← real_const hp 0 a]
      exact measureReal_nonneg
    rcases (sum_nonneg fun a _ => hnn a).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ a, p a = 0 := fun a => by
        have := (sum_eq_zero_iff_of_nonneg fun a _ => hnn a).1 h.symm a (mem_univ a)
        exact pow_eq_zero_iff (by omega) |>.1 this
      simp [hz, zero_pow (by omega : w ≠ 0)] at hsum
  · rw [← real_unanimous hW hp hw 0]
    exact measureReal_le_one

-- by independence, the first `k` windows are not unanimous and window `k` lies in `B`
private theorem real_first (hW : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i)) (hw : 1 ≤ w) {B : Set (Fin w → α)}
    {b : ℝ} (hB : ∀ k, P.real (W k ⁻¹' B) = b) (k : ℕ) :
    P.real {ω | W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
      (1 - ∑ a, p a ^ w) ^ k * b := by
  set sets : ℕ → Set (Fin w → α) := fun i => if i < k then {y | IsUnanimous y}ᶜ else B
  have hset : {ω | W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
      ⋂ i ∈ range (k + 1), W i ⁻¹' sets i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_range, Set.mem_preimage, sets]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      split_ifs with h
      · exact hlt i h
      · rw [show i = k by omega]; exact hk
    · intro h
      refine ⟨?_, fun k' hk' => ?_⟩
      · have := h k (by omega)
        rwa [ite_eq_right (lt_irrefl k)] at this
      · have := h k' (by omega)
        rwa [ite_eq_left hk'] at this
  have hmeas : ∀ i ∈ range (k + 1), MeasurableSet (sets i) := fun i _ =>
    (Set.toFinite _).measurableSet
  have h1 : ∀ i ∈ range k, (P (W i ⁻¹' sets i)).toReal = 1 - ∑ a, p a ^ w := fun i hi => by
    rw [show sets i = {y | IsUnanimous y}ᶜ from ite_eq_left (mem_range.1 hi), ← measureReal_def,
      Set.preimage_compl, probReal_compl_eq_one_sub (hW i measurableSet_unanimous),
      real_unanimous hW hp hw]
  have h2 : (P (W k ⁻¹' sets k)).toReal = b := by
    rw [show sets k = B from ite_eq_right (lt_irrefl k), ← measureReal_def, hB]
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ hmeas, ENNReal.toReal_prod,
    prod_range_succ, prod_congr rfl h1, prod_const, card_range, h2]

-- the early stops within `N` windows, with the unanimous window in `B`
private theorem real_stop (hW : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i)) (hw : 1 ≤ w) {B : Set (Fin w → α)}
    (hBU : B ⊆ {y | IsUnanimous y}) (hBm : MeasurableSet B) {b : ℝ}
    (hB : ∀ k, P.real (W k ⁻¹' B) = b) (N : ℕ) :
    P.real {ω | ∃ k < N, W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
      b * ∑ k ∈ range N, (1 - ∑ a, p a ^ w) ^ k := by
  have hset : {ω | ∃ k < N, W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
      ⋃ k ∈ range N, {ω | W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
  have hdisj : Set.PairwiseDisjoint (↑(range N))
      fun k => {ω | W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} := by
    intro k _ m _ hkm
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hkm with h | h
    · exact h2.2 k h (hBU h1.1)
    · exact h1.2 m h (hBU h2.1)
  have hmeas : ∀ k ∈ range N,
      MeasurableSet {ω | W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} := by
    intro k _
    have : {ω | W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
        W k ⁻¹' B ∩ ⋂ k' ∈ range k, W k' ⁻¹' {y | IsUnanimous y}ᶜ := by
      ext ω
      simp
    rw [this]
    exact (hW k hBm).inter
      (Finset.measurableSet_biInter _ fun k' _ => hW k' measurableSet_unanimous.compl)
  rw [hset, measureReal_biUnion_finset hdisj hmeas, mul_sum]
  exact sum_congr rfl fun k _ => by rw [real_first hW hind hp hw hB, mul_comm]

-- the early stops within `N` windows form a measurable set
omit [Fintype α] in
private theorem measurableSet_stop [Finite α] (hW : ∀ k, Measurable (W k)) {B : Set (Fin w → α)}
    (hBm : MeasurableSet B) (N : ℕ) :
    MeasurableSet {ω | ∃ k < N, W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} := by
  have : {ω | ∃ k < N, W k ω ∈ B ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
      ⋃ k ∈ range N, (W k ⁻¹' B ∩ ⋂ k' ∈ range k, W k' ⁻¹' {y | IsUnanimous y}ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_compl_iff, mem_range, exists_prop]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ => (hW k hBm).inter
    (Finset.measurableSet_biInter _ fun k' _ => hW k' measurableSet_unanimous.compl)

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] [IsProbabilityMeasure P] in
-- an early stop with answer `j` is an early stop with a unanimous window in `{j, …, j}`
private theorem setOf_stopsWith (N : ℕ) (j : α) :
    {ω | StopsWith W N j ω} =
      {ω | ∃ k < N, W k ω ∈ ({fun _ => j} : Set (Fin w → α)) ∧
        ∀ k' < k, ¬ IsUnanimous (W k' ω)} := by
  ext ω
  simp [StopsWith]

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] [IsProbabilityMeasure P] in
-- an early stop with some answer is an early stop with a unanimous window
private theorem setOf_stops (N : ℕ) :
    {ω | ∃ j, StopsWith W N j ω} =
      {ω | ∃ k < N, W k ω ∈ {y | IsUnanimous y} ∧ ∀ k' < k, ¬ IsUnanimous (W k' ω)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, StopsWith, IsUnanimous]
  constructor
  · rintro ⟨j, k, hk, h1, h2⟩
    exact ⟨k, hk, ⟨j, h1⟩, h2⟩
  · rintro ⟨k, hk, ⟨a, ha⟩, h2⟩
    exact ⟨a, k, hk, ha, h2⟩

end Window

/-- **For independent windows of $w \ge 1$ independent answers of one law $p$, the early stop within
$N$ windows happens with answer $j$ with probability $p(j)^w (1 - (1 - S)^N) / S$, and with some
answer with
probability $1 - (1 - S)^N$, where $S = \sum_a p(a)^w > 0$.** On a probability space, let the
windows $W_0, W_1, \dots$ of $w \ge 1$ answers in a finite set be measurable and independent, with
$P(W_k = y) = \prod_i p(y_i)$ for every window $k$ and every $y$. For every $N \in \mathbb{N}$, the
two probabilities are as stated, both $0$ for $N = 0$, and $S > 0$.

Source: derived here. -/
theorem measureReal_stopsWith {W : ℕ → Ω → Fin w → α} (hW : ∀ k, Measurable (W k))
    (hind : iIndepFun W P) {p : α → ℝ} (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i))
    (hw : 1 ≤ w) (N : ℕ) :
    (∀ j, P.real {ω | StopsWith W N j ω} =
      p j ^ w * (1 - (1 - ∑ a, p a ^ w) ^ N) / ∑ a, p a ^ w) ∧
    P.real {ω | ∃ j, StopsWith W N j ω} = 1 - (1 - ∑ a, p a ^ w) ^ N ∧ 0 < ∑ a, p a ^ w := by
  obtain ⟨hS0, -⟩ := sum_pow_pos_le hW hp hw
  have hgeom : ∑ k ∈ range N, (1 - ∑ a, p a ^ w) ^ k =
      (1 - (1 - ∑ a, p a ^ w) ^ N) / ∑ a, p a ^ w := by
    rw [geom_sum_eq (by linarith), show 1 - ∑ a, p a ^ w - 1 = -∑ a, p a ^ w by ring, div_neg,
      ← neg_div, neg_sub]
  refine ⟨fun j => ?_, ?_, hS0⟩
  · rw [setOf_stopsWith, real_stop hW hind hp hw (by rintro y rfl; exact ⟨j, rfl⟩)
      (measurableSet_singleton _) (fun k => real_const hp k j), hgeom, mul_div_assoc]
  · rw [setOf_stops, real_stop hW hind hp hw subset_rfl measurableSet_unanimous
      (real_unanimous hW hp hw), hgeom]
    field_simp

/-- **For independent windows of $w \ge 1$ independent answers of one law $p$ and $N \ge 1$, given
an early stop within $N$ windows, the answer is $j$ with probability $p(j)^w / S$, where
$S = \sum_a p(a)^w$.** On
a probability space, let the windows $W_0, W_1, \dots$ of $w \ge 1$ answers in a finite set be
measurable and independent, with $P(W_k = y) = \prod_i p(y_i)$ for every window $k$ and every $y$:
each window is a block of $w$ independent answers of law $p$. For $N \ge 1$ the event of an early
stop within $N$ windows has positive probability, since $S > 0$, and the conditional probability,
given that event, of the early stop with answer $j$ is $p(j)^w / S$, whatever $N$.

Source: derived here. -/
theorem cond_stopsWith {W : ℕ → Ω → Fin w → α} (hW : ∀ k, Measurable (W k))
    (hind : iIndepFun W P) {p : α → ℝ} (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i))
    (hw : 1 ≤ w) {N : ℕ} (hN : 1 ≤ N) (j : α) :
    (P[|{ω | ∃ a, StopsWith W N a ω}]).real {ω | StopsWith W N j ω} =
      p j ^ w / ∑ a, p a ^ w := by
  obtain ⟨hS0, hS1⟩ := sum_pow_pos_le hW hp hw
  obtain ⟨hj, hall, -⟩ := measureReal_stopsWith hW hind hp hw N
  have hT : MeasurableSet {ω | ∃ a, StopsWith W N a ω} := by
    rw [setOf_stops]; exact measurableSet_stop hW measurableSet_unanimous N
  have hsub : {ω | ∃ a, StopsWith W N a ω} ∩ {ω | StopsWith W N j ω} =
      {ω | StopsWith W N j ω} := Set.inter_eq_right.2 fun ω h => ⟨j, h⟩
  have hlt : (1 - ∑ a, p a ^ w) ^ N < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  rw [measureReal_def, cond_apply hT, hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hj, hall]
  have hne : 1 - (1 - ∑ a, p a ^ w) ^ N ≠ 0 := by linarith
  field_simp

/-- **For independent windows of $w \ge 1$ independent answers of one law $p$, the mean number of
windows drawn within $N$ is $(1 - (1 - S)^N) / S$, where $S = \sum_a p(a)^w$.** On a probability
space, let the
windows $W_0, W_1, \dots$ of $w \ge 1$ answers in a finite set be measurable and independent, with
$P(W_k = y) = \prod_i p(y_i)$ for every window $k$ and every $y$. For every $N \in \mathbb{N}$, the
mean number of windows drawn among the first $N$ is $(1 - (1 - S)^N) / S$.

Source: derived here. -/
theorem integral_windowsDrawn [DecidableEq α] {W : ℕ → Ω → Fin w → α} (hW : ∀ k, Measurable (W k))
    (hind : iIndepFun W P) {p : α → ℝ} (hp : ∀ k y, P.real (W k ⁻¹' {y}) = ∏ i, p (y i))
    (hw : 1 ≤ w) (N : ℕ) :
    ∫ ω, (windowsDrawn W N ω : ℝ) ∂P = (1 - (1 - ∑ a, p a ^ w) ^ N) / ∑ a, p a ^ w := by
  obtain ⟨hS0, -⟩ := sum_pow_pos_le hW hp hw
  -- window `k` is drawn when no earlier window is unanimous
  have hmeas : ∀ k, MeasurableSet {ω | ∀ k' < k, ¬ IsUnanimous (W k' ω)} := fun k => by
    have : {ω | ∀ k' < k, ¬ IsUnanimous (W k' ω)} =
        ⋂ k' ∈ range k, W k' ⁻¹' {y | IsUnanimous y}ᶜ := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun k' _ => hW k' measurableSet_unanimous.compl
  have hdrawn : (fun ω => (windowsDrawn W N ω : ℝ)) = fun ω =>
      ∑ k ∈ range N, {ω | ∀ k' < k, ¬ IsUnanimous (W k' ω)}.indicator 1 ω := by
    funext ω
    rw [windowsDrawn, Finset.natCast_card_filter]
    exact sum_congr rfl fun k _ => by simp [Set.indicator_apply]
  have hk : ∀ k, P.real {ω | ∀ k' < k, ¬ IsUnanimous (W k' ω)} = (1 - ∑ a, p a ^ w) ^ k := by
    intro k
    have := real_first hW hind hp hw (B := Set.univ) (b := 1) (fun k => by simp) k
    simpa using this
  rw [hdrawn, integral_finsetSum _ fun k _ =>
    Integrable.indicator (f := (1 : Ω → ℝ)) (integrable_const _) (hmeas k)]
  simp only [integral_indicator_one (hmeas _), hk]
  rw [geom_sum_eq (by linarith), show 1 - ∑ a, p a ^ w - 1 = -∑ a, p a ^ w by ring, div_neg,
    ← neg_div, neg_sub]

end Cslib.MachineLearning.LanguageModels.EarlyStoppingSelfConsistency
