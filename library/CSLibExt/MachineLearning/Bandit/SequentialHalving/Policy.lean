/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Schedule
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Sequential halving: the policy and its runs on reward stacks

Sequential halving (Karnin, Koren and Somekh, Algorithm 2) plays a stochastic bandit with $k$
arms for a budget of $T$ pulls in $R = \lceil \log_2 k \rceil$ phases. Phase $r$ samples each arm
of the current set $S_r$ of arms in play $t_r$ times and keeps the $\lceil |S_r| / 2 \rceil$
arms of $S_r$ whose average reward over the samples of that phase is largest; the arm in
$S_R$ is recommended. This file defines the selection rule, the survivor sets and the
recommendation on reward stacks, where the samples numbered $b_r, \dots, b_r + t_r - 1$ of an
arm are its samples of phase $r$.

## Main definitions

* The selection rule, which keeps the $\lceil |S| / 2 \rceil$ arms of a set $S$ of largest
  score, ties broken toward the smaller index, and the survivor sets
  $S_0 \supseteq S_1 \supseteq \dots$ of a sequence of scores.
* The phase scores of reward stacks: the average of the samples numbered
  $b_r, \dots, b_r + t_r - 1$ of an arm, and the survivor sets and the recommendation of the
  stacks.

## Main statements

* The survivor set of phase $r$ has $m_r$ arms; for $k \ge 1$ the last one is the singleton of
  the recommendation.
* If the recommendation is not an arm $i$, there is a phase $r < R$ with $i \in S_r$ and
  $i \notin S_{r+1}$; and if an arm $i \in S_r$ is not kept in phase $r$, at least
  $\lceil m_r / 2 \rceil$ other arms have a phase-$r$ score at least that of $i$.
* The survivor set of phase $r$ depends only on the samples numbered below $b_r$, and the
  events and the recommendation are measurable in the stacks.

## Conventions

As in the reward-stack model of this library, arms, samples, phases and rounds are counted from
$0$: the entry $x_{s,i}$ of the stacks $x$ is the sample numbered $s$ of arm $i$. The ceiling
$\lceil m / 2 \rceil$ is the natural-number quotient $\lfloor (m + 1) / 2 \rfloor$, and a phase
score with $t_r = 0$ samples is $0$, since division by zero is $0$.

## References

* Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
  Proceedings of the 30th International Conference on Machine Learning (ICML 2013), Atlanta,
  PMLR 28(3), 2013, pp. 1238–1246 (article), Algorithm 2 (Sequential Halving, p. 1243), Theorem 4.1
  (p. 1242) and
  Lemma 4.3 (p. 1243); copy read at http://proceedings.mlr.press/v28/karnin13.pdf; publisher record
  https://proceedings.mlr.press/v28/karnin13.html.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit.SequentialHalving

variable {k : ℕ}

/-! ### The selection rule -/

/-- **Selection rule of sequential halving.** For scores $s = (s_0, \dots, s_{k-1})$ of the
$k$ arms and a set $S$ of arms, the set of the $\lceil |S| / 2 \rceil$ arms of $S$ of largest
score: an arm $i \in S$ is kept when fewer than $\lceil |S| / 2 \rceil$ arms $j \in S$ rank
ahead of $i$, where $j$ ranks ahead of $i$ when $s_i < s_j$, or $s_i = s_j$ and $j < i$, so
that ties are broken toward the smaller index. Here $\lceil |S| / 2 \rceil$ is the
natural-number quotient $\lfloor (|S| + 1) / 2 \rfloor$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 4 (p. 1243) (states that $S_{r+1}$ is the set of
$\lceil |S_r| / 2 \rceil$ arms in $S_r$ with the largest empirical average); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state a tie-breaking rule. -/
noncomputable def keep (s : Fin k → ℝ) (S : Finset (Fin k)) : Finset (Fin k) :=
  S.filter fun i ↦ (S.filter fun j ↦ s i < s j ∨ (s i = s j ∧ j < i)).card < (S.card + 1) / 2

/- The ranking key: score first, then the reversed index. -/
private def rankKey (s : Fin k → ℝ) (i : Fin k) : Lex (ℝ × (Fin k)ᵒᵈ) :=
  toLex (s i, OrderDual.toDual i)

private theorem ranks_iff (s : Fin k → ℝ) (i j : Fin k) :
    (s i < s j ∨ (s i = s j ∧ j < i)) ↔ rankKey s i < rankKey s j := by
  simp [rankKey, Prod.Lex.lt_iff]

/-- **Counting the elements of a finite set that fewer than $c$ elements rank ahead of.** Let $f$ be
a map from a set $\alpha$ to a linearly ordered set, let $S$ be a finite subset of $\alpha$ on which
$f$ is injective, let $c$ be a natural number, and say that $j$ ranks ahead of $i$ when $f(i) <
f(j)$. Then exactly $\min(c, |S|)$ elements $i \in S$ have fewer than $c$ elements $j \in S$ ranked
ahead of them.

Source: derived here. -/
theorem card_filter_rank_lt {α β : Type*} [LinearOrder β] (f : α → β)
    (r : α → α → Prop) [DecidableRel r] (hr : ∀ i j, r j i ↔ f i < f j)
    (S : Finset α) (hf : Set.InjOn f S) (c : ℕ) :
    (S.filter fun i ↦ (S.filter fun j ↦ r j i).card < c).card = min c S.card := by
  classical
  revert hf c
  refine Finset.induction_on_max_value f S ?_ ?_
  · intro _ c
    simp
  · intro a s ha hmax ih hf c
    have hfs : Set.InjOn f s := hf.mono (by simp)
    have hlt : ∀ x ∈ s, f x < f a := fun x hx ↦ lt_of_le_of_ne (hmax x hx) fun h ↦
      ha (hf (by simp [hx]) (by simp) h ▸ hx)
    have hfa : (insert a s).filter (fun j ↦ r j a) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 ?_
      intro j hj
      rw [hr]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact lt_irrefl _
      · exact not_lt.2 (hmax j hj)
    have hfx : ∀ x ∈ s, ((insert a s).filter fun j ↦ r j x).card =
        (s.filter fun j ↦ r j x).card + 1 := by
      intro x hx
      have hax : r a x := (hr x a).2 (hlt x hx)
      simp only [Finset.filter_insert, hax, ↓reduceIte]
      rw [Finset.card_insert_of_notMem]
      simp [ha]
    have hcongr : s.filter (fun i ↦ ((insert a s).filter fun j ↦ r j i).card < c) =
        s.filter (fun i ↦ (s.filter fun j ↦ r j i).card < c - 1) := by
      refine Finset.filter_congr fun x hx ↦ ?_
      rw [hfx x hx]
      omega
    rw [Finset.filter_insert, hfa, Finset.card_empty, hcongr, Finset.card_insert_of_notMem ha]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · simp only [hc, ↓reduceIte]
      rw [Finset.card_insert_of_notMem, ih hfs]
      · omega
      · simp [ha]

/-- **The selection rule keeps half of the arms.** For scores $s$ of the $k$ arms and every set
$S$ of arms, the selection rule of sequential halving keeps exactly $\lceil |S| / 2 \rceil$ arms
of $S$, the natural-number quotient $\lfloor (|S| + 1) / 2 \rfloor$, whatever the ties among the
scores.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 4 (p. 1243) (states that $S_{r+1}$ is a set of
$\lceil |S_r| / 2 \rceil$ arms
of $S_r$); copy read at http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state a
tie-breaking rule. -/
theorem card_keep (s : Fin k → ℝ) (S : Finset (Fin k)) :
    (keep s S).card = (S.card + 1) / 2 := by
  have hinj : Set.InjOn (rankKey s) S := fun i _ j _ h ↦ by
    simpa [rankKey] using congrArg (fun p ↦ OrderDual.ofDual (ofLex p).2) h
  exact (card_filter_rank_lt (rankKey s) (fun j i ↦ s i < s j ∨ (s i = s j ∧ j < i))
    (fun i j ↦ ranks_iff s i j) S hinj _).trans (by omega)

private theorem keep_subset (s : Fin k → ℝ) (S : Finset (Fin k)) : keep s S ⊆ S :=
  Finset.filter_subset _ _

private theorem keep_congr {s s' : Fin k → ℝ} {S : Finset (Fin k)} (h : ∀ i ∈ S, s i = s' i) :
    keep s S = keep s' S := by
  unfold keep
  refine Finset.filter_congr fun i hi ↦ ?_
  have : S.filter (fun j ↦ s i < s j ∨ (s i = s j ∧ j < i)) =
      S.filter (fun j ↦ s' i < s' j ∨ (s' i = s' j ∧ j < i)) :=
    Finset.filter_congr fun j hj ↦ by rw [h i hi, h j hj]
  rw [this]

private theorem keep_congr_lt {s s' : Fin k → ℝ} (S : Finset (Fin k))
    (h : ∀ i j, s i < s j ↔ s' i < s' j) : keep s S = keep s' S := by
  have he : ∀ (t : Fin k → ℝ) (i j : Fin k), t i = t j ↔ ¬ t i < t j ∧ ¬ t j < t i :=
    fun t i j ↦ by
      rw [not_lt, not_lt]
      exact ⟨fun e ↦ ⟨e.ge, e.le⟩, fun ⟨a, b⟩ ↦ le_antisymm b a⟩
  unfold keep
  refine Finset.filter_congr fun i _ ↦ ?_
  have : S.filter (fun j ↦ s i < s j ∨ (s i = s j ∧ j < i)) =
      S.filter (fun j ↦ s' i < s' j ∨ (s' i = s' j ∧ j < i)) :=
    Finset.filter_congr fun j _ ↦ by rw [he s, he s', h i j, h j i]
  rw [this]

private theorem exists_witness_keep {s : Fin k → ℝ} {S : Finset (Fin k)} {i : Fin k}
    (hi : i ∈ S) (hout : i ∉ keep s S) :
    ∃ W : Finset (Fin k), (S.card + 1) / 2 ≤ W.card ∧ ∀ j ∈ W, j ∈ S ∧ j ≠ i ∧ s i ≤ s j := by
  refine ⟨S.filter fun j ↦ s i < s j ∨ (s i = s j ∧ j < i), ?_, fun j hj ↦ ?_⟩
  · by_contra h
    exact hout (Finset.mem_filter.2 ⟨hi, not_le.1 h⟩)
  · obtain ⟨hjS, hb⟩ := Finset.mem_filter.1 hj
    refine ⟨hjS, ?_, ?_⟩
    · rintro rfl
      rcases hb with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    · rcases hb with h | ⟨h, _⟩
      · exact h.le
      · exact h.le

/- The set of scores on which the selection rule returns a given set is measurable: the rule
depends only on the strict comparisons of the scores. -/
private theorem measurableSet_keep_eq (V U : Finset (Fin k)) :
    MeasurableSet {s : Fin k → ℝ | keep s V = U} := by
  let c : (Fin k → ℝ) → (Fin k × Fin k → Bool) := fun s p ↦ decide (s p.1 < s p.2)
  have hc : Measurable c := by
    refine measurable_pi_iff.2 fun p ↦ measurable_to_countable' fun b ↦ ?_
    cases b
    · have : (fun s : Fin k → ℝ ↦ c s p) ⁻¹' {false} = {s | s p.2 ≤ s p.1} := by
        ext s
        simp [c]
      rw [this]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · have : (fun s : Fin k → ℝ ↦ c s p) ⁻¹' {true} = {s | s p.1 < s p.2} := by
        ext s
        simp [c]
      rw [this]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have key : {s : Fin k → ℝ | keep s V = U} = c ⁻¹' (c '' {s | keep s V = U}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro s ⟨s', hs', hcs⟩
    have hk : keep s V = keep s' V := keep_congr_lt V fun i j ↦ by
      have := congrFun hcs (i, j)
      simpa [c] using this.symm
    exact hk.trans hs'
  rw [key]
  exact hc (Set.toFinite _).measurableSet

/-! ### Survivor sets of a sequence of scores -/

/-- **Survivor sets of sequential halving.** For a sequence of scores $s^r = (s^r_i)$ of the
$k$ arms, one for each phase $r$, the survivor sets $S_0, S_1, \dots$: $S_0$ is the set
$\{0, \dots, k - 1\}$ of all arms, and $S_{r+1}$ is the set of the $\lceil |S_r| / 2 \rceil$
arms of $S_r$ of largest score $s^r$, ties broken toward the smaller index.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, lines 1 and 4 (p. 1243) (state $S_0 = [n]$ and the choice of
$S_{r+1}$ by the
empirical averages of phase $r$); copy read at http://proceedings.mlr.press/v28/karnin13.pdf; the
source does not state a tie-breaking rule. -/
noncomputable def survivorsOf (score : ℕ → Fin k → ℝ) : ℕ → Finset (Fin k)
  | 0 => univ
  | r + 1 => keep (score r) (survivorsOf score r)

private theorem survivorsOf_succ (score : ℕ → Fin k → ℝ) (r : ℕ) :
    survivorsOf score (r + 1) = keep (score r) (survivorsOf score r) := rfl

private theorem card_survivorsOf (score : ℕ → Fin k → ℝ) (r : ℕ) :
    (survivorsOf score r).card = survivorCount k r := by
  induction r with
  | zero => simp [survivorsOf, survivorCount]
  | succ r ih =>
    rw [survivorsOf_succ, card_keep, ih]
    rfl

private theorem survivorsOf_anti (score : ℕ → Fin k → ℝ) : Antitone (survivorsOf score) :=
  antitone_nat_of_succ_le fun _ ↦ keep_subset _ _

private theorem survivorsOf_congr {score score' : ℕ → Fin k → ℝ} {r : ℕ}
    (h : ∀ r' < r, ∀ i ∈ survivorsOf score r', score r' i = score' r' i) :
    survivorsOf score r = survivorsOf score' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ih' := ih fun r' hr' i hi ↦ h r' (by omega) i hi
    rw [survivorsOf_succ, survivorsOf_succ, ← ih']
    exact keep_congr (h r (by omega))

private theorem exists_phase_of_not_mem {score : ℕ → Fin k → ℝ} {r : ℕ} {i : Fin k}
    (h : i ∉ survivorsOf score r) :
    ∃ r' < r, i ∈ survivorsOf score r' ∧ i ∉ survivorsOf score (r' + 1) := by
  induction r with
  | zero => simp [survivorsOf] at h
  | succ r ih =>
    by_cases hr : i ∈ survivorsOf score r
    · exact ⟨r, Nat.lt_succ_self r, hr, h⟩
    · obtain ⟨r', hr', h1, h2⟩ := ih hr
      exact ⟨r', by omega, h1, h2⟩

/- The fibres of the survivor sets of measurable scores are measurable. -/
private theorem measurableSet_survivorsOf_eq {α : Type*} [MeasurableSpace α]
    (score : α → ℕ → Fin k → ℝ) (hs : ∀ r, Measurable fun a ↦ score a r) (r : ℕ)
    (U : Finset (Fin k)) : MeasurableSet {a | survivorsOf (score a) r = U} := by
  induction r generalizing U with
  | zero =>
    simp only [survivorsOf]
    exact MeasurableSet.const _
  | succ r ih =>
    have : {a | survivorsOf (score a) (r + 1) = U} = ⋃ V : Finset (Fin k),
        {a | survivorsOf (score a) r = V} ∩ (fun a ↦ score a r) ⁻¹' {s | keep s V = U} := by
      ext a
      simp only [survivorsOf_succ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨V, hV, h⟩ ↦ by rw [hV]; exact h⟩
    rw [this]
    exact MeasurableSet.iUnion fun V ↦ (ih V).inter (hs r (measurableSet_keep_eq V U))

/-! ### Enumeration of a set of arms -/

/-- **Enumeration of a set of arms.** For $k \ge 1$ arms, a set $S$ of arms and a natural number
$q$, the arm numbered $q$ of $S$ in increasing order, counted from $0$, when $q < |S|$, and the
arm $0$ otherwise.

Source: introduced here, for the sampling order and the output of Algorithm 2 (p. 1243) of Z.
Karnin, T. Koren
and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th
International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article);
copy read
at http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state an order of the pulls.
-/
noncomputable def nthSmallest [NeZero k] (S : Finset (Fin k)) (q : ℕ) : Fin k :=
  if hq : q < S.card then S.orderEmbOfFin rfl ⟨q, hq⟩ else 0

private theorem nthSmallest_of_lt [NeZero k] {S : Finset (Fin k)} {q : ℕ} (hq : q < S.card) :
    nthSmallest S q = S.orderEmbOfFin rfl ⟨q, hq⟩ := by
  simp [nthSmallest, hq]

private theorem nthSmallest_mem [NeZero k] {S : Finset (Fin k)} {q : ℕ} (hq : q < S.card) :
    nthSmallest S q ∈ S := by
  rw [nthSmallest_of_lt hq]
  exact S.orderEmbOfFin_mem rfl _

private theorem nthSmallest_inj [NeZero k] {S : Finset (Fin k)} {q q' : ℕ} (hq : q < S.card)
    (hq' : q' < S.card) (h : nthSmallest S q = nthSmallest S q') : q = q' := by
  rw [nthSmallest_of_lt hq, nthSmallest_of_lt hq'] at h
  exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective h)

private theorem exists_nthSmallest_eq [NeZero k] {S : Finset (Fin k)} {i : Fin k} (hi : i ∈ S) :
    ∃ q < S.card, nthSmallest S q = i := by
  have : i ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨q, hq⟩ := this
  exact ⟨q, q.isLt, by rw [nthSmallest_of_lt q.isLt]; exact hq⟩

private theorem eq_singleton_nthSmallest [NeZero k] {S : Finset (Fin k)} (h : S.card = 1) :
    S = {nthSmallest S 0} := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
  have := nthSmallest_mem (S := {a}) (q := 0) (by simp)
  rw [Finset.mem_singleton] at this
  rw [this]

/-! ### Phase scores, survivor sets and the recommendation of reward stacks -/

/-- **Phase scores of sequential halving on reward stacks.** For $k$ arms, a budget of $T$
pulls and reward stacks $x = (x_{s,i})$, where $x_{s,i}$ is the sample numbered $s$ (from $0$)
of arm $i$, the score of arm $i$ in phase $r$ is the average
$$\hat p^r_i = \frac{1}{t_r} \sum_{j < t_r} x_{b_r + j, i}$$
of its samples numbered $b_r, \dots, b_r + t_r - 1$, where
$t_r = \lfloor T / (m_r R) \rfloor$ is the phase length and $b_r = \sum_{s < r} t_s$ the stack
offset. It is $0$ when $t_r = 0$, since division by zero is $0$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 3 (p. 1243) (states that $\hat p^r_i$ is the average
reward of the $t_r$
samples of arm $i$ in round $r$); copy read at http://proceedings.mlr.press/v28/karnin13.pdf; the
source does not state reward stacks. -/
noncomputable def phaseScore (k T : ℕ) (x : ℕ → Fin k → ℝ) (r : ℕ) (i : Fin k) : ℝ :=
  (∑ j ∈ range (phaseLength k T r), x (stackOffset k T r + j) i) / phaseLength k T r

/-- **Survivor sets of sequential halving on reward stacks.** For $k$ arms, a budget of $T$
pulls and reward stacks $x$, the survivor sets $S_0, S_1, \dots$: $S_0$ is the set of all arms,
and $S_{r+1}$ is the set of the $\lceil |S_r| / 2 \rceil$ arms of $S_r$ of largest phase score
$\hat p^r_i$ (the average of the samples numbered $b_r, \dots, b_r + t_r - 1$ of arm $i$), ties
broken toward the smaller index.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, lines 1, 3 and 4 (p. 1243); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks or a
tie-breaking rule. -/
noncomputable def survivorSet (k T : ℕ) (x : ℕ → Fin k → ℝ) : ℕ → Finset (Fin k) :=
  survivorsOf (phaseScore k T x)

/-- **Recommendation of sequential halving on reward stacks.** For $k \ge 1$ arms, a budget of
$T$ pulls and reward stacks $x$, the smallest arm of the survivor set $S_R$ after the
$R = \lceil \log_2 k \rceil$ phases, which is its only arm.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2 (p. 1243) (outputs the arm in $S_{\lceil \log_2 n \rceil}$);
copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks. -/
noncomputable def stackRecommendation [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) : Fin k :=
  nthSmallest (survivorSet k T x (numPhases k)) 0

/-- **Survivor counts of sequential halving.** For $k$ arms, a budget of $T$ pulls and reward
stacks $x$, the survivor set $S_r$ of phase $r$ has exactly $m_r$ arms, where $m_0 = k$ and
$m_{r+1} = \lceil m_r / 2 \rceil$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, lines 1 and 4 (p. 1243); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem card_survivorSet (k T : ℕ) (x : ℕ → Fin k → ℝ) (r : ℕ) :
    (survivorSet k T x r).card = survivorCount k r :=
  card_survivorsOf _ r

/-- **The last survivor set is the recommendation.** For $k \ge 1$ arms, a budget of $T$ pulls
and reward stacks $x$, the survivor set after the $R = \lceil \log_2 k \rceil$ phases is the
singleton of the recommended arm.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2 (p. 1243) (outputs the arm in $S_{\lceil \log_2 n \rceil}$);
copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem survivorSet_numPhases [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) :
    survivorSet k T x (numPhases k) = {stackRecommendation T x} :=
  eq_singleton_nthSmallest ((card_survivorSet k T x _).trans
    (survivorCount_numPhases NeZero.one_le))

/-- **A missed arm is eliminated in some phase.** For $k \ge 1$ arms, a budget of $T$ pulls,
reward stacks $x$ and an arm $i$: if the recommendation of sequential halving is not $i$, then
there is a phase $r < R = \lceil \log_2 k \rceil$ with $i \in S_r$ and $i \notin S_{r+1}$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), proof of Theorem 4.1 (statement on p. 1242) (states that if the best arm
survives the execution then the
algorithm succeeds); copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem exists_phase_of_stackRecommendation_ne [NeZero k] {T : ℕ} {x : ℕ → Fin k → ℝ}
    {i : Fin k} (h : stackRecommendation T x ≠ i) :
    ∃ r < numPhases k, i ∈ survivorSet k T x r ∧ i ∉ survivorSet k T x (r + 1) := by
  refine exists_phase_of_not_mem (score := phaseScore k T x) fun hi ↦ h ?_
  have := survivorSet_numPhases T x
  rw [survivorSet] at this
  rw [this, Finset.mem_singleton] at hi
  exact hi.symm

/-- **Elimination witness of sequential halving.** For $k$ arms, a budget of $T$ pulls, reward
stacks $X$, a phase $r$ and an arm $i \in S_r$ that is not kept in phase $r$
($i \notin S_{r+1}$), there is a set $W$ of at least $\lceil m_r / 2 \rceil$ arms, all different
from $i$, each with phase score at least that of $i$: $\hat p^r_i \le \hat p^r_j$ for
$j \in W$. Here $m_r$ is the survivor count, $\lceil m_r / 2 \rceil$ the natural-number quotient
$\lfloor (m_r + 1) / 2 \rfloor$, and $\hat p^r_j$ the average of the samples numbered
$b_r, \dots, b_r + t_r - 1$ of arm $j$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 4 (p. 1243) and Lemma 4.3 (p. 1243) (bounds the
probability that the best arm is
eliminated in round $r$); copy read at http://proceedings.mlr.press/v28/karnin13.pdf; the source
does not state this witness. -/
theorem exclusion_witness (T r : ℕ) (X : ℕ → Fin k → ℝ) (i : Fin k)
    (hi : i ∈ survivorSet k T X r) (hout : i ∉ survivorSet k T X (r + 1)) :
    ∃ W : Finset (Fin k), (survivorCount k r + 1) / 2 ≤ W.card ∧
      ∀ j ∈ W, j ≠ i ∧ phaseScore k T X r i ≤ phaseScore k T X r j := by
  obtain ⟨W, hW, hj⟩ := exists_witness_keep (s := phaseScore k T X r) hi hout
  rw [card_survivorSet] at hW
  exact ⟨W, hW, fun j hjW ↦ ⟨(hj j hjW).2.1, (hj j hjW).2.2⟩⟩

private theorem stackOffset_succ (k T r : ℕ) :
    stackOffset k T (r + 1) = stackOffset k T r + phaseLength k T r := sum_range_succ _ _

private theorem stackOffset_mono (k T : ℕ) : Monotone (stackOffset k T) :=
  monotone_nat_of_le_succ fun r ↦ by rw [stackOffset_succ]; exact Nat.le_add_right _ _

/-- **Survivor sets read only earlier samples.** For $k$ arms, a budget of $T$ pulls, a phase
$r$ and reward stacks $x, y$ with $x_{s,i} = y_{s,i}$ for every arm $i$ and every $s < b_r$,
where $b_r = \sum_{s < r} t_s$ is the stack offset, the survivor sets of $x$ and $y$ at phase
$r$ are equal: the survivor set of phase $r$ depends only on the samples used before phase $r$.

Source: introduced here, for the survivor sets of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and
O. Somekh,
*Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International
Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks. -/
theorem survivorSet_congr {T r : ℕ} {x y : ℕ → Fin k → ℝ}
    (h : ∀ s < stackOffset k T r, x s = y s) : survivorSet k T x r = survivorSet k T y r := by
  refine survivorsOf_congr fun r' hr' i _ ↦ ?_
  unfold phaseScore
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h1 : stackOffset k T r' + j < stackOffset k T (r' + 1) := by
    rw [stackOffset_succ]
    exact Nat.add_lt_add_left (Finset.mem_range.1 hj) _
  exact congrFun (h _ (lt_of_lt_of_le h1 (stackOffset_mono k T hr'))) i

private theorem measurable_phaseScore (k T r : ℕ) :
    Measurable fun x : ℕ → Fin k → ℝ ↦ phaseScore k T x r := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold phaseScore
  refine Measurable.div_const (Finset.measurable_sum _ fun j _ ↦ ?_) _
  exact (measurable_pi_apply i).comp (measurable_pi_apply _)

/-- **Survival events are measurable.** For $k$ arms, a budget of $T$ pulls, a phase $r$ and an
arm $i$, the set of reward stacks $x$ for which $i$ belongs to the survivor set $S_r$ of $x$ is
measurable for the product σ-algebra on the stacks.

Source: introduced here, for the survivor sets of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and
O. Somekh,
*Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International
Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem measurableSet_mem_survivorSet (T r : ℕ) (i : Fin k) :
    MeasurableSet {x : ℕ → Fin k → ℝ | i ∈ survivorSet k T x r} := by
  have : {x : ℕ → Fin k → ℝ | i ∈ survivorSet k T x r} =
      ⋃ U : Finset (Fin k), {x | survivorSet k T x r = U} ∩ {_x | i ∈ U} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨U, hU, h⟩ ↦ by rw [hU]; exact h⟩
  rw [this]
  exact MeasurableSet.iUnion fun U ↦
    (measurableSet_survivorsOf_eq (fun x ↦ phaseScore k T x) (measurable_phaseScore k T) r
      U).inter (MeasurableSet.const _)

/-- **The recommendation is measurable.** For $k \ge 1$ arms and a budget of $T$ pulls, the
recommendation of sequential halving is a measurable function of the reward stacks, for the
product σ-algebra on the stacks and the discrete σ-algebra on the arms.

Source: introduced here, for the output of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem measurable_stackRecommendation [NeZero k] (T : ℕ) :
    Measurable (stackRecommendation (k := k) T) := by
  refine measurable_to_countable' fun a ↦ ?_
  have : stackRecommendation (k := k) T ⁻¹' {a} = ⋃ U : Finset (Fin k),
      {x | survivorSet k T x (numPhases k) = U} ∩ {_x | nthSmallest U 0 = a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨U, hU, h⟩ ↦ by rw [stackRecommendation, hU]; exact h⟩
  rw [this]
  exact MeasurableSet.iUnion fun U ↦
    (measurableSet_survivorsOf_eq (fun x ↦ phaseScore k T x) (measurable_phaseScore k T) _
      U).inter (MeasurableSet.const _)

/-! ### Phases of the rounds -/

private theorem phaseStart_zero (k T : ℕ) : phaseStart k T 0 = 0 := sum_range_zero _

private theorem phaseStart_succ (k T r : ℕ) :
    phaseStart k T (r + 1) = phaseStart k T r + survivorCount k r * phaseLength k T r :=
  sum_range_succ _ _

private theorem phaseStart_mono (k T : ℕ) : Monotone (phaseStart k T) :=
  monotone_nat_of_le_succ fun r ↦ by rw [phaseStart_succ]; exact Nat.le_add_right _ _

/-- **Phase of a round of sequential halving.** For $k$ arms, a budget of $T$ pulls and a round
$t$ (counted from $0$), the largest $r \le R$ with $P_r \le t$, where $P_r = \sum_{s < r} m_s t_s$
is the number of pulls before phase $r$ and $R = \lceil \log_2 k \rceil$. For $t < P_R$ it is the
phase $r < R$ with $P_r \le t < P_{r+1}$.

Source: introduced here, for the phases of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not order the pulls in time. -/
def phaseOf (k T t : ℕ) : ℕ := Nat.findGreatest (fun r ↦ phaseStart k T r ≤ t) (numPhases k)

private theorem phaseOf_spec {T t : ℕ} (ht : t < budgetUsed k T) :
    phaseOf k T t < numPhases k ∧ phaseStart k T (phaseOf k T t) ≤ t ∧
      t < phaseStart k T (phaseOf k T t + 1) := by
  have hle : phaseOf k T t ≤ numPhases k := Nat.findGreatest_le _
  have hspec : phaseStart k T (phaseOf k T t) ≤ t :=
    Nat.findGreatest_spec (P := fun r ↦ phaseStart k T r ≤ t) (Nat.zero_le _)
      (by rw [phaseStart_zero]; exact Nat.zero_le _)
  have hlt : phaseOf k T t < numPhases k := by
    refine lt_of_le_of_ne hle fun h ↦ ?_
    rw [h] at hspec
    exact absurd ht (not_lt.2 hspec)
  refine ⟨hlt, hspec, lt_of_not_ge fun h ↦ ?_⟩
  have h' : phaseOf k T t + 1 ≤ phaseOf k T t :=
    Nat.le_findGreatest (P := fun r ↦ phaseStart k T r ≤ t) hlt h
  omega

private theorem phaseOf_eq {T t r : ℕ} (hr : r < numPhases k) (h1 : phaseStart k T r ≤ t)
    (h2 : t < phaseStart k T (r + 1)) : phaseOf k T t = r := by
  have hge : r ≤ phaseOf k T t :=
    Nat.le_findGreatest (P := fun r ↦ phaseStart k T r ≤ t) hr.le h1
  have hspec : phaseStart k T (phaseOf k T t) ≤ t :=
    Nat.findGreatest_spec (P := fun r ↦ phaseStart k T r ≤ t) (Nat.zero_le _)
      (by rw [phaseStart_zero]; exact Nat.zero_le _)
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) hge
  have := phaseStart_mono k T (show r + 1 ≤ phaseOf k T t from h)
  omega

/- The round numbered `q t_r + j` of phase `r` (from `P_r`) lies in phase `r`, before the end of
the schedule, at block `q` and offset `j`. -/
private theorem block_spec {T r q j : ℕ} (hr : r < numPhases k) (hq : q < survivorCount k r)
    (hj : j < phaseLength k T r) :
    phaseStart k T r + q * phaseLength k T r + j < budgetUsed k T ∧
      phaseOf k T (phaseStart k T r + q * phaseLength k T r + j) = r ∧
      (phaseStart k T r + q * phaseLength k T r + j - phaseStart k T r) / phaseLength k T r = q ∧
      (phaseStart k T r + q * phaseLength k T r + j - phaseStart k T r) % phaseLength k T r =
        j := by
  have ht : 0 < phaseLength k T r := lt_of_le_of_lt (Nat.zero_le j) hj
  have hm : q * phaseLength k T r + phaseLength k T r ≤
      survivorCount k r * phaseLength k T r := by
    have := Nat.mul_le_mul_right (phaseLength k T r) hq
    rwa [Nat.succ_mul] at this
  have hnext : phaseStart k T r + q * phaseLength k T r + j < phaseStart k T (r + 1) := by
    rw [phaseStart_succ]
    omega
  have hR : phaseStart k T (r + 1) ≤ budgetUsed k T := phaseStart_mono k T hr
  have hsub : phaseStart k T r + q * phaseLength k T r + j - phaseStart k T r =
      j + q * phaseLength k T r := by omega
  refine ⟨lt_of_lt_of_le hnext hR, phaseOf_eq hr (by omega) hnext, ?_, ?_⟩
  · rw [hsub, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hj, zero_add]
  · rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ### Runs of sequential halving on reward stacks -/

/-- **Arm pulled by sequential halving on reward stacks.** For $k \ge 1$ arms, a budget of $T$
pulls, reward stacks $x$ and a round $t$ (counted from $0$): if $t < P_R$, where
$P_r = \sum_{s < r} m_s t_s$ and $R = \lceil \log_2 k \rceil$, let $r$ be the phase of $t$; the
arm pulled is the arm numbered $\lfloor (t - P_r) / t_r \rfloor$ (from $0$) of the survivor set
$S_r$ of $x$ in increasing order, so that each arm of $S_r$ is pulled $t_r$ times in a row, in
increasing order of the arms. If $t \ge P_R$, the arm pulled is the recommendation of $x$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 3 (p. 1243) (states that each arm of $S_r$ is sampled
$t_r$ times); copy read
at http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state an order of the pulls or
pulls after the budget. -/
noncomputable def stackArm [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) (t : ℕ) : Fin k :=
  if t < budgetUsed k T then
    nthSmallest (survivorSet k T x (phaseOf k T t))
      ((t - phaseStart k T (phaseOf k T t)) / phaseLength k T (phaseOf k T t))
  else stackRecommendation T x

/-- **Sample read by sequential halving on reward stacks.** For $k$ arms, a budget of $T$ pulls
and a round $t$ (counted from $0$): if $t < P_R$, where $P_r = \sum_{s < r} m_s t_s$ and
$R = \lceil \log_2 k \rceil$, and $r$ is the phase of $t$, the round reads the sample numbered
$b_r + ((t - P_r) \bmod t_r)$ of its arm, where $b_r = \sum_{s < r} t_s$; if $t \ge P_R$ it reads
the sample numbered $b_R + (t - P_R)$. The number does not depend on the stacks.

Source: introduced here, for the sampling of Algorithm 2, line 3 (p. 1243) of Z. Karnin, T. Koren
and O.
Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International
Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks. -/
def stackPos (k T t : ℕ) : ℕ :=
  if t < budgetUsed k T then
    stackOffset k T (phaseOf k T t) +
      (t - phaseStart k T (phaseOf k T t)) % phaseLength k T (phaseOf k T t)
  else stackOffset k T (numPhases k) + (t - budgetUsed k T)

/-- **Fresh samples of a phase.** Consider the run of sequential halving on reward stacks $x$,
with $k \ge 1$ arms and a budget of $T$ pulls. For a phase $r < R = \lceil \log_2 k \rceil$, a
block $q < m_r$ and an offset $j < t_r$, round $t = P_r + q t_r + j$ (counted from $0$) of this
run pulls the arm numbered $q$ (from $0$) of the survivor set $S_r$ of $x$ in increasing order
and reads its sample numbered $b_r + j$, where $P_r = \sum_{s < r} m_s t_s$ and
$b_r = \sum_{s < r} t_s$. So phase $r$ of the run reads exactly the samples numbered
$b_r, \dots, b_r + t_r - 1$ of each arm of $S_r$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 3 (p. 1243) (states that each arm of $S_r$ is sampled
$t_r$ times); copy read
at http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks or an
order of the pulls. -/
theorem stackArm_block [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) {r q j : ℕ}
    (hr : r < numPhases k) (hq : q < survivorCount k r) (hj : j < phaseLength k T r) :
    stackArm T x (phaseStart k T r + q * phaseLength k T r + j) =
        nthSmallest (survivorSet k T x r) q ∧
      stackPos k T (phaseStart k T r + q * phaseLength k T r + j) = stackOffset k T r + j := by
  obtain ⟨hb, hph, hdiv, hmod⟩ := block_spec (T := T) hr hq hj
  constructor
  · simp only [stackArm, hb, ↓reduceIte, hph, hdiv]
  · simp only [stackPos, hb, ↓reduceIte, hph, hmod]

/-- **Pulls after the budget.** Consider the run of sequential halving on reward stacks $x$, with
$k \ge 1$ arms and a budget of $T$ pulls. Every round $t \ge P_R$ (counted from $0$) of this run,
where $P_R = \sum_{r < R} m_r t_r$ is the number of pulls of the $R = \lceil \log_2 k \rceil$
phases, pulls the recommendation of $x$ and reads its sample numbered $b_R + (t - P_R)$, where
$b_R = \sum_{r < R} t_r$.

Source: introduced here, for the rounds after the budget of Algorithm 2 (p. 1243) of Z. Karnin, T.
Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th
International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article);
copy read at http://proceedings.mlr.press/v28/karnin13.pdf; the source stops after its budget. -/
theorem stackArm_of_budgetUsed_le [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) {t : ℕ}
    (ht : budgetUsed k T ≤ t) :
    stackArm T x t = stackRecommendation T x ∧
      stackPos k T t = stackOffset k T (numPhases k) + (t - budgetUsed k T) := by
  have hb : ¬ t < budgetUsed k T := not_lt.2 ht
  constructor
  · simp only [stackArm, hb, ↓reduceIte]
  · simp only [stackPos, hb, ↓reduceIte]

/- A round of phase `r`, written as a block and an offset. -/
private theorem exists_block {T t : ℕ} (ht : t < budgetUsed k T) :
    ∃ q j, q < survivorCount k (phaseOf k T t) ∧ j < phaseLength k T (phaseOf k T t) ∧
      t = phaseStart k T (phaseOf k T t) + q * phaseLength k T (phaseOf k T t) + j := by
  obtain ⟨_, h1, h2⟩ := phaseOf_spec ht
  set r := phaseOf k T t
  rw [phaseStart_succ] at h2
  have hu : t - phaseStart k T r < survivorCount k r * phaseLength k T r := by omega
  have ht0 : 0 < phaseLength k T r := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hu
    exact Nat.not_lt_zero _ hu
  refine ⟨(t - phaseStart k T r) / phaseLength k T r, (t - phaseStart k T r) % phaseLength k T r,
    (Nat.div_lt_iff_lt_mul ht0).2 hu, Nat.mod_lt _ ht0, ?_⟩
  have := Nat.div_add_mod (t - phaseStart k T r) (phaseLength k T r)
  rw [mul_comm] at this
  omega

private theorem sum_Ico_blocks {M : Type*} [AddCommMonoid M] (F : ℕ → M) (a t : ℕ) :
    ∀ q, ∑ s ∈ Ico a (a + q * t), F s = ∑ q' ∈ range q, ∑ j ∈ range t, F (a + q' * t + j)
  | 0 => by simp
  | q + 1 => by
    have e : a + (q + 1) * t = a + q * t + t := by rw [add_mul, one_mul, add_assoc]
    rw [sum_range_succ, ← sum_Ico_blocks F a t q, e,
      ← Finset.sum_Ico_consecutive F (Nat.le_add_right a (q * t)) (Nat.le_add_right _ t),
      Finset.sum_Ico_eq_sum_range F (a + q * t) (a + q * t + t), Nat.add_sub_cancel_left]

private theorem sum_range_phaseStart {M : Type*} [AddCommMonoid M] (F : ℕ → M) (k T : ℕ) :
    ∀ r, ∑ s ∈ range (phaseStart k T r), F s =
      ∑ r' ∈ range r, ∑ s ∈ Ico (phaseStart k T r') (phaseStart k T (r' + 1)), F s
  | 0 => by simp [phaseStart_zero]
  | r + 1 => by
    rw [sum_range_succ, ← sum_range_phaseStart F k T r, Finset.range_eq_Ico,
      Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive F (Nat.zero_le _) (phaseStart_mono k T (Nat.le_succ r))]

private theorem sum_phase_stackArm [NeZero k] {M : Type*} [AddCommMonoid M] (T : ℕ)
    (x : ℕ → Fin k → ℝ) {r : ℕ} (hr : r < numPhases k) {q : ℕ} (hq : q < survivorCount k r)
    (F : ℕ → M) :
    ∑ s ∈ Ico (phaseStart k T r) (phaseStart k T (r + 1)),
        (if stackArm T x s = nthSmallest (survivorSet k T x r) q then F s else 0) =
      ∑ j ∈ range (phaseLength k T r), F (phaseStart k T r + q * phaseLength k T r + j) := by
  have hS : (survivorSet k T x r).card = survivorCount k r := card_survivorSet k T x r
  rw [phaseStart_succ, sum_Ico_blocks, Finset.sum_eq_single_of_mem q (Finset.mem_range.2 hq)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(stackArm_block T x hr hq (Finset.mem_range.1 hj)).1]
    simp
  · intro q' hq' hne
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [(stackArm_block T x hr (Finset.mem_range.1 hq') (Finset.mem_range.1 hj)).1]
    have : nthSmallest (survivorSet k T x r) q' ≠ nthSmallest (survivorSet k T x r) q :=
      fun h ↦ hne (nthSmallest_inj (hS ▸ Finset.mem_range.1 hq') (hS ▸ hq) h)
    simp [this]

private theorem sum_range_ite_Ico {M : Type*} [AddCommMonoid M] {n P P' : ℕ} (hP : P' ≤ n)
    (A : ℕ → Prop) [DecidablePred A] (g : ℕ → M) :
    ∑ s ∈ range n, (if P ≤ s ∧ s < P' ∧ A s then g s else 0) =
      ∑ s ∈ Ico P P', (if A s then g s else 0) := by
  symm
  calc ∑ s ∈ Ico P P', (if A s then g s else 0)
      = ∑ s ∈ Ico P P', (if P ≤ s ∧ s < P' ∧ A s then g s else 0) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hs
        simp [h1, h2]
    _ = ∑ s ∈ range n, (if P ≤ s ∧ s < P' ∧ A s then g s else 0) := by
        refine Finset.sum_subset (fun s hs ↦ ?_) fun s _ hs ↦ ?_
        · exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 hP)
        · rw [ite_eq_right_iff]
          intro h
          exact absurd (Finset.mem_Ico.2 ⟨h.1, h.2.1⟩) hs

/- Before phase `r ≤ R`, an arm of `S_r` has been pulled `b_r` times. -/
private theorem count_before_phase [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) {r : ℕ}
    (hr : r ≤ numPhases k) {i : Fin k} (hi : i ∈ survivorSet k T x r) :
    ∑ s ∈ range (phaseStart k T r), (if stackArm T x s = i then 1 else 0) =
      stackOffset k T r := by
  rw [sum_range_phaseStart]
  unfold stackOffset
  refine Finset.sum_congr rfl fun r' hr' ↦ ?_
  have hr'R : r' < numPhases k := lt_of_lt_of_le (Finset.mem_range.1 hr') hr
  have hi' : i ∈ survivorSet k T x r' :=
    survivorsOf_anti (phaseScore k T x) (Finset.mem_range.1 hr').le hi
  obtain ⟨q, hq, rfl⟩ := exists_nthSmallest_eq hi'
  rw [card_survivorSet] at hq
  rw [sum_phase_stackArm T x hr'R hq]
  simp

/-! ### The history side: scores, survivor sets, recommendation and policy -/

/-- **Phase scores of sequential halving on a history.** For $k$ arms, a budget of $T$ pulls, a
history $h = (a_0, y_0, \dots, a_{n-1}, y_{n-1})$ of $n$ rounds (arms and rewards, counted from
$0$), a phase $r$ and an arm $i$, the sum of the rewards $y_s$ of the rounds $s$ of phase $r$,
$P_r \le s < P_{r+1}$, in which arm $i$ is pulled, divided by the phase length $t_r$; it is $0$
when $t_r = 0$. Here $P_r = \sum_{s < r} m_s t_s$ is the number of pulls before phase $r$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, line 3 (p. 1243) (states that $\hat p^r_i$ is the average
reward of the $t_r$
samples of arm $i$ in round $r$); copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
noncomputable def histPhaseScore (k T : ℕ) {n : ℕ} (h : History k n) (r : ℕ) (i : Fin k) : ℝ :=
  (∑ s : Fin n, if phaseStart k T r ≤ (s : ℕ) ∧ (s : ℕ) < phaseStart k T (r + 1) ∧ (h s).1 = i
    then (h s).2 else 0) / phaseLength k T r

/-- **Survivor sets of sequential halving on a history.** For $k$ arms, a budget of $T$ pulls
and a history $h$, the survivor sets $S_0, S_1, \dots$: $S_0$ is the set of all arms, and
$S_{r+1}$ is the set of the $\lceil |S_r| / 2 \rceil$ arms of $S_r$ of largest phase score of
$h$ in phase $r$, ties broken toward the smaller index.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, lines 1, 3 and 4 (p. 1243); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state a tie-breaking rule. -/
noncomputable def histSurvivorSet (k T : ℕ) {n : ℕ} (h : History k n) : ℕ → Finset (Fin k) :=
  survivorsOf (histPhaseScore k T h)

/-- **Recommendation of sequential halving on a history.** For $k \ge 1$ arms, a budget of $T$
pulls and a history $h$, the smallest arm of the survivor set of $h$ after the
$R = \lceil \log_2 k \rceil$ phases.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2 (p. 1243) (outputs the arm in $S_{\lceil \log_2 n \rceil}$);
copy read at http://proceedings.mlr.press/v28/karnin13.pdf. -/
noncomputable def histRecommendation [NeZero k] (T : ℕ) {n : ℕ} (h : History k n) : Fin k :=
  nthSmallest (histSurvivorSet k T h (numPhases k)) 0

/-- **The sequential halving policy, arm by arm.** For $k \ge 1$ arms, a budget of $T$ pulls, a
round $t$ (counted from $0$) and the history $h$ of the $t$ earlier rounds: if $t < P_R$, where
$P_r = \sum_{s < r} m_s t_s$ and $R = \lceil \log_2 k \rceil$, and $r$ is the phase of $t$, the
arm numbered $\lfloor (t - P_r) / t_r \rfloor$ (from $0$) of the survivor set $S_r$ of $h$ in
increasing order; if $t \ge P_R$, the recommendation of $h$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2, lines 1–4 (p. 1243); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf;
the source does not state an order of the pulls or pulls after the budget. -/
noncomputable def policyArm [NeZero k] (T t : ℕ) (h : History k t) : Fin k :=
  if t < budgetUsed k T then
    nthSmallest (histSurvivorSet k T h (phaseOf k T t))
      ((t - phaseStart k T (phaseOf k T t)) / phaseLength k T (phaseOf k T t))
  else histRecommendation T h

private theorem measurable_histPhaseScore (k T n r : ℕ) :
    Measurable fun h : History k n ↦ histPhaseScore k T h r := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold histPhaseScore
  refine Measurable.div_const (Finset.measurable_sum _ fun s _ ↦ ?_) _
  refine Measurable.ite ?_ (measurable_pi_apply s).snd measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurable_pi_apply s).fst (measurableSet_singleton i)))

/-- **The policy is measurable.** For $k \ge 1$ arms, a budget of $T$ pulls and a round $t$, the
arm chosen by the sequential halving policy is a measurable function of the history of the $t$
earlier rounds, for the product σ-algebra on histories and the discrete σ-algebra on the arms.

Source: introduced here, for the policy of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem measurable_policyArm [NeZero k] (T t : ℕ) : Measurable (policyArm (k := k) T t) := by
  have hS : ∀ r U, MeasurableSet {h : History k t | histSurvivorSet k T h r = U} := fun r U ↦
    measurableSet_survivorsOf_eq (fun h : History k t ↦ histPhaseScore k T h)
      (measurable_histPhaseScore k T t) r U
  refine measurable_to_countable' fun a ↦ ?_
  have : policyArm (k := k) T t ⁻¹' {a} = ⋃ (A : Finset (Fin k)) (B : Finset (Fin k)),
      ({h | histSurvivorSet k T h (phaseOf k T t) = A} ∩
        {h | histSurvivorSet k T h (numPhases k) = B}) ∩
      {_h | (if t < budgetUsed k T then nthSmallest A
        ((t - phaseStart k T (phaseOf k T t)) / phaseLength k T (phaseOf k T t))
        else nthSmallest B 0) = a} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hh
      exact ⟨_, _, ⟨rfl, rfl⟩, hh⟩
    · rintro ⟨A, B, ⟨hA, hB⟩, hh⟩
      rw [← hA, ← hB] at hh
      exact hh
  rw [this]
  exact MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun B ↦
    ((hS _ A).inter (hS _ B)).inter (MeasurableSet.const _)

/-- **The recommendation of a history is measurable.** For $k \ge 1$ arms, a budget of $T$ pulls
and a horizon $n$, the recommendation of sequential halving is a measurable function of the
history of $n$ rounds, for the product σ-algebra on histories and the discrete σ-algebra on the
arms.

Source: introduced here, for the output of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf. -/
theorem measurable_histRecommendation [NeZero k] (T n : ℕ) :
    Measurable (histRecommendation (k := k) T : History k n → Fin k) := by
  refine measurable_to_countable' fun a ↦ ?_
  have : (histRecommendation (k := k) T : History k n → Fin k) ⁻¹' {a} =
      ⋃ B : Finset (Fin k), {h | histSurvivorSet k T h (numPhases k) = B} ∩
        {_h | nthSmallest B 0 = a} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hh ↦ ⟨_, rfl, hh⟩, fun ⟨B, hB, hh⟩ ↦ by rw [histRecommendation, hB]; exact hh⟩
  rw [this]
  exact MeasurableSet.iUnion fun B ↦ (measurableSet_survivorsOf_eq
    (fun h : History k n ↦ histPhaseScore k T h) (measurable_histPhaseScore k T n) _ B).inter
      (MeasurableSet.const _)

/-- **The sequential halving policy.** For $k \ge 1$ arms and a budget of $T$ pulls, the
deterministic policy whose kernel at round $t$ is the point mass at the arm chosen by the
sequential halving policy from the history of the $t$ earlier rounds.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 2013,
pp. 1238–1246 (article), Algorithm 2 (p. 1243); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source
does not state an order of the pulls or pulls after the budget. -/
noncomputable def policy [NeZero k] (T : ℕ) : Policy k where
  kernel t := Kernel.deterministic (policyArm T t) (measurable_policyArm T t)
  isMarkovKernel_kernel _ := inferInstance

/-! ### The bridge between the history side and the stacks -/

private theorem histPhaseScore_eq [NeZero k] {T : ℕ} {x : ℕ → Fin k → ℝ} {n : ℕ}
    {h : History k n}
    (hrun : ∀ t : Fin n, h t = (stackArm T x t, x (stackPos k T t) (stackArm T x t)))
    {r : ℕ} (hr : r < numPhases k) (hn : phaseStart k T (r + 1) ≤ n) {i : Fin k}
    (hi : i ∈ survivorSet k T x r) : histPhaseScore k T h r i = phaseScore k T x r i := by
  obtain ⟨q, hq, rfl⟩ := exists_nthSmallest_eq hi
  rw [card_survivorSet] at hq
  unfold histPhaseScore phaseScore
  congr 1
  calc (∑ s : Fin n, if phaseStart k T r ≤ (s : ℕ) ∧ (s : ℕ) < phaseStart k T (r + 1) ∧
          (h s).1 = nthSmallest (survivorSet k T x r) q then (h s).2 else 0)
      = ∑ s ∈ range n, (if phaseStart k T r ≤ s ∧ s < phaseStart k T (r + 1) ∧
          stackArm T x s = nthSmallest (survivorSet k T x r) q
          then x (stackPos k T s) (stackArm T x s) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hrun s]
    _ = ∑ s ∈ Ico (phaseStart k T r) (phaseStart k T (r + 1)),
          (if stackArm T x s = nthSmallest (survivorSet k T x r) q
          then x (stackPos k T s) (nthSmallest (survivorSet k T x r) q) else 0) := by
        rw [sum_range_ite_Ico hn]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with h'
        · rw [h']
        · rfl
    _ = ∑ j ∈ range (phaseLength k T r),
          x (stackOffset k T r + j) (nthSmallest (survivorSet k T x r) q) := by
        rw [sum_phase_stackArm T x hr hq]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(stackArm_block T x hr hq (Finset.mem_range.1 hj)).2]

private theorem histSurvivorSet_eq [NeZero k] {T : ℕ} {x : ℕ → Fin k → ℝ} {n : ℕ}
    {h : History k n}
    (hrun : ∀ t : Fin n, h t = (stackArm T x t, x (stackPos k T t) (stackArm T x t)))
    {r : ℕ} (hr : r ≤ numPhases k) (hn : phaseStart k T r ≤ n) :
    histSurvivorSet k T h r = survivorSet k T x r := by
  refine (survivorsOf_congr fun r' hr' i hi ↦ ?_).symm
  exact (histPhaseScore_eq hrun (lt_of_lt_of_le hr' hr)
    (le_trans (phaseStart_mono k T hr') hn) hi).symm

private theorem policyArm_eq [NeZero k] {T : ℕ} {x : ℕ → Fin k → ℝ} {n : ℕ} {h : History k n}
    (hrun : ∀ t : Fin n, h t = (stackArm T x t, x (stackPos k T t) (stackArm T x t))) :
    policyArm T n h = stackArm T x n := by
  by_cases hb : n < budgetUsed k T
  · obtain ⟨hlt, hle, _⟩ := phaseOf_spec hb
    simp only [policyArm, stackArm, hb, ↓reduceIte]
    rw [histSurvivorSet_eq hrun hlt.le hle]
  · simp only [policyArm, stackArm, hb, ↓reduceIte]
    unfold histRecommendation stackRecommendation
    rw [histSurvivorSet_eq hrun (r := numPhases k) le_rfl (not_lt.1 hb)]

private theorem pullCount_eq [NeZero k] {T : ℕ} {x : ℕ → Fin k → ℝ} {n : ℕ} {h : History k n}
    (hrun : ∀ t : Fin n, h t = (stackArm T x t, x (stackPos k T t) (stackArm T x t))) :
    pullCount (stackArm T x n) h = stackPos k T n := by
  rw [pullCount_eq_sum]
  have e1 : (∑ s : Fin n, if (h s).1 = stackArm T x n then 1 else 0) =
      ∑ s ∈ range n, if stackArm T x s = stackArm T x n then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hrun s]
  rw [e1]
  by_cases hb : n < budgetUsed k T
  · obtain ⟨hlt, hle, _⟩ := phaseOf_spec hb
    obtain ⟨q, j, hq, hj, hn⟩ := exists_block hb
    set r := phaseOf k T n with hr
    have harm : stackArm T x n = nthSmallest (survivorSet k T x r) q := by
      have := (stackArm_block T x hlt hq hj).1
      rwa [← hn] at this
    have hpos : stackPos k T n = stackOffset k T r + j := by
      have := (stackArm_block T x hlt hq hj).2
      rwa [← hn] at this
    have hS : (survivorSet k T x r).card = survivorCount k r := card_survivorSet k T x r
    have hmem : nthSmallest (survivorSet k T x r) q ∈ survivorSet k T x r :=
      nthSmallest_mem (hS ▸ hq)
    rw [harm, hpos, ← Finset.sum_range_add_sum_Ico _ hle, count_before_phase T x hlt.le hmem]
    congr 1
    have hle2 : phaseStart k T r ≤ phaseStart k T r + q * phaseLength k T r :=
      Nat.le_add_right _ _
    have hle3 : phaseStart k T r + q * phaseLength k T r ≤
        phaseStart k T r + q * phaseLength k T r + j := Nat.le_add_right _ _
    rw [hn, ← Finset.sum_Ico_consecutive _ hle2 hle3, sum_Ico_blocks,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h0 : ∑ q' ∈ range q, ∑ j' ∈ range (phaseLength k T r),
        (if stackArm T x (phaseStart k T r + q' * phaseLength k T r + j') =
          nthSmallest (survivorSet k T x r) q then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun q' hq' ↦ Finset.sum_eq_zero fun j' hj' ↦ ?_
      have hq'm : q' < survivorCount k r := lt_trans (Finset.mem_range.1 hq') hq
      rw [(stackArm_block T x hlt hq'm (Finset.mem_range.1 hj')).1]
      have : nthSmallest (survivorSet k T x r) q' ≠ nthSmallest (survivorSet k T x r) q :=
        fun he ↦ (Finset.mem_range.1 hq').ne (nthSmallest_inj (hS ▸ hq'm) (hS ▸ hq) he)
      simp [this]
    have h1 : ∑ j' ∈ range j,
        (if stackArm T x (phaseStart k T r + q * phaseLength k T r + j') =
          nthSmallest (survivorSet k T x r) q then 1 else 0) = j := by
      rw [Finset.sum_congr rfl fun j' hj' ↦ by
        rw [(stackArm_block T x hlt hq (lt_trans (Finset.mem_range.1 hj') hj)).1]]
      simp
    rw [h0, h1, zero_add]
  · have hb' : budgetUsed k T ≤ n := not_lt.1 hb
    obtain ⟨harm, hpos⟩ := stackArm_of_budgetUsed_le T x hb'
    have hmem : stackRecommendation T x ∈ survivorSet k T x (numPhases k) := by
      rw [survivorSet_numPhases]
      exact Finset.mem_singleton_self _
    have hc : ∑ s ∈ range (budgetUsed k T),
        (if stackArm T x s = stackRecommendation T x then 1 else 0) =
          stackOffset k T (numPhases k) := count_before_phase T x le_rfl hmem
    rw [harm, hpos, ← Finset.sum_range_add_sum_Ico _ hb', hc]
    congr 1
    rw [Finset.sum_congr rfl fun s hs ↦ by
      rw [(stackArm_of_budgetUsed_le T x (Finset.mem_Ico.1 hs).1).1]]
    simp

/-- **Runs of the sequential halving policy on reward stacks.** For $k \ge 1$ arms, a budget of
$T$ pulls, reward stacks $x$ and a horizon $n$, the history of the $n$ rounds of the sequential
halving policy on $x$ (the deterministic run, which reads the reward of each round from the next
unused sample of the chosen arm) has, at each round $t < n$, the arm pulled by sequential halving
on $x$ at round $t$ and the sample of that arm numbered as sequential halving reads it at round
$t$: in phase $r$, block $q$ and offset $j$, the arm numbered $q$ of $S_r$ and its sample
numbered $b_r + j$.

Source: introduced here, for the policy of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks. -/
theorem detRun_policyArm_apply [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ) (t : Fin n),
      detRun (policyArm T) x n t = (stackArm T x t, x (stackPos k T t) (stackArm T x t))
  | 0, t => t.elim0
  | n + 1, t => by
    have ih := detRun_policyArm_apply T x n
    rw [detRun_succ, policyArm_eq ih, pullCount_eq ih]
    induction t using Fin.lastCases with
    | last => simp
    | cast t => simp [ih t]

/-- **The history recommendation is the stack recommendation.** For $k \ge 1$ arms, a budget of
$T$ pulls, reward stacks $x$ and a horizon $n \ge P_R$, where $P_R = \sum_{r < R} m_r t_r$ is
the number of pulls of the $R = \lceil \log_2 k \rceil$ phases (in particular $n = T$), the
recommendation computed from the history of the $n$ rounds of the sequential halving policy on
$x$ is the recommendation of $x$.

Source: introduced here, for the output of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks. -/
theorem histRecommendation_detRun [NeZero k] (T : ℕ) (x : ℕ → Fin k → ℝ) (n : ℕ)
    (hn : budgetUsed k T ≤ n) :
    histRecommendation T (detRun (policyArm T) x n) = stackRecommendation T x := by
  unfold histRecommendation stackRecommendation
  rw [histSurvivorSet_eq (detRun_policyArm_apply T x n) (r := numPhases k) le_rfl hn]

/-- **Law of the recommendation of sequential halving.** For $k \ge 1$ arms, a stochastic bandit
$\nu = (P_0, \dots, P_{k-1})$, a budget of $T$ pulls and a horizon $n \ge P_R$, where
$P_R = \sum_{r < R} m_r t_r$ (in particular $n = T$), the law of the recommendation computed from
the history under the canonical bandit model of the sequential halving policy for $n$ rounds is
the law of the recommendation of reward stacks drawn from the product law
$\bigotimes_{s \ge 0} \bigotimes_{i < k} P_i$, under which all samples are independent and the
samples of arm $i$ have law $P_i$.

Source: introduced here, for the output of Algorithm 2 (p. 1243) of Z. Karnin, T. Koren and O.
Somekh, *Almost
Optimal Exploration in Multi-Armed Bandits*, Proceedings of the 30th International Conference on
Machine Learning (ICML 2013), PMLR 28(3), 2013, pp. 1238–1246 (article); copy read at
http://proceedings.mlr.press/v28/karnin13.pdf; the source does not state reward stacks. -/
theorem map_histRecommendation_canonicalLaw [NeZero k] (ν : StochasticBandit k) (T : ℕ)
    {n : ℕ} (hn : budgetUsed k T ≤ n) :
    (canonicalLaw ν (policy T) n).map (histRecommendation T) =
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map (stackRecommendation T) := by
  have hf : ∀ t, Measurable (policyArm (k := k) T t) := measurable_policyArm T
  have h1 : Measurable fun x : ℕ → Fin k → ℝ ↦ (x, detRun (policyArm T) x n) :=
    measurable_id.prodMk (measurable_detRun hf n)
  rw [← map_snd_rewardStackLaw, rewardStackLaw_eq_map_detRun ν (policy T) hf (fun _ ↦ rfl) n,
    Measure.map_map measurable_snd h1,
    Measure.map_map (measurable_histRecommendation T n) (measurable_snd.comp h1)]
  congr 1
  funext x
  exact histRecommendation_detRun T x n hn

end Cslib.MachineLearning.Bandit.SequentialHalving
