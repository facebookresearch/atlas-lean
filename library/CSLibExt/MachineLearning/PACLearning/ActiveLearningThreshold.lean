/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.AdaptiveQueryTree
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Nat.Log
import CSLibExt.Algorithms.Lean.Geometry.PrefixMinimumExpectation

/-!
# How many labels an active learner needs for a threshold

Points on a line arrive one at a time in random order, labelled by an unknown threshold. A learner
asks for the label of a point only when the labels seen so far do not determine it. How many labels
does it need? With a thousand points it asks, on average over the order of arrival, for fewer than
$16$ labels for every threshold $k \le 1000$ (see the tests), instead of a thousand. And for which
class must every adaptive learner ask for as many labels as there are points?

**Setting.** The points $0, \dots, n - 1$ carry the labels $\ell_k(i) = [k \le i]$ of a threshold
$k$. An order of arrival is a permutation $\sigma$ of the points, with $\sigma(t)$ at time $t$. The
learner keeps the interval $[a, b]$ of thresholds consistent with the labels seen so far, starting
from $[0, n]$; it asks for the label of the arriving point $i$ when $a \le i < b$ and infers it
otherwise. It is deterministic given the order; averages are over the $n!$ orders, for a fixed
threshold. An adaptive learner is a decision tree that asks for labels of points and outputs a
labelling.

* `thresholdLabel`, `calStep`, `calState`, `calAsks`, `calAnswer`, `calQueries`: the labels of a
  threshold, and the learner: its step, its interval before each time, whether it asks, its output
  and its number of labels.
* `cal_spec`: for every threshold and every order the learner outputs every label correctly, and it
  asks for a point exactly when the point is closer to the threshold than every earlier point on its
  side.
* `sum_calQueries`: for $k \le n$, summed over the $n!$ orders, the learner asks for $n!(H_k +
  H_{n-k})$ labels, at most $n! \cdot 2(1 + \ln n)$ for $n \ge 1$.
* `LabelTree`, `LabelTree.eval`, `LabelTree.cost`: adaptive learners, their output on a target and
  their number of labels on it.
* `exists_cost_ge_clog`: an adaptive learner that outputs the labels of every threshold $k \le n$
  asks for at least $\lceil \log_2(n + 1) \rceil$ labels for some threshold.
* `le_cost_of_singletons`: for the class with at most one positive point, every adaptive learner
  that outputs each target asks for at least $n$ labels when no point is positive.

**Reading.** For a threshold $k \le n$ with $n \ge 1$, the learner that asks only for labels it
cannot infer needs on average $H_k + H_{n-k} \le 2(1 + \ln n)$ labels over a random order of
arrival, while every adaptive learner that outputs the labels of every threshold needs at least
$\lceil \log_2(n + 1) \rceil$ labels for some threshold. For the class with at most one positive
point, every adaptive learner that outputs each target asks for at least $n$ labels on the target
with no
positive point.



## References

* D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active learning*, Machine Learning
  15 (1994).
* S. Dasgupta, *Coarse sample complexity bounds for active learning*, Advances in Neural Information
  Processing Systems 18 (NIPS 2005), 2005.
* D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 7, “Computing the Minimum,”
  pp. 50–51.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.PACLearning.ActiveLearningThreshold

open scoped ENNReal
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)

-- A position holds the least value of the positions up to it in `m! / (i + 1)` permutations.
private theorem card_prefix_first (m : ℕ) (i : Fin m) :
    (#{τ : Equiv.Perm (Fin m) | ∀ j : Fin m, j < i → τ i < τ j} : ℝ) =
      m.factorial / (i + 1) := by
  classical
  have hx : (List.finRange m).Nodup := List.nodup_finRange m
  have hlen : (List.finRange m).length = m := List.length_finRange
  have h := Cslib.Algorithms.Lean.Geometry.prefixMinimum_probability_uniformPermutation
    (List.finRange m) hx (Fin.cast hlen.symm i)
  have hmean := Cslib.Algorithms.Lean.TimeM.expectedTime_uniformPermutation_toReal
    (fun ys ↦ (⟨(), Cslib.Algorithms.Lean.Geometry.prefixMinimumIndicator ys i.val⟩ :
      Cslib.Algorithms.Lean.TimeM ℕ Unit)) (List.finRange m)
  change ((uniformPermutation (List.finRange m)).expectENN fun ys ↦
    (Cslib.Algorithms.Lean.Geometry.prefixMinimumIndicator ys i.val : ℝ≥0∞)).toReal = _ at hmean
  simp only [Fin.val_cast] at h
  rw [hmean] at h
  have hind : ∀ σ : Equiv.Perm (Fin (List.finRange m).length),
      (Cslib.Algorithms.Lean.Geometry.prefixMinimumIndicator
        (List.ofFn fun p ↦ (List.finRange m).get (σ p)) i.val : ℝ) =
      if ∀ j, j < Fin.cast hlen.symm i → σ (Fin.cast hlen.symm i) < σ j then 1 else 0 := by
    intro σ
    unfold Cslib.Algorithms.Lean.Geometry.prefixMinimumIndicator
    simp only [List.length_finRange, List.get_eq_getElem, List.getElem_finRange, Fin.eta,
      List.length_ofFn, Fin.is_lt, ↓reduceDIte, List.getElem_ofFn, Fin.cast_mk, Fin.cast_lt_cast,
      Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero]
    congr 1
    apply propext
    constructor
    · intro h j hj
      have := h ⟨j.val, by have := j.isLt; simp at this ⊢; omega⟩
        (by simpa [Fin.lt_def] using hj)
      simpa using this
    · intro h j hj
      exact h ⟨j.val, by simpa using j.isLt⟩ (by simpa [Fin.lt_def] using hj)
  simp only [hind, Finset.sum_boole] at h
  have key : ∀ (L : ℕ) (hL : L = m), (L.factorial : ℝ)⁻¹ *
      (#{x : Equiv.Perm (Fin L) | ∀ j < Fin.cast hL.symm i, x (Fin.cast hL.symm i) < x j} : ℝ) =
        ((i.val + 1 : ℕ) : ℝ)⁻¹ →
      (#{τ : Equiv.Perm (Fin m) | ∀ j : Fin m, j < i → τ i < τ j} : ℝ) =
        m.factorial / (i + 1) := by
    intro L hL hk
    subst hL
    simp only [Fin.cast_eq_self] at hk
    have hf : (L.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
    rw [eq_div_iff (by positivity)]
    push_cast at hk
    field_simp at hk
    linarith
  exact key _ hlen h

variable {n : ℕ}

/-! ### The learner -/

/-- **Label of a threshold.** For a threshold $k \in \mathbb{N}$ and a point $i \in \{0, \dots, n -
1\}$, the label $[k \le i]$: the points from $k$ on are labelled $1$, the points before $k$ are
labelled $0$.

Source: introduced here as notation. -/
def thresholdLabel (k : ℕ) (i : Fin n) : Bool := decide (k ≤ (i : ℕ))

/-- **One step of the learner.** For a threshold $k$, an interval $[a, b]$ of thresholds and an
arriving point $i$: if $a \le i < b$ the learner asks for the label of $i$ and continues with $[a,
i]$ if the label is $1$ ($k \le i$) and with $[i + 1, b]$ if it is $0$; otherwise it keeps $[a, b]$.

Source: the learner of D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active
learning*, Machine Learning 15 (1994), in substance, for thresholds on a line; written here with the
interval of consistent thresholds. -/
def calStep (k : ℕ) (s : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if s.1 ≤ i ∧ i < s.2 then (if k ≤ i then (s.1, i) else (i + 1, s.2)) else s

/-- **State of the learner before time $t$.** For a threshold $k$ and an order $\sigma$ of the
points $0, \dots, n - 1$, with the point $\sigma(t)$ at time $t$, the interval of thresholds kept by
the learner after the points arrived before time $t$, starting from $[0, n]$. The learner keeps the
interval $[a, b]$ of thresholds consistent with the labels seen so far, starting from $[0, n]$. At
the arriving point $i$ it asks for the label when $a \le i < b$ and then sets $b = i$ if the label
is $1$ and $a = i + 1$ if it is $0$; otherwise it infers the label $[b \le i]$ and keeps the
interval.

Source: the learner of D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active
learning*, Machine Learning 15 (1994), in substance, for thresholds on a line; written here with the
interval of consistent thresholds. -/
def calState (k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ → ℕ × ℕ
  | 0 => (0, n)
  | t + 1 => if h : t < n then calStep k (calState k σ t) (σ ⟨t, h⟩) else calState k σ t

/-- **Whether the learner asks at time $t$.** For a threshold $k$ and an order $\sigma$ of the
points $0, \dots, n - 1$, the learner asks for the label of the point $\sigma(t)$ arriving at time
$t$ when $a \le \sigma(t) < b$, where $[a, b]$ is its interval of thresholds before time $t$. The
learner keeps the interval $[a, b]$ of thresholds consistent with the labels seen so far, starting
from $[0, n]$. At the arriving point $i$ it asks for the label when $a \le i < b$ and then sets $b =
i$ if the label is $1$ and $a = i + 1$ if it is $0$; otherwise it infers the label $[b \le i]$ and
keeps the interval.

Source: the learner of D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active
learning*, Machine Learning 15 (1994), in substance, for thresholds on a line; written here with the
interval of consistent thresholds. -/
def calAsks (k : ℕ) (σ : Equiv.Perm (Fin n)) (t : Fin n) : Bool :=
  decide ((calState k σ t).1 ≤ σ t ∧ (σ t : ℕ) < (calState k σ t).2)

/-- **Label output by the learner at time $t$.** For a threshold $k$ and an order $\sigma$ of the
points $0, \dots, n - 1$, the label of the point $\sigma(t)$ that the learner outputs: the label $[k
\le \sigma(t)]$ if it asks for it, and the inferred label $[b \le \sigma(t)]$ otherwise, where $[a,
b]$ is its interval of thresholds before time $t$. The learner keeps the interval $[a, b]$ of
thresholds consistent with the labels seen so far, starting from $[0, n]$. At the arriving point $i$
it asks for the label when $a \le i < b$ and then sets $b = i$ if the label is $1$ and $a = i + 1$
if it is $0$; otherwise it infers the label $[b \le i]$ and keeps the interval.

Source: the learner of D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active
learning*, Machine Learning 15 (1994), in substance, for thresholds on a line; written here with the
interval of consistent thresholds. -/
def calAnswer (k : ℕ) (σ : Equiv.Perm (Fin n)) (t : Fin n) : Bool :=
  if calAsks k σ t then thresholdLabel k (σ t) else decide ((calState k σ t).2 ≤ σ t)

/-- **Number of labels asked by the learner.** For a threshold $k$ and an order $\sigma$ of the
points $0, \dots, n - 1$, the number of times $t$ at which the learner asks for a label. The learner
keeps the interval $[a, b]$ of thresholds consistent with the labels seen so far, starting from $[0,
n]$. At the arriving point $i$ it asks for the label when $a \le i < b$ and then sets $b = i$ if the
label is $1$ and $a = i + 1$ if it is $0$; otherwise it infers the label $[b \le i]$ and keeps the
interval.

Source: the learner of D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active
learning*, Machine Learning 15 (1994), in substance, for thresholds on a line; written here with the
interval of consistent thresholds. -/
def calQueries (k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ := #{t | calAsks k σ t}

-- Splitting the earlier times at the last one.
private theorem forall_lt_succ {t : ℕ} (ht : t < n) (P : Fin n → Prop) :
    (∀ s : Fin n, (s : ℕ) < t + 1 → P s) ↔ (∀ s : Fin n, (s : ℕ) < t → P s) ∧ P ⟨t, ht⟩ := by
  constructor
  · intro h
    exact ⟨fun s hs ↦ h s (by omega), h _ (by simp)⟩
  · rintro ⟨h, h'⟩ s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
    · exact h s hs
    · have : s = ⟨t, ht⟩ := Fin.ext hs
      exact this ▸ h'

-- The state before time `t`: the interval of thresholds consistent with the earlier labels.
private theorem calState_spec (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ t : ℕ, t ≤ n →
      (∀ x : ℕ, (calState k σ t).1 ≤ x ↔
        ∀ s : Fin n, (s : ℕ) < t → (σ s : ℕ) < k → (σ s : ℕ) < x) ∧
      (∀ x : ℕ, x < (calState k σ t).2 ↔
        x < n ∧ ∀ s : Fin n, (s : ℕ) < t → k ≤ (σ s : ℕ) → x < σ s)
  | 0, _ => by simp [calState]
  | t + 1, ht => by
    have ht' : t < n := by omega
    obtain ⟨ih1, ih2⟩ := calState_spec k σ t ht'.le
    set a := (calState k σ t).1
    set b := (calState k σ t).2
    set i : ℕ := (σ ⟨t, ht'⟩ : ℕ) with hi
    have hin : i < n := (σ ⟨t, ht'⟩).isLt
    have hst : calState k σ (t + 1) = calStep k (a, b) i := by
      simp only [calState, ht', ↓reduceDIte, a, b, i]
    rw [hst]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [forall_lt_succ ht' (fun s ↦ (σ s : ℕ) < k → (σ s : ℕ) < x), ← ih1]
      by_cases hask : a ≤ i ∧ i < b
      · by_cases hki : k ≤ i
        · simp only [calStep, hask, hki, and_self, ↓reduceIte]
          constructor
          · exact fun h ↦ ⟨h, fun h' ↦ absurd h' (by omega)⟩
          · exact fun h ↦ h.1
        · simp only [calStep, hask, hki, and_self, ↓reduceIte]
          constructor
          · intro h; exact ⟨by omega, fun _ ↦ by omega⟩
          · intro h; have := h.2 (by omega); omega
      · simp only [calStep, hask, ↓reduceIte]
        by_cases hki : k ≤ i
        · exact ⟨fun h ↦ ⟨h, fun h' ↦ absurd h' (by omega)⟩, fun h ↦ h.1⟩
        · -- the point lies below every known positive point, so it lies below `a`
          have hia : i < a := by
            by_contra hai
            have hib : ¬ i < b := fun h ↦ hask ⟨by omega, h⟩
            rw [ih2] at hib
            push Not at hib
            obtain ⟨s, hs, hks, hsi⟩ := hib hin
            omega
          exact ⟨fun h ↦ ⟨h, fun _ ↦ by omega⟩, fun h ↦ h.1⟩
    · rw [forall_lt_succ ht' (fun s ↦ k ≤ (σ s : ℕ) → x < (σ s : ℕ)), ← and_assoc, ← ih2]
      by_cases hask : a ≤ i ∧ i < b
      · by_cases hki : k ≤ i
        · simp only [calStep, hask, hki, and_self, ↓reduceIte]
          constructor
          · intro h; exact ⟨by omega, fun _ ↦ h⟩
          · intro h; exact h.2 hki
        · simp only [calStep, hask, hki, and_self, ↓reduceIte]
          exact ⟨fun h ↦ ⟨h, fun h' ↦ absurd h' hki⟩, fun h ↦ h.1⟩
      · simp only [calStep, hask, ↓reduceIte]
        by_cases hki : k ≤ i
        · -- the point lies above every known negative point, so it lies at or above `b`
          have hbi : b ≤ i := by
            by_contra hbi
            have hai : ¬ a ≤ i := fun h ↦ hask ⟨h, by omega⟩
            rw [ih1] at hai
            push Not at hai
            obtain ⟨s, hs, hsk, hsi⟩ := hai
            omega
          exact ⟨fun h ↦ ⟨h, fun _ ↦ by omega⟩, fun h ↦ h.1⟩
        · exact ⟨fun h ↦ ⟨h, fun h' ↦ absurd h' hki⟩, fun h ↦ h.1⟩

/-- **For every threshold and every order of arrival, the learner outputs the label of every point,
and it asks for the label of a point exactly when every earlier point below the threshold lies below
it and every earlier point at or above the threshold lies above it.**

Let $n \ge 0$ points $0, \dots, n - 1$ on a line carry the labels $\ell_k(i) = [k \le i]$ of a
threshold $k \in \mathbb{N}$, and let $\sigma$ be an order of arrival, a permutation of the points,
with the point $\sigma(t)$ at time $t$. The learner keeps the interval $[a, b]$ of thresholds
consistent with the labels seen so far, starting from $[0, n]$. At the arriving point $i$ it asks
for the label when $a \le i < b$ and then sets $b = i$ if the label is $1$ and $a = i + 1$ if it is
$0$; otherwise it infers the label $[b \le i]$ and keeps the interval. The learner is deterministic
given the order. For every threshold $k$, every order $\sigma$ and every time $t$:

1. the label it outputs for $\sigma(t)$ is $\ell_k(\sigma(t))$;
2. it asks for the label of $\sigma(t)$ if and only if, for every earlier time $s < t$, $\sigma(s) <
   \sigma(t)$ when $\sigma(s) < k$ and $\sigma(t) < \sigma(s)$ when $k \le \sigma(s)$.

So a point is asked for exactly when it is closer to the threshold than every earlier point on its
side.

Source: the learner of D. Cohn, L. Atlas and R. Ladner, *Improving generalization with active
learning*, Machine Learning 15 (1994), in substance. Derived here: items 1 and 2 in this form, with
the proof. -/
theorem cal_spec (k : ℕ) (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    calAnswer k σ t = thresholdLabel k (σ t) ∧
    (calAsks k σ t = true ↔
      ∀ s : Fin n, s < t → ((σ s : ℕ) < k → σ s < σ t) ∧ (k ≤ (σ s : ℕ) → σ t < σ s)) := by
  obtain ⟨h1, h2⟩ := calState_spec k σ t t.isLt.le
  have hin : ((σ t : ℕ)) < n := (σ t).isLt
  have hask : calAsks k σ t = true ↔
      ∀ s : Fin n, s < t → ((σ s : ℕ) < k → σ s < σ t) ∧ (k ≤ (σ s : ℕ) → σ t < σ s) := by
    simp only [calAsks, decide_eq_true_eq, h1, h2, hin, true_and, Fin.lt_def]
    constructor
    · rintro ⟨ha, hb⟩ s hs
      exact ⟨ha s hs, hb s hs⟩
    · intro h
      exact ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩
  refine ⟨?_, hask⟩
  unfold calAnswer
  split_ifs with hq
  · rfl
  · simp only [thresholdLabel, decide_eq_decide]
    simp only [calAsks, decide_eq_true_eq, not_and_or, not_le, not_lt] at hq
    constructor
    · intro hb
      by_contra hk
      push Not at hk
      have : (σ t : ℕ) < (calState k σ t).2 := (h2 _).mpr ⟨hin, fun s' hs' hks' ↦ by omega⟩
      omega
    · intro hk
      rcases hq with ha | hb
      · exfalso
        have ha' : ¬ (calState k σ t).1 ≤ (σ t : ℕ) := by omega
        rw [h1] at ha'
        push Not at ha'
        obtain ⟨s, hs, hsk, hsi⟩ := ha'
        omega
      · exact hb

/-! ### The average number of labels -/

-- The point `x` arrives before every other point between it and the threshold `k`.
private def FirstOnSide (k : ℕ) (τ : Equiv.Perm (Fin n)) (x : Fin n) : Prop :=
  if (x : ℕ) < k then ∀ y : Fin n, x < y → (y : ℕ) < k → τ x < τ y
  else ∀ y : Fin n, k ≤ (y : ℕ) → y < x → τ x < τ y

-- The learner asks for a point exactly when it arrives before the points between it and the
-- threshold.
private theorem calAsks_symm_iff (k : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    calAsks k σ (σ.symm x) = true ↔ FirstOnSide k σ.symm x := by
  rw [(cal_spec k σ (σ.symm x)).2, Equiv.apply_symm_apply]
  have hre : (∀ s : Fin n, s < σ.symm x →
      ((σ s : ℕ) < k → σ s < x) ∧ (k ≤ (σ s : ℕ) → x < σ s)) ↔
      ∀ y : Fin n, σ.symm y < σ.symm x → ((y : ℕ) < k → y < x) ∧ (k ≤ (y : ℕ) → x < y) := by
    constructor
    · intro h y hy
      simpa using h (σ.symm y) hy
    · intro h s hs
      simpa using h (σ s) (by simpa using hs)
  rw [hre]
  unfold FirstOnSide
  split_ifs with hx
  · constructor
    · intro h y hxy hyk
      by_contra hc
      push Not at hc
      have hne : σ.symm y ≠ σ.symm x := fun he ↦ (ne_of_gt hxy) (σ.symm.injective he)
      have := (h y (lt_of_le_of_ne hc hne)).1 hyk
      exact absurd hxy (not_lt.mpr this.le)
    · intro h y hy
      refine ⟨fun hyk ↦ ?_, fun hky ↦ ?_⟩
      · rcases lt_trichotomy y x with hyx | hyx | hyx
        · exact hyx
        · exact absurd (hyx ▸ hy) (lt_irrefl _)
        · exact absurd (h y hyx hyk) (not_lt.mpr hy.le)
      · rw [Fin.lt_def]; omega
  · constructor
    · intro h y hky hyx
      by_contra hc
      push Not at hc
      have hne : σ.symm y ≠ σ.symm x := fun he ↦ (ne_of_lt hyx) (σ.symm.injective he)
      have := (h y (lt_of_le_of_ne hc hne)).2 hky
      exact absurd hyx (not_lt.mpr this.le)
    · intro h y hy
      refine ⟨fun hyk ↦ ?_, fun hky ↦ ?_⟩
      · rw [Fin.lt_def]; omega
      · rcases lt_trichotomy y x with hyx | hyx | hyx
        · exact absurd (h y hky hyx) (not_lt.mpr hy.le)
        · exact absurd (hyx ▸ hy) (lt_irrefl _)
        · exact hyx

-- The map of `Fin n` that reverses the points below `k`.
private def revBelowFun (k : ℕ) (hk : k ≤ n) (j : Fin n) : Fin n :=
  if h : (j : ℕ) < k then ⟨k - 1 - j, by omega⟩ else j

-- It is an involution.
private theorem revBelowFun_invol (k : ℕ) (hk : k ≤ n) (j : Fin n) :
    revBelowFun k hk (revBelowFun k hk j) = j := by
  unfold revBelowFun
  by_cases h : (j : ℕ) < k
  · have h' : k - 1 - (j : ℕ) < k := by omega
    ext
    simp only [h, ↓reduceDIte, h']
    omega
  · simp [h]

-- The involution of `Fin n` that reverses the points below `k`.
private def revBelow (k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) where
  toFun := revBelowFun k hk
  invFun := revBelowFun k hk
  left_inv := revBelowFun_invol k hk
  right_inv := revBelowFun_invol k hk

-- Below the threshold, a point arrives first among the points from it up to the threshold in
-- `n! / (k - x)` orders.
private theorem card_first_below {k : ℕ} (hk : k ≤ n) (x : Fin n) (hx : (x : ℕ) < k) :
    (#{τ : Equiv.Perm (Fin n) | ∀ y : Fin n, x < y → (y : ℕ) < k → τ x < τ y} : ℝ) =
      n.factorial / ((k - x : ℕ) : ℝ) := by
  classical
  set ρ := revBelow k hk
  set i₀ : Fin n := ⟨k - 1 - x, by omega⟩
  have hρ : ∀ j : Fin n, (j : ℕ) < k → (ρ j : ℕ) = k - 1 - j := fun j hj ↦ by
    simp [ρ, revBelow, revBelowFun, hj]
  have hρi : ρ i₀ = x := Fin.ext (by rw [hρ i₀ (by simp [i₀]; omega)]; simp [i₀]; omega)
  have hE : ∀ τ : Equiv.Perm (Fin n), (∀ y : Fin n, x < y → (y : ℕ) < k → τ x < τ y) ↔
      ∀ j : Fin n, j < i₀ → (τ * ρ) i₀ < (τ * ρ) j := by
    intro τ
    simp only [Equiv.Perm.mul_apply, hρi]
    constructor
    · intro h j hj
      have hj' : (j : ℕ) < k := by simp [Fin.lt_def, i₀] at hj; omega
      apply h
      · rw [Fin.lt_def, hρ j hj']; simp [Fin.lt_def, i₀] at hj; omega
      · rw [hρ j hj']; omega
    · intro h y hxy hyk
      have hj : ((ρ y : Fin n) : ℕ) < k := by rw [hρ y hyk]; omega
      have hyy : ρ (ρ y) = y := Fin.ext (by rw [hρ _ hj, hρ y hyk]; omega)
      have := h (ρ y) (by rw [Fin.lt_def, hρ y hyk]; simp [i₀]; rw [Fin.lt_def] at hxy; omega)
      rwa [hyy] at this
  have hcount : (#{τ : Equiv.Perm (Fin n) | ∀ y : Fin n, x < y → (y : ℕ) < k → τ x < τ y} : ℝ) =
      #{τ : Equiv.Perm (Fin n) | ∀ j : Fin n, j < i₀ → τ i₀ < τ j} := by
    rw [Finset.filter_congr fun τ _ ↦ hE τ]
    have := Finset.card_equiv (Equiv.mulRight ρ)
      (s := univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ j : Fin n, j < i₀ → (τ * ρ) i₀ < (τ * ρ) j)
      (t := univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ j : Fin n, j < i₀ → τ i₀ < τ j)
      (fun τ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight])
    exact_mod_cast this
  have hi₀ : (i₀ : ℕ) + 1 = k - x := by simp only [i₀]; omega
  rw [hcount, card_prefix_first, ← hi₀]
  push_cast
  ring

-- At or above the threshold, a point arrives first among the points from the threshold up to it
-- in `n! / (x - k + 1)` orders.
private theorem card_first_above {k : ℕ} (hk : k ≤ n) (x : Fin n) (hx : k ≤ (x : ℕ)) :
    (#{τ : Equiv.Perm (Fin n) | ∀ y : Fin n, k ≤ (y : ℕ) → y < x → τ x < τ y} : ℝ) =
      n.factorial / ((x - k + 1 : ℕ) : ℝ) := by
  classical
  have hrx : ((Fin.rev x : Fin n) : ℕ) < n - k := by rw [Fin.val_rev]; omega
  have h := card_first_below (Nat.sub_le n k) (Fin.rev x) hrx
  set ρ : Equiv.Perm (Fin n) := Fin.revPerm with hρ
  have hE : ∀ τ : Equiv.Perm (Fin n), (∀ y : Fin n, k ≤ (y : ℕ) → y < x → τ x < τ y) ↔
      ∀ y : Fin n, Fin.rev x < y → (y : ℕ) < n - k →
        (τ * ρ) (Fin.rev x) < (τ * ρ) y := by
    intro τ
    simp only [Equiv.Perm.mul_apply, hρ, Fin.revPerm_apply, Fin.rev_rev]
    constructor
    · intro h' y hxy hyk
      apply h'
      · rw [Fin.val_rev]; omega
      · rw [Fin.lt_def, Fin.val_rev]; rw [Fin.lt_def, Fin.val_rev] at hxy; omega
    · intro h' y hky hyx
      have h1 : Fin.rev x < Fin.rev y := by
        rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]
        rw [Fin.lt_def] at hyx
        omega
      have h2 : ((Fin.rev y : Fin n) : ℕ) < n - k := by rw [Fin.val_rev]; omega
      have := h' (Fin.rev y) h1 h2
      rwa [Fin.rev_rev] at this
  have hcount : (#{τ : Equiv.Perm (Fin n) | ∀ y : Fin n, k ≤ (y : ℕ) → y < x → τ x < τ y} : ℝ) =
      #{τ : Equiv.Perm (Fin n) | ∀ y : Fin n, Fin.rev x < y → (y : ℕ) < n - k →
        τ (Fin.rev x) < τ y} := by
    rw [Finset.filter_congr fun τ _ ↦ hE τ]
    have := Finset.card_equiv (Equiv.mulRight ρ)
      (s := univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ y : Fin n, Fin.rev x < y →
        (y : ℕ) < n - k → (τ * ρ) (Fin.rev x) < (τ * ρ) y)
      (t := univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ y : Fin n, Fin.rev x < y →
        (y : ℕ) < n - k → τ (Fin.rev x) < τ y)
      (fun τ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight])
    exact_mod_cast this
  rw [hcount, h]
  congr 2
  rw [Fin.val_rev]
  omega

/-- **For a threshold $k \le n$, the number of labels asked by the learner, summed over the $n!$
orders of arrival of $n$ points, is $n!(H_k + H_{n-k})$, and for $n \ge 1$ it is at most $n! \cdot
2(1 + \ln n)$.**

Let $n \ge 0$ points $0, \dots, n - 1$ on a line carry the labels $\ell_k(i) = [k \le i]$ of a
threshold $k \in \mathbb{N}$, and let $\sigma$ be an order of arrival, a permutation of the points,
with the point $\sigma(t)$ at time $t$. The learner keeps the interval $[a, b]$ of thresholds
consistent with the labels seen so far, starting from $[0, n]$. At the arriving point $i$ it asks
for the label when $a \le i < b$ and then sets $b = i$ if the label is $1$ and $a = i + 1$ if it is
$0$; otherwise it infers the label $[b \le i]$ and keeps the interval. Let $H_m = 1 + 1/2 + \dots +
1/m$, with $H_0 = 0$. Assume $k \le n$. Then

1. $\sum_\sigma N_k(\sigma) = n!\,(H_k + H_{n-k})$, where $N_k(\sigma)$ is the number of labels
   asked for the order $\sigma$ and the sum runs over the $n!$ permutations;
2. if $n \ge 1$, this sum is at most $n! \cdot 2(1 + \ln n)$.

Averaged over the order of arrival, for a fixed threshold, the learner asks for $H_k + H_{n-k}$
labels. The threshold satisfies $k \le n$ because for $k > n$ every point is labelled $0$, as for $k
= n$.

Source: in substance, a logarithmic number of labels for thresholds is in S. Dasgupta, *Coarse
sample complexity bounds for active learning*, Advances in Neural Information Processing Systems 18
(NIPS 2005), 2005. Derived here: the exact sum and the bound, with the proof, from the probability
$1/r$ that a point arrives first among $r$ given points (D. M. Mount, *CMSC 754: Computational
Geometry*, Spring 2020, Lecture 7, “Computing the Minimum,” pp. 50–51). -/
theorem sum_calQueries {k : ℕ} (hk : k ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), (calQueries k σ : ℝ) =
        n.factorial * ((harmonic k : ℝ) + harmonic (n - k)) ∧
      (1 ≤ n → ∑ σ : Equiv.Perm (Fin n), (calQueries k σ : ℝ) ≤
        n.factorial * (2 * (1 + Real.log n))) := by
  classical
  -- the number of labels as a sum over the points
  have hq : ∀ σ : Equiv.Perm (Fin n), (calQueries k σ : ℝ) =
      ∑ x : Fin n, if FirstOnSide k σ.symm x then 1 else 0 := by
    intro σ
    rw [calQueries, Finset.card_filter, Nat.cast_sum, ← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [calAsks_symm_iff]
    split_ifs <;> simp
  have hsum : ∑ σ : Equiv.Perm (Fin n), (calQueries k σ : ℝ) =
      ∑ x : Fin n, (#{τ : Equiv.Perm (Fin n) | FirstOnSide k τ x} : ℝ) := by
    simp only [hq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    exact (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun τ ↦ if FirstOnSide k τ x then (1 : ℝ) else 0)).trans (by simp)
  have hcard : ∀ x : Fin n, (#{τ : Equiv.Perm (Fin n) | FirstOnSide k τ x} : ℝ) =
      if (x : ℕ) < k then n.factorial / ((k - x : ℕ) : ℝ)
      else n.factorial / ((x - k + 1 : ℕ) : ℝ) := by
    intro x
    unfold FirstOnSide
    split_ifs with hx
    · exact card_first_below hk x hx
    · exact card_first_above hk x (by omega)
  have hval : ∑ σ : Equiv.Perm (Fin n), (calQueries k σ : ℝ) =
      n.factorial * ((harmonic k : ℝ) + harmonic (n - k)) := by
    rw [hsum]
    simp only [hcard]
    have hH : ∀ m : ℕ, (n.factorial : ℝ) * (harmonic m : ℝ) =
        ∑ j ∈ range m, (n.factorial : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      intro m
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum, div_eq_mul_inv]
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x < k then (n.factorial : ℝ) / ((k - x : ℕ) : ℝ)
      else (n.factorial : ℝ) / ((x - k + 1 : ℕ) : ℝ)) n, ← sum_range_add_sum_Ico _ hk, mul_add,
      hH, hH]
    congr 1
    · rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      have hc : k - 1 - j < k := by omega
      simp only [hc, ↓reduceIte]
      congr 3
      omega
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      have hc : ¬ k + j < k := by omega
      simp only [hc, ↓reduceIte]
      congr 3
      omega
  refine ⟨hval, fun hn ↦ ?_⟩
  rw [hval]
  have hlog : ∀ m : ℕ, m ≤ n → (harmonic m : ℝ) ≤ 1 + Real.log n := by
    intro m hm
    refine (harmonic_le_one_add_log m).trans ?_
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero, add_zero, le_add_iff_nonneg_right]
      exact Real.log_nonneg (by exact_mod_cast hn)
    · have := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hm : (m : ℝ) ≤ n)
      linarith
  have h1 := hlog k hk
  have h2 := hlog (n - k) (Nat.sub_le n k)
  have hf : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  nlinarith

/-! ### Adaptive learners -/

/-- **Adaptive learner that asks for labels.** For $n$ points, a decision tree whose leaves output a
labelling of all points and whose internal nodes ask for the label of one point and continue in one
subtree if it is $0$ and in the other if it is $1$. Later questions may depend on all earlier
answers.

Source: the adaptive learners whose numbers of labels are studied in S. Dasgupta, *Coarse sample
complexity bounds for active learning*, Advances in Neural Information Processing Systems 18 (NIPS
2005), 2005; written here as decision trees on the label queries. -/
abbrev LabelTree (n : ℕ) := OracleInlining.Tree (Fin n) (Fin n → Bool)

namespace LabelTree

/-- **Labelling output by an adaptive learner on a target.** For an adaptive learner $T$ on $n$
points and a target labelling $f$, the labelling at the leaf reached when every question about a
point $i$ is answered with $f(i)$.

Source: introduced here as notation. -/
def eval (T : LabelTree n) (f : Fin n → Bool) : Fin n → Bool := (OracleInlining.run f T).2

/-- **Number of labels asked by an adaptive learner on a target.** For an adaptive learner $T$ on
$n$ points and a target labelling $f$, the number of questions on the path followed when every
question about a point $i$ is answered with $f(i)$, a point asked twice counting twice.

Source: introduced here as notation. -/
def cost (T : LabelTree n) (f : Fin n → Bool) : ℕ := (OracleInlining.run f T).1.length

-- The points asked on the path of a target.
private def asked (T : LabelTree n) (f : Fin n → Bool) : Finset (Fin n) :=
  (OracleInlining.run f T).1.toFinset

-- A question passes to the subtree of its answer.
private theorem eval_ask (i : Fin n) (t₀ t₁ : LabelTree n) (f : Fin n → Bool) :
    eval (.ask i t₀ t₁) f = if f i then eval t₁ f else eval t₀ f := by
  cases h : f i <;> simp [eval, OracleInlining.run, h]

private theorem cost_ask (i : Fin n) (t₀ t₁ : LabelTree n) (f : Fin n → Bool) :
    cost (.ask i t₀ t₁) f = 1 + if f i then cost t₁ f else cost t₀ f := by
  cases h : f i <;> simp [cost, OracleInlining.run, h, Nat.add_comm]

private theorem asked_ask (i : Fin n) (t₀ t₁ : LabelTree n) (f : Fin n → Bool) :
    asked (.ask i t₀ t₁) f = insert i (if f i then asked t₁ f else asked t₀ f) := by
  cases h : f i <;> simp [asked, OracleInlining.run, h]

-- At most as many points are asked as labels.
private theorem card_asked_le (T : LabelTree n) (f : Fin n → Bool) : #(T.asked f) ≤ T.cost f :=
  List.toFinset_card_le _

-- Two targets that agree on the points asked for the first give the same output.
private theorem eval_eq_of_agree (T : LabelTree n) (f g : Fin n → Bool)
    (h : ∀ i ∈ T.asked f, g i = f i) : T.eval g = T.eval f := by
  induction T with
  | done out => rfl
  | ask i t₀ t₁ ih₀ ih₁ =>
    have hi : g i = f i := h i (by simp [asked_ask])
    simp only [eval_ask, hi]
    split_ifs with hf
    · exact ih₁ fun j hj ↦ h j (by simp [asked_ask, hf, hj])
    · exact ih₀ fun j hj ↦ h j (by simp [asked_ask, hf, hj])

-- A tree that outputs every target of a class, with at most `d` labels each, has at most
-- `2 ^ d` targets in the class.
private theorem card_le_two_pow (T : LabelTree n) :
    ∀ (C : Finset (Fin n → Bool)) (d : ℕ), (∀ f ∈ C, T.eval f = f) →
      (∀ f ∈ C, T.cost f ≤ d) → #C ≤ 2 ^ d := by
  induction T with
  | done out =>
    intro C d hC _
    have : C ⊆ {out} := fun f hf ↦ by simp [← hC f hf, eval, OracleInlining.run]
    exact (card_le_card this).trans (by simp [Nat.one_le_two_pow])
  | ask i t₀ t₁ ih₀ ih₁ =>
    intro C d hC hd
    rcases C.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · simp
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
      have := hd f₀ hf₀
      simp only [cost_ask] at this
      exact ⟨d - 1, by omega⟩
    have h₀ := ih₀ (C.filter fun f ↦ f i = false) d
      (fun f hf ↦ by
        rw [mem_filter] at hf
        have := hC f hf.1
        simpa [eval_ask, hf.2] using this)
      (fun f hf ↦ by
        rw [mem_filter] at hf
        have := hd f hf.1
        simp only [cost_ask, hf.2] at this
        simp at this
        omega)
    have h₁ := ih₁ (C.filter fun f ↦ f i = true) d
      (fun f hf ↦ by
        rw [mem_filter] at hf
        have := hC f hf.1
        simpa [eval_ask, hf.2] using this)
      (fun f hf ↦ by
        rw [mem_filter] at hf
        have := hd f hf.1
        simp only [cost_ask, hf.2, ↓reduceIte] at this
        omega)
    have hsplit := card_filter_add_card_filter_not (s := C) (fun f ↦ f i = true)
    simp only [Bool.not_eq_true] at hsplit
    rw [pow_succ]
    omega

end LabelTree

/-- **Every adaptive learner on $n$ points that outputs the labels of every threshold $k \le n$ asks
for at least $\lceil \log_2(n + 1) \rceil$ labels for some threshold.**

Let $T$ be an adaptive learner on the points $0, \dots, n - 1$ that asks for labels, and assume that
for every threshold $k \le n$ it outputs the labelling $\ell_k(i) = [k \le i]$ when its questions
are answered with $\ell_k$. Then some threshold $k \le n$ makes it ask for at least $\lceil
\log_2(n + 1) \rceil$ labels.

Source: derived here, with its proof. -/
theorem exists_cost_ge_clog (T : LabelTree n)
    (hT : ∀ k ≤ n, T.eval (thresholdLabel k) = thresholdLabel k) :
    ∃ k ≤ n, Nat.clog 2 (n + 1) ≤ T.cost (thresholdLabel k) := by
  classical
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range (n + 1)) (fun k ↦ T.cost (thresholdLabel k))
    nonempty_range_add_one
  refine ⟨k, by simpa [Nat.lt_succ_iff] using hk, Nat.clog_le_of_le_pow ?_⟩
  have hinj : Set.InjOn (fun k ↦ (thresholdLabel k : Fin n → Bool)) (range (n + 1)) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := congrFun hab ⟨a, by omega⟩
      simp [thresholdLabel] at this
      omega
    · have := congrFun hab ⟨b, by omega⟩
      simp [thresholdLabel] at this
      omega
  have hC := LabelTree.card_le_two_pow T ((range (n + 1)).image fun k ↦ thresholdLabel k)
    (T.cost (thresholdLabel k))
    (fun f hf ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
      exact hT j (by simpa [Nat.lt_succ_iff] using hj))
    (fun f hf ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
      exact hmax j hj)
  rwa [card_image_of_injOn hinj, card_range] at hC

/-- **For the class of labellings of $n$ points with at most one positive point, every adaptive
learner that outputs each of them asks for at least $n$ labels when no point is positive.**

Let $T$ be an adaptive learner on the points $0, \dots, n - 1$ that asks for labels, and assume that
it outputs the labelling $0$ when its questions are answered with $0$, and the labelling $e_j$ with
the single positive point $j$ when they are answered with $e_j$, for every point $j$. Then on the
labelling $0$ it asks for at least $n$ labels.

Source: in substance, classes for which active learning needs as many labels as points are in S.
Dasgupta, *Coarse sample complexity bounds for active learning*, Advances in Neural Information
Processing Systems 18 (NIPS 2005), 2005. Derived here: this form, with the proof. -/
theorem le_cost_of_singletons (T : LabelTree n) (h0 : T.eval (fun _ ↦ false) = fun _ ↦ false)
    (h1 : ∀ j, T.eval (fun i ↦ decide (i = j)) = fun i ↦ decide (i = j)) :
    n ≤ T.cost fun _ ↦ false := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : #(T.asked fun _ ↦ false) < n :=
    (LabelTree.card_asked_le T _).trans_lt hlt
  obtain ⟨j, hj⟩ : ∃ j, j ∉ T.asked fun _ ↦ false := by
    by_contra hall
    push Not at hall
    have : (univ : Finset (Fin n)) ⊆ T.asked fun _ ↦ false := fun j _ ↦ hall j
    have := card_le_card this
    simp at this
    omega
  have heq := LabelTree.eval_eq_of_agree T (fun _ ↦ false) (fun i ↦ decide (i = j))
    (fun i hi ↦ by simp only [decide_eq_false_iff_not]; rintro rfl; exact hj hi)
  rw [h1 j, h0] at heq
  simpa using congrFun heq j

end Cslib.MachineLearning.PACLearning.ActiveLearningThreshold
