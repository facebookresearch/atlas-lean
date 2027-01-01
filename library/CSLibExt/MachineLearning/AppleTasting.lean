/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Apple tasting

A taster learns whether an apple is ripe only by eating it. If the apples ripen at an unknown
time, how many mistakes must it make?

There are $T$ rounds $t = 0, \dots, T - 1$. In each round the learner answers yes (it eats the
apple) or no (it throws the apple away), and the round has a label: $1$ for a ripe apple, $0$ for
an unripe one. A mistake is a yes on a label $0$ or a no on a label $1$. The learner sees the label
of a round only when it answered yes there; after a no it sees nothing. The labels are $0$ up to an
unknown switch round $s \in \{0, \dots, T\}$ and $1$ from round $s$ on; for $s = T$ every label is
$0$. A deterministic learner chooses each answer from the feedback of the earlier rounds, and the
switch round may be chosen knowing the learner. A random learner draws a deterministic learner from
a probability law before the first round; the switch round may be chosen knowing the law but not
the draw.

* `history`: the feedback that a learner has seen after $t$ rounds.
* `mistakes`: the number of mistakes of a learner in the first $T$ rounds.
* `stagedTaster`: the learner that, until it sees a label $1$, says yes in round $k$, then after
  gaps $k, k - 1, \dots, 2$, and in every round after these; after a label $1$ it says yes.
* `deterministic_value`: the least number of mistakes that a deterministic learner can guarantee
  is the largest $k$ with $k(k + 1)/2 \le T$, and the staged taster with this $k$ guarantees
  it.
* `random_mistakes_ge`: for a random learner whose number of mistakes for each switch round is
  measurable, the expected number of mistakes averaged over the
  $T + 1$ switch rounds is at least $c - c(c + 1)(c + 2)/(6(T + 1))$ for every integer $c \ge 0$,
  and for some switch round it is at least $\sqrt{T/2} - 3/4$ and at least
  $\frac{2}{3}\sqrt{2T} - 2$.

**Reading.** With the label shown after every round, one mistake is enough: say no until the
first label $1$ and yes after it, as a test checks in the setting of online classification. When
the label is shown only after a yes, a deterministic learner cannot guarantee fewer mistakes than
the largest $k$ with $k(k + 1)/2 \le T$, and a random learner whose number of mistakes for each
switch round is measurable makes in expectation at least
$\frac{2}{3}\sqrt{2T} - 2$ mistakes for some switch round.

## References

* D. P. Helmbold, N. Littlestone and P. M. Long, *Apple tasting*, Information and Computation 161
  (2000), 85–139.
-/

@[expose] public section

namespace Cslib.MachineLearning.AppleTasting

open MeasureTheory Finset

/-- **Feedback seen by an apple-tasting learner.** Let $L$ map each list of feedbacks to an answer,
true for yes and false for no, and let $y_0, y_1, \dots$ be labels in $\{0, 1\}$, false standing for
$0$ and true for $1$. The feedback after $0$ rounds is the empty list. The feedback after $t + 1$
rounds is the feedback after $t$ rounds followed by the label $y_t$, when $L$ answers yes on the
feedback after $t$ rounds, and by an empty entry otherwise.

Source: the apple-tasting protocol of D. P. Helmbold, N. Littlestone and P. M. Long, *Apple
tasting*, Information and Computation 161 (2000), 85–139; written here as a list of feedbacks. -/
def history (L : List (Option Bool) → Bool) (y : ℕ → Bool) : ℕ → List (Option Bool)
  | 0 => []
  | t + 1 => history L y t ++ [if L (history L y t) then some (y t) else none]

/-- **Mistakes of an apple-tasting learner.** Let $L$ map each list of feedbacks to an answer, true
for yes and false for no, and let $y_0, y_1, \dots$ be labels in $\{0, 1\}$, false standing for $0$
and true for $1$. In round $t$ the learner gives the answer of $L$ on the feedback of the first $t$
rounds, in which the label of an earlier round appears exactly when the learner answered yes there.
The number of mistakes in the first $T$ rounds is the number of rounds $t < T$ whose answer differs
from $y_t$: a yes on a label $0$ or a no on a label $1$.

Source: the mistakes of D. P. Helmbold, N. Littlestone and P. M. Long, *Apple tasting*, Information
and Computation 161 (2000), 85–139. -/
def mistakes (L : List (Option Bool) → Bool) (y : ℕ → Bool) (T : ℕ) : ℕ :=
  ∑ t ∈ range T, if L (history L y t) = y t then 0 else 1

/-- **The staged taster.** For $k = 0$ the staged taster answers yes in every round. For $k \ge 1$
it answers yes in every round after the first label $1$ that it has seen; before that it answers no
in rounds $0, \dots, k - 1$ and yes in round $k$, and from round $k + 1$ on it answers as the staged
taster with $k - 1$ answers on the feedback of the rounds from $k + 1$ on. Until it sees a label
$1$, it thus answers yes exactly in the rounds $a_1 < a_2 < \dots < a_k$ with $a_1 = k$ and
$a_{i+1} - a_i = k + 1 - i$ for $1 \le i < k$, which are the gaps $k, k - 1, \dots, 2$, and in every
round after $a_k$.

Source: introduced here as notation. -/
def stagedTaster : ℕ → List (Option Bool) → Bool
  | 0, _ => true
  | k + 1, h =>
    if some true ∈ h then true
    else if h.length < k + 1 then false
    else if h.length = k + 1 then true
    else stagedTaster k (h.drop (k + 2))

/-! ### Runs -/

-- After `n` rounds, a learner goes on as the learner that is given the first `n` feedbacks.
private lemma history_add (L : List (Option Bool) → Bool) (y : ℕ → Bool) (n : ℕ) :
    ∀ t, history L y (n + t) =
      history L y n ++ history (fun h => L (history L y n ++ h)) (fun i => y (n + i)) t
  | 0 => by simp [history]
  | t + 1 => by
    rw [← add_assoc, history, history_add L y n t, history, List.append_assoc]

-- The mistakes of the first `n + m` rounds split at round `n`.
private lemma mistakes_add (L : List (Option Bool) → Bool) (y : ℕ → Bool) (n m : ℕ) :
    mistakes L y (n + m) = mistakes L y n +
      mistakes (fun h => L (history L y n ++ h)) (fun i => y (n + i)) m := by
  unfold mistakes
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [history_add]

-- Before its first yes, a learner has seen nothing, whatever the labels.
private lemma history_eq_replicate (L : List (Option Bool) → Bool) (n : ℕ)
    (h : ∀ t < n, L (List.replicate t none) = false) (y : ℕ → Bool) :
    ∀ t ≤ n, history L y t = List.replicate t none
  | 0, _ => rfl
  | t + 1, ht => by
    rw [history, history_eq_replicate L n h y t (by omega), h t (by omega)]
    simp [List.replicate_succ']

-- Rounds answered no on the labels of switch round `s`: one mistake for each round from `s` on.
private lemma sum_no_threshold (s : ℕ) :
    ∀ n, (∑ t ∈ range n, if false = decide (s ≤ t) then 0 else 1) = n - s
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_no_threshold s n]
    by_cases hs : s ≤ n
    · simp [hs]; omega
    · simp [hs]; omega

-- If a learner says no in the first `n` rounds, it makes `n - s` mistakes there.
private lemma mistakes_of_no (L : List (Option Bool) → Bool) (n s : ℕ)
    (h : ∀ t < n, L (List.replicate t none) = false) :
    mistakes L (fun t => decide (s ≤ t)) n = n - s := by
  unfold mistakes
  rw [← sum_no_threshold s n]
  refine sum_congr rfl fun t ht => ?_
  rw [history_eq_replicate L n h _ t (mem_range.1 ht).le, h t (mem_range.1 ht)]

-- The run at the first yes, in round `a`: before it the mistakes of the rounds from `s` on; when
-- the switch comes later, one mistake at round `a` and then the game of the later rounds.
private lemma first_yes (L : List (Option Bool) → Bool) (T a : ℕ) (haT : a < T)
    (hno : ∀ t < a, L (List.replicate t none) = false) (hyes : L (List.replicate a none) = true) :
    (∀ s ≤ a, a - s ≤ mistakes L (fun t => decide (s ≤ t)) T) ∧
    ∀ s ≤ T - (a + 1), mistakes L (fun t => decide (a + 1 + s ≤ t)) T =
      1 + mistakes (fun h => L (List.replicate a none ++ [some false] ++ h))
        (fun t => decide (s ≤ t)) (T - (a + 1)) := by
  refine ⟨fun s _ => ?_, fun s hs => ?_⟩
  · have h := mistakes_add L (fun t => decide (s ≤ t)) a (T - a)
    rw [show a + (T - a) = T by omega, mistakes_of_no L a s hno] at h
    omega
  · have hP : history L (fun t => decide (a + 1 + s ≤ t)) (a + 1) =
        List.replicate a none ++ [some false] := by
      rw [history, history_eq_replicate L a hno _ a le_rfl, hyes]
      simp only [↓reduceIte, List.append_cancel_left_eq, List.cons.injEq, Option.some.injEq,
        decide_eq_false_iff_not, not_le, and_true]
      omega
    have h := mistakes_add L (fun t => decide (a + 1 + s ≤ t)) (a + 1) (T - (a + 1))
    rw [show a + 1 + (T - (a + 1)) = T by omega, hP] at h
    rw [h]
    congr 1
    · have h1 := mistakes_add L (fun t => decide (a + 1 + s ≤ t)) a 1
      rw [mistakes_of_no L a _ hno, show a - (a + 1 + s) = 0 by omega, zero_add] at h1
      rw [h1]
      simp [mistakes, history, history_eq_replicate L a hno _ a le_rfl, hyes]
      omega
    · congr 1
      funext t
      exact decide_eq_decide.2 (by omega)

-- A learner that makes at most `k` mistakes for every switch round has `2 T ≤ k (k + 3)`.
private lemma two_mul_le_of_mistakes_le (k : ℕ) :
    ∀ (T : ℕ) (L : List (Option Bool) → Bool),
      (∀ s ≤ T, mistakes L (fun t => decide (s ≤ t)) T ≤ k) → 2 * T ≤ k * (k + 3) := by
  induction k with
  | zero =>
    intro T L h
    by_cases hex : ∃ t, t < T ∧ L (List.replicate t none) = true
    · exfalso
      have ha := Nat.find_spec hex
      have hno : ∀ t < Nat.find hex, L (List.replicate t none) = false := fun t ht => by
        have := Nat.find_min hex ht
        simpa [show t < T by omega] using this
      have h2 := (first_yes L T _ ha.1 hno ha.2).2 (T - (Nat.find hex + 1)) le_rfl
      have h3 := h (Nat.find hex + 1 + (T - (Nat.find hex + 1))) (by omega)
      omega
    · push Not at hex
      have h0 := h 0 (Nat.zero_le _)
      rw [mistakes_of_no L T 0 fun t ht => by simpa using hex t ht] at h0
      omega
  | succ k ih =>
    intro T L h
    by_cases hex : ∃ t, t < T ∧ L (List.replicate t none) = true
    · have ha := Nat.find_spec hex
      set a := Nat.find hex with hadef
      have hno : ∀ t < a, L (List.replicate t none) = false := fun t ht => by
        have := Nat.find_min hex ht
        simpa [show t < T by omega] using this
      obtain ⟨h1, h2⟩ := first_yes L T a ha.1 hno ha.2
      have hak : a ≤ k + 1 := by
        have := h1 0 (Nat.zero_le _)
        have := h 0 (Nat.zero_le _)
        omega
      have hrest := ih (T - (a + 1)) (fun h => L (List.replicate a none ++ [some false] ++ h))
        fun s hs => by
        have := h2 s hs
        have := h (a + 1 + s) (by omega)
        omega
      have e : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * k + 4 := by ring
      rw [e]
      omega
    · push Not at hex
      have h0 := h 0 (Nat.zero_le _)
      rw [mistakes_of_no L T 0 fun t ht => by simpa using hex t ht] at h0
      have e : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * k + 4 := by ring
      rw [e]
      omega

-- The staged taster says yes forever once it has seen a label 1.
private lemma stagedTaster_of_mem (k : ℕ) (h : List (Option Bool)) (hh : some true ∈ h) :
    stagedTaster k h = true := by
  cases k with
  | zero => rfl
  | succ k => simp [stagedTaster, hh]

-- The staged taster with `k + 1` says no in its first `k + 1` rounds.
private lemma stagedTaster_no (k t : ℕ) (ht : t < k + 1) :
    stagedTaster (k + 1) (List.replicate t none) = false := by
  simp [stagedTaster, ht]

-- After a yes in round `k + 1` that showed a label 0, it goes on as the staged taster with `k`.
private lemma stagedTaster_after (k : ℕ) :
    (fun h => stagedTaster (k + 1) (List.replicate (k + 1) none ++ [some false] ++ h)) =
      stagedTaster k := by
  funext h
  by_cases hh : some true ∈ h
  · rw [stagedTaster_of_mem _ _ hh, stagedTaster_of_mem _ _ (by simp [hh])]
  · have hlen : (List.replicate (k + 1) none ++ [some false] ++ h).length = k + 2 + h.length := by
      simp; omega
    have hmem : some true ∉ List.replicate (k + 1) none ++ [some false] ++ h := by simp [hh]
    rw [stagedTaster]
    simp only [hmem, ↓reduceIte, hlen, show ¬ (k + 2 + h.length < k + 1) by omega,
      show k + 2 + h.length ≠ k + 1 by omega]
    rw [List.drop_left' (by simp)]

-- The staged taster with `k` makes at most `k` mistakes when `2 T ≤ k (k + 3)`.
private lemma stagedTaster_mistakes_le (k : ℕ) :
    ∀ T, 2 * T ≤ k * (k + 3) →
      ∀ s ≤ T, mistakes (stagedTaster k) (fun t => decide (s ≤ t)) T ≤ k := by
  induction k with
  | zero =>
    intro T hT s _
    have : T = 0 := by omega
    subst this
    simp [mistakes]
  | succ k ih =>
    intro T hT s hs
    by_cases hTk : T ≤ k + 1
    · rw [mistakes_of_no _ T s fun t ht => stagedTaster_no k t (by omega)]
      omega
    have hno : ∀ t < k + 1, stagedTaster (k + 1) (List.replicate t none) = false :=
      fun t ht => stagedTaster_no k t ht
    have hyes : stagedTaster (k + 1) (List.replicate (k + 1) none) = true := by
      simp [stagedTaster]
    obtain ⟨h1, h2⟩ := first_yes (stagedTaster (k + 1)) T (k + 1) (by omega) hno hyes
    by_cases hsk : s ≤ k + 1
    · -- the switch comes before the first yes, which sees a label 1
      have hP : history (stagedTaster (k + 1)) (fun t => decide (s ≤ t)) (k + 2) =
          List.replicate (k + 1) none ++ [some true] := by
        rw [history, history_eq_replicate _ (k + 1) hno _ (k + 1) le_rfl, hyes]
        simp; omega
      have h := mistakes_add (stagedTaster (k + 1)) (fun t => decide (s ≤ t)) (k + 2) (T - (k + 2))
      rw [show k + 2 + (T - (k + 2)) = T by omega, hP] at h
      have hrest : mistakes (fun h => stagedTaster (k + 1)
          (List.replicate (k + 1) none ++ [some true] ++ h)) (fun i => decide (s ≤ k + 2 + i))
            (T - (k + 2)) = 0 := by
        have hL : (fun h => stagedTaster (k + 1)
            (List.replicate (k + 1) none ++ [some true] ++ h)) = fun _ => true :=
          funext fun h => stagedTaster_of_mem _ _ (by simp)
        rw [hL]
        unfold mistakes
        refine sum_eq_zero fun t _ => ?_
        simp; omega
      have hfirst := mistakes_add (stagedTaster (k + 1)) (fun t => decide (s ≤ t)) (k + 1) 1
      rw [mistakes_of_no _ (k + 1) s hno] at hfirst
      have hone : mistakes (fun h => stagedTaster (k + 1)
          (history (stagedTaster (k + 1)) (fun t => decide (s ≤ t)) (k + 1) ++ h))
            (fun i => decide (s ≤ k + 1 + i)) 1 = 0 := by
        rw [history_eq_replicate _ (k + 1) hno _ (k + 1) le_rfl]
        simp [mistakes, history, hyes]
        omega
      rw [hone, show k + 1 + 1 = k + 2 from rfl] at hfirst
      rw [hrest] at h
      omega
    · -- the first yes sees a label 0; the later game is that of the taster with `k`
      have hs' : s - (k + 2) ≤ T - (k + 1 + 1) := by omega
      have h := h2 (s - (k + 2)) hs'
      rw [show k + 1 + 1 + (s - (k + 2)) = s by omega, stagedTaster_after] at h
      have := ih (T - (k + 1 + 1)) (by
        have e : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * k + 4 := by ring
        omega) (s - (k + 2)) hs'
      omega

/-! ### Random learners -/

-- The sum of `n - s` over `s = 0, …, n`.
private lemma sum_range_sub (n : ℕ) :
    ∑ s ∈ range (n + 1), ((n - s : ℕ) : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have : ∀ s ∈ range (n + 1), ((n + 1 - (s + 1) : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) :=
      fun s _ => by rw [Nat.add_sub_add_right]
    rw [sum_congr rfl this, ih]
    push_cast
    ring

-- One segment of switch rounds: `d ℓ - d (d + 1) / 2 ≤ ℓ (ℓ - 1) / 2` for natural `ℓ` and `d`.
private lemma segment_bound (ℓ d : ℕ) :
    (d : ℝ) * ℓ - d * (d + 1) / 2 ≤ ℓ * (ℓ - 1) / 2 := by
  rcases le_or_gt ℓ d with h | h
  · have h' : (ℓ : ℝ) ≤ d := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : (0 : ℝ) ≤ d + 1 - ℓ)]
  · have h' : (d : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ - d) (sub_nonneg.2 h')]

-- Summed over the switch rounds `s = 0, …, T`, `j` plus the mistakes of any learner is at least
-- `c (T + 1) - d (d + 1) (d + 2) / 6`, where `d = c - j` (and `0` when `c ≤ j`).
private lemma sum_mistakes_ge (c T : ℕ) : ∀ (j : ℕ) (L : List (Option Bool) → Bool),
    (c : ℝ) * (T + 1) - ((c - j : ℕ) : ℝ) * ((c - j : ℕ) + 1) * ((c - j : ℕ) + 2) / 6 ≤
      ∑ s ∈ range (T + 1), ((j : ℝ) + mistakes L (fun t => decide (s ≤ t)) T) := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro j L
  by_cases hex : ∃ t, t < T ∧ L (List.replicate t none) = true
  · have ha := Nat.find_spec hex
    set a := Nat.find hex with hadef
    have hno : ∀ t < a, L (List.replicate t none) = false := fun t ht => by
      have := Nat.find_min hex ht
      simpa [show t < T by omega] using this
    obtain ⟨h1, h2⟩ := first_yes L T a ha.1 hno ha.2
    set L' := fun h => L (List.replicate a none ++ [some false] ++ h) with hL'
    rw [show T + 1 = (a + 1) + (T - (a + 1) + 1) by omega, sum_range_add]
    -- the switch rounds up to the first yes
    have hfirst : ((a + 1 : ℕ) : ℝ) * j + a * (a + 1) / 2 ≤
        ∑ s ∈ range (a + 1), ((j : ℝ) + mistakes L (fun t => decide (s ≤ t)) T) := by
      calc ((a + 1 : ℕ) : ℝ) * j + a * (a + 1) / 2
          = ∑ s ∈ range (a + 1), ((j : ℝ) + ((a - s : ℕ) : ℝ)) := by
            rw [sum_add_distrib, sum_range_sub]; simp
        _ ≤ _ := sum_le_sum fun s hs => by
            have := h1 s (Nat.lt_succ_iff.1 (mem_range.1 hs))
            have : ((a - s : ℕ) : ℝ) ≤ mistakes L (fun t => decide (s ≤ t)) T := by
              exact_mod_cast this
            linarith
    -- the later switch rounds: the game of the later rounds, with one more mistake
    have hlater : ∑ s ∈ range (T - (a + 1) + 1),
        ((j : ℝ) + mistakes L (fun t => decide (a + 1 + s ≤ t)) T) =
          ∑ s ∈ range (T - (a + 1) + 1),
            (((j + 1 : ℕ) : ℝ) + mistakes L' (fun t => decide (s ≤ t)) (T - (a + 1))) := by
      refine sum_congr rfl fun s hs => ?_
      rw [h2 s (Nat.lt_succ_iff.1 (mem_range.1 hs))]
      push_cast
      ring
    have hih := ih (T - (a + 1)) (by omega) (j + 1) L'
    rw [hlater]
    have hcast : ((T - (a + 1) : ℕ) : ℝ) = T - a - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hih
    rcases le_or_gt c j with hcj | hcj
    · rw [show c - j = 0 by omega] at *
      rw [show c - (j + 1) = 0 by omega] at hih
      have : (c : ℝ) ≤ j := by exact_mod_cast hcj
      push_cast at hfirst hih ⊢
      nlinarith
    · obtain ⟨d, hd⟩ : ∃ d, c = j + (d + 1) := ⟨c - j - 1, by omega⟩
      rw [show c - j = d + 1 by omega]
      rw [show c - (j + 1) = d by omega] at hih
      have hseg := segment_bound (a + 1) (d + 1)
      rw [hd] at hih ⊢
      push_cast at hfirst hih hseg ⊢
      nlinarith
  · push Not at hex
    have hm : ∀ s ∈ range (T + 1), mistakes L (fun t => decide (s ≤ t)) T = T - s :=
      fun s _ => mistakes_of_no L T s fun t ht => by simpa using hex t ht
    rw [sum_congr rfl fun s hs => by rw [hm s hs], sum_add_distrib, sum_range_sub]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    rcases le_or_gt c j with hcj | hcj
    · rw [show c - j = 0 by omega]
      have : (c : ℝ) ≤ j := by exact_mod_cast hcj
      push_cast
      nlinarith
    · obtain ⟨d, hd⟩ : ∃ d, c = j + (d + 1) := ⟨c - j - 1, by omega⟩
      rw [show c - j = d + 1 by omega]
      have hseg := segment_bound (T + 1) (d + 1)
      rw [hd]
      push_cast at hseg ⊢
      have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
      nlinarith [mul_nonneg (mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ d + 1))
        (by linarith : (0 : ℝ) ≤ d + 2)]

-- The closed forms: with `c = ⌊√(2T)⌋`, the averaging bound is at least `√(T/2) - 3/4` and at
-- least `(2/3)√(2T) - 2`.
private lemma closed_forms (T : ℕ) :
    max (√(T / 2) - 3 / 4) (2 / 3 * √(2 * T) - 2) ≤
      (Nat.sqrt (2 * T) : ℝ) - Nat.sqrt (2 * T) * (Nat.sqrt (2 * T) + 1) *
        (Nat.sqrt (2 * T) + 2) / (6 * (T + 1)) := by
  set c := Nat.sqrt (2 * T)
  set x := √(2 * (T : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x ^ 2 = 2 * T := Real.sq_sqrt (by positivity)
  have hc0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have hcx : (c : ℝ) ≤ x := by
    rw [hx]
    refine Real.le_sqrt_of_sq_le ?_
    have := Nat.sqrt_le' (2 * T)
    exact_mod_cast this
  have hxc : x < c + 1 := by
    rw [hx]
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    have := Nat.lt_succ_sqrt' (2 * T)
    exact_mod_cast this
  have hhalf : √((T : ℝ) / 2) = x / 2 := by
    rw [hx, show (2 : ℝ) * T = (T / 2) * 2 ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [hhalf]
  have hden : (0 : ℝ) < 6 * (T + 1) := by positivity
  have h6 : (6 : ℝ) * (T + 1) = 3 * x ^ 2 + 6 := by rw [hxx]; ring
  set t := x - c with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hxt : x = c + t := by ring
  have key : ∀ a : ℝ, (c : ℝ) * (c + 1) * (c + 2) ≤ (c - a) * (3 * x ^ 2 + 6) →
      a ≤ c - c * (c + 1) * (c + 2) / (6 * (T + 1)) := by
    intro a ha
    rw [h6, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith
  refine max_le (key _ ?_) (key _ ?_) <;> rw [hxt]
  · nlinarith [mul_nonneg hc0 ht0, mul_nonneg (mul_nonneg hc0 hc0) ht0,
      mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg hc0 ht0) (sub_nonneg.2 ht1),
      mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1), sq_nonneg ((c : ℝ) - 3 / 4),
      mul_nonneg hc0 (sq_nonneg ((c : ℝ) - 3 / 4))]
  · nlinarith [mul_nonneg hc0 ht0, mul_nonneg (mul_nonneg hc0 hc0) ht0,
      mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg hc0 ht0) (sub_nonneg.2 ht1),
      mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1), sq_nonneg ((c : ℝ) - 3 / 4),
      mul_nonneg hc0 (sq_nonneg ((c : ℝ) - 3 / 4))]

/-- **When the labels of $T$ rounds switch from $0$ to $1$ at an unknown round and are seen only
after a yes, the least number of mistakes that a deterministic learner can guarantee is the largest
$k$ with $k(k + 1)/2 \le T$.** Consider $T$ rounds $t = 0, \dots, T - 1$. In each round a learner
answers yes or no and the round has a label $0$ or $1$; a mistake is a yes on a label $0$ or a no on
a label $1$. The learner sees the label of a round only when it answered yes there. The labels are
$0$ up to a switch round $s \in \{0, \dots, T\}$ and $1$ from round $s$ on, so that every label is
$0$ for $s = T$. A deterministic learner chooses each answer from the feedback of the earlier
rounds: nothing after a no, the label after a yes. Let $k \ge 0$ be an integer.

1. If $2T \le k(k + 3)$, the staged taster with $k$ makes at most $k$ mistakes for every switch
   round $s \le T$. Until it sees a label $1$, this learner answers yes in round $k$, then after
   gaps $k, k - 1, \dots, 2$, and in every round after these; after a label $1$ it answers yes.
2. Some deterministic learner makes at most $k$ mistakes for every switch round $s \le T$ if and
   only if $2T \le k(k + 3)$.
3. For every deterministic learner some switch round $s \le T$ causes at least $k$ mistakes if and
   only if $k(k + 1) \le 2T$.

Source: in substance, the problem and a bound of this order are in D. P. Helmbold, N. Littlestone
and P. M. Long, *Apple tasting*, Information and Computation 161 (2000), 85–139. Derived here: the
exact value and the staged taster, with their proofs. -/
theorem deterministic_value (T k : ℕ) :
    (2 * T ≤ k * (k + 3) →
      ∀ s ≤ T, mistakes (stagedTaster k) (fun t => decide (s ≤ t)) T ≤ k) ∧
    ((∃ L : List (Option Bool) → Bool, ∀ s ≤ T, mistakes L (fun t => decide (s ≤ t)) T ≤ k) ↔
      2 * T ≤ k * (k + 3)) ∧
    ((∀ L : List (Option Bool) → Bool, ∃ s ≤ T, k ≤ mistakes L (fun t => decide (s ≤ t)) T) ↔
      k * (k + 1) ≤ 2 * T) := by
  refine ⟨stagedTaster_mistakes_le k T, ⟨fun ⟨L, hL⟩ => two_mul_le_of_mistakes_le k T L hL,
    fun h => ⟨_, stagedTaster_mistakes_le k T h⟩⟩, ⟨fun h => ?_, fun h L => ?_⟩⟩
  · rcases k with _ | j
    · simp
    by_contra hlt
    have e : (j + 1) * (j + 1 + 1) = j * (j + 3) + 2 := by ring
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self j
    have e' : j * (j + 3) = q + q + 2 * j := by rw [← hq]; ring
    obtain ⟨s, hs, hm⟩ := h (stagedTaster j)
    have := stagedTaster_mistakes_le j T (by omega) s hs
    omega
  · rcases k with _ | j
    · exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
    by_contra hall
    push Not at hall
    have := two_mul_le_of_mistakes_le j T L fun s hs => by
      have := hall s hs
      omega
    have e : (j + 1) * (j + 1 + 1) = j * (j + 3) + 2 := by ring
    omega

/-- **When the labels of $T$ rounds switch from $0$ to $1$ at an unknown round and are seen only
after a yes, every random learner whose number of mistakes for each switch round is measurable makes
in expectation at least $\sqrt{T/2} - 3/4$ and at least $\frac{2}{3}\sqrt{2T} - 2$ mistakes for some
switch round.** Consider $T$ rounds $t = 0, \dots, T - 1$. In each round a learner answers yes or no
and the round has a label $0$ or $1$; a mistake is a yes on a label $0$ or a no on a label $1$. The
learner sees the label of a round only when it answered yes there. The labels are $0$ up to a switch
round $s \in \{0, \dots, T\}$ and $1$ from round $s$ on, so that every label is $0$ for $s = T$. A
random learner draws a deterministic learner $L_\omega$ from a probability law $\mu$ before the
first round, a deterministic learner choosing each answer from the feedback of the earlier rounds:
nothing after a no, the label after a yes. Let $M_s(\omega)$ be the number of mistakes of $L_\omega$
for the switch round $s$, and assume that $\omega \mapsto M_s(\omega)$ is measurable for every $s$.
Then

1. for every integer $c \ge 0$,
   $\frac{1}{T + 1} \sum_{s=0}^{T} \mathbb{E}\, M_s \ge c - \frac{c(c + 1)(c + 2)}{6(T + 1)}$;
2. some switch round $s \le T$ has $\mathbb{E}\, M_s \ge \sqrt{T/2} - 3/4$ and
   $\mathbb{E}\, M_s \ge \frac{2}{3}\sqrt{2T} - 2$.

Source: in substance, the problem and a bound of this order are in D. P. Helmbold, N. Littlestone
and P. M. Long, *Apple tasting*, Information and Computation 161 (2000), 85–139. Derived here: the
constants, with the proof. -/
theorem random_mistakes_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L : Ω → List (Option Bool) → Bool) (T : ℕ)
    (hL : ∀ s, Measurable fun ω => mistakes (L ω) (fun t => decide (s ≤ t)) T) :
    (∀ c : ℕ, (c : ℝ) - c * (c + 1) * (c + 2) / (6 * (T + 1)) ≤
      (∑ s ∈ Finset.range (T + 1),
        ∫ ω, (mistakes (L ω) (fun t => decide (s ≤ t)) T : ℝ) ∂μ) / (T + 1)) ∧
    ∃ s ≤ T, √(T / 2) - 3 / 4 ≤ ∫ ω, (mistakes (L ω) (fun t => decide (s ≤ t)) T : ℝ) ∂μ ∧
      2 / 3 * √(2 * T) - 2 ≤ ∫ ω, (mistakes (L ω) (fun t => decide (s ≤ t)) T : ℝ) ∂μ := by
  -- each number of mistakes is an integrable random variable
  have hint : ∀ s, Integrable (fun ω => (mistakes (L ω) (fun t => decide (s ≤ t)) T : ℝ)) μ :=
    fun s => by
      refine Integrable.of_bound (C := T) ((measurable_from_top.comp (hL s)).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have : mistakes (L ω) (fun t => decide (s ≤ t)) T ≤ T := by
        unfold mistakes
        calc _ ≤ ∑ _t ∈ range T, 1 := sum_le_sum fun t _ => by split_ifs <;> omega
          _ = T := by simp
      simp only [Real.norm_natCast]
      exact_mod_cast this
  -- the average over the switch rounds, for every integer `c`
  have havg : ∀ c : ℕ, (c : ℝ) * (T + 1) - c * (c + 1) * (c + 2) / 6 ≤
      ∑ s ∈ range (T + 1), ∫ ω, (mistakes (L ω) (fun t => decide (s ≤ t)) T : ℝ) ∂μ := by
    intro c
    rw [← integral_finsetSum _ fun s _ => hint s]
    calc (c : ℝ) * (T + 1) - c * (c + 1) * (c + 2) / 6
        = ∫ _ω, ((c : ℝ) * (T + 1) - c * (c + 1) * (c + 2) / 6) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_finsetSum _ fun s _ => hint s)
          fun ω => by
            have := sum_mistakes_ge c T 0 (L ω)
            simpa using this
  have hT : (0 : ℝ) < T + 1 := by positivity
  refine ⟨fun c => ?_, ?_⟩
  · rw [le_div_iff₀ hT]
    have := havg c
    have e : ((c : ℝ) - c * (c + 1) * (c + 2) / (6 * (T + 1))) * (T + 1) =
        c * (T + 1) - c * (c + 1) * (c + 2) / 6 := by field_simp
    linarith
  · set b := max (√(T / 2) - 3 / 4) (2 / 3 * √(2 * T) - 2)
    have hb := closed_forms T
    have hsum : ∑ _s ∈ range (T + 1), b ≤
        ∑ s ∈ range (T + 1), ∫ ω, (mistakes (L ω) (fun t => decide (s ≤ t)) T : ℝ) ∂μ := by
      have := havg (Nat.sqrt (2 * T))
      rw [sum_const, card_range, nsmul_eq_mul]
      have e : ((Nat.sqrt (2 * T) : ℝ) - Nat.sqrt (2 * T) * (Nat.sqrt (2 * T) + 1) *
          (Nat.sqrt (2 * T) + 2) / (6 * (T + 1))) * (T + 1) =
          Nat.sqrt (2 * T) * (T + 1) - Nat.sqrt (2 * T) * (Nat.sqrt (2 * T) + 1) *
            (Nat.sqrt (2 * T) + 2) / 6 := by field_simp
      push_cast
      nlinarith
    obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le nonempty_range_add_one hsum
    exact ⟨s, Nat.lt_succ_iff.1 (mem_range.1 hs), (le_max_left _ _).trans hle,
      (le_max_right _ _).trans hle⟩

end Cslib.MachineLearning.AppleTasting
