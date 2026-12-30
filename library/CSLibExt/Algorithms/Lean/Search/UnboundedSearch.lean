/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.PSeries
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unbounded search by doubling, by doubling the doubling, and a lower bound

A number $n \ge 1$ is hidden, with no known upper bound, and a strategy finds it by yes/no
questions, each depending on the earlier answers. With questions of the form "is $n < x$?",
doubling then bisection asks $n < 2^1, n < 2^2, \dots$ until the first yes and then bisects; it
finds $n$ after exactly $2\lfloor \log_2 n \rfloor + 1$ questions. Doubling the doubling first
finds $\lfloor \log_2 n \rfloor + 1$ in the same way and then bisects; it finds $n$ after exactly
$\lfloor \log_2 n \rfloor + 2\lfloor \log_2(\lfloor \log_2 n \rfloor + 1) \rfloor + 1$ questions.
For every strategy of yes/no questions that finds every $n \ge 1$, with $c(n)$ questions, the sums
$\sum_{1 \le n \le N} 2^{-c(n)}$ are at most $1$, and no constant $C$ satisfies
$c(n) \le \lfloor \log_2 n \rfloor + C$ for every $n \ge 1$.

* `Step`, `Strategy`, `history`, `FindsWith`: a step (stop with a guess, or ask a question about
  the hidden number), a strategy (the next step after the answers so far), the answers after $k$
  steps, and finding $n$ with exactly $c$ questions.
* `bisectLow`, `bisectNext`, `doublingNext`: the interval left by bisection answers, the next step
  of bisection, and the next step of doubling then bisection.
* `doublingSearch`, `doublingSearch2`: doubling then bisection, and doubling the doubling.
* `findsWith_doublingSearch`: for every $n \ge 1$, doubling then bisection finds $n$ with exactly
  $2\lfloor \log_2 n \rfloor + 1$ questions of the form "is $n < x$?".
* `findsWith_doublingSearch2`: for every $n \ge 1$, doubling the doubling finds $n$ with exactly
  $\lfloor \log_2 n \rfloor + 2\lfloor \log_2(\lfloor \log_2 n \rfloor + 1) \rfloor + 1$ questions
  of the form "is $n < x$?".
* `doublingSearch_questions`: both strategies ask only questions of the form "is $n < x$?".
* `sum_le_one_and_not_le_log`: for every strategy of yes/no questions that finds every $n \ge 1$
  with $c(n)$ questions, $\sum_{1 \le n \le N} 2^{-c(n)} \le 1$ for every $N$, and no constant $C$
  satisfies $c(n) \le \lfloor \log_2 n \rfloor + C$ for every $n \ge 1$.

**Reading.** Above $\lfloor \log_2 n \rfloor$, doubling then bisection asks
$\lfloor \log_2 n \rfloor + 1$ more questions and doubling the doubling
$2\lfloor \log_2(\lfloor \log_2 n \rfloor + 1) \rfloor + 1$ more; by the last theorem, no strategy
of yes/no questions keeps this excess below a constant for every $n \ge 1$. For $n = 10^6$,
doubling then bisection takes $39$ questions and doubling the doubling $28$ (tests).

## References

* J. L. Bentley and A. C. Yao, *An almost optimal algorithm for unbounded searching*, Information
  Processing Letters 5 (1976).
* P. Elias, *Universal codeword sets and representations of the integers*, IEEE Transactions on
  Information Theory 21 (1975).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Search.UnboundedSearch

/-- **One step of a strategy.** Either stop with a guess of the hidden number, or ask a yes/no
question about it, given as a function from the numbers to the answers.

Source: introduced here, as notation. -/
inductive Step
  /-- Stop with a guess. -/
  | stop (guess : ℕ)
  /-- Ask a yes/no question about the hidden number. -/
  | ask (question : ℕ → Bool)

/-- **A strategy of yes/no questions.** A strategy gives its next step from the answers received so
far, the first answer first.

Source: introduced here, as notation. -/
abbrev Strategy := List Bool → Step

/-- **The answers after $k$ steps.** For a strategy $\sigma$ and a hidden number $n$, the answers
received after $k$ steps: none for $k = 0$; after a step that asks a question $q$, the earlier
answers followed by $q(n)$; at a stop the answers stay as they are.

Source: introduced here, as notation. -/
def history (σ : Strategy) (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => match σ (history σ n k) with
    | .stop _ => history σ n k
    | .ask q => history σ n k ++ [q n]

/-- **Finding $n$ with exactly $c$ questions: after exactly $c$ answers the strategy stops with the
guess $n$.** A strategy $\sigma$ finds the hidden number $n$ with exactly $c$ questions when the
answers after $c$ steps are $c$ answers and the strategy then stops with the guess $n$.

Source: introduced here, as notation. -/
def FindsWith (σ : Strategy) (n c : ℕ) : Prop :=
  (history σ n c).length = c ∧ σ (history σ n c) = .stop n

/-! ### Bisection -/

/-- **The lower end after bisection answers.** For the interval $[lo, lo + 2^m)$ and answers $b$,
the first answer first, where a yes means "below the middle": the lower end of the interval left
after the answers, each answer halving the interval; with no answer, $lo$.

Source: introduced here, as notation. -/
def bisectLow : ℕ → ℕ → List Bool → ℕ
  | lo, _, [] => lo
  | lo, m, a :: b => bisectLow (if a then lo else lo + 2 ^ (m - 1)) (m - 1) b

/-- **The next step of bisection.** For the interval $[lo, lo + 2^m)$ and answers $b$: when $b$ has
at least $m$ answers, the guess, the lower end left (as a right value); otherwise the question
whether the number lies below $x$, with $x$ the middle of the interval left (as a left value).

Source: introduced here, as notation. -/
def bisectNext (lo m : ℕ) (b : List Bool) : ℕ ⊕ ℕ :=
  if m ≤ b.length then .inr (bisectLow lo m b)
  else .inl (bisectLow lo m b + 2 ^ (m - 1 - b.length))

-- The answers of bisection on `[lo, lo + 2 ^ m)` for the target `t`.
private def bisectAnswers : ℕ → ℕ → ℕ → List Bool
  | _, 0, _ => []
  | lo, m + 1, t =>
    if t < lo + 2 ^ m then true :: bisectAnswers lo m t else false :: bisectAnswers (lo + 2 ^ m) m t

-- Bisection on `[lo, lo + 2 ^ m)` gives `m` answers.
private theorem length_bisectAnswers : ∀ (lo m t : ℕ), (bisectAnswers lo m t).length = m
  | _, 0, _ => rfl
  | lo, m + 1, t => by
    unfold bisectAnswers
    split_ifs <;> simp [length_bisectAnswers]

-- Bisection returns the target and asks, at each step, a question whose answer is the next
-- answer of the list.
private theorem bisect_spec : ∀ (m lo t : ℕ), lo ≤ t → t < lo + 2 ^ m →
    bisectLow lo m (bisectAnswers lo m t) = t ∧
      ∀ k < m, bisectNext lo m ((bisectAnswers lo m t).take k) =
        .inl (bisectLow lo m ((bisectAnswers lo m t).take k) + 2 ^ (m - 1 - k)) ∧
        (bisectAnswers lo m t)[k]? =
          some (decide (t < bisectLow lo m ((bisectAnswers lo m t).take k) + 2 ^ (m - 1 - k)))
  | 0, lo, t, h1, h2 => by
    refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    simp only [pow_zero] at h2
    simp only [bisectAnswers, bisectLow]
    omega
  | m + 1, lo, t, h1, h2 => by
    by_cases ht : t < lo + 2 ^ m
    · have ih := bisect_spec m lo t h1 ht
      have hA : bisectAnswers lo (m + 1) t = true :: bisectAnswers lo m t := by
        simp [bisectAnswers, ht]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [hA, bisectLow]
        simpa using ih.1
      · rw [hA]
        cases k with
        | zero =>
          refine ⟨by simp [bisectNext, bisectLow], ?_⟩
          simp [bisectLow, ht]
        | succ k =>
          obtain ⟨h3, h4⟩ := ih.2 k (by omega)
          have hlen : ((bisectAnswers lo m t).take k).length = k := by
            simp [length_bisectAnswers]; omega
          refine ⟨?_, ?_⟩
          · simp only [List.take_succ_cons, bisectNext, List.length_cons, hlen, bisectLow,
              ↓reduceIte, Nat.add_sub_cancel]
            rw [ite_eq_right (by omega)]
          · simp only [List.take_succ_cons, bisectLow, ↓reduceIte, Nat.add_sub_cancel,
              List.getElem?_cons_succ]
            rw [show m - (k + 1) = m - 1 - k by omega]
            exact h4
    · push Not at ht
      have ih := bisect_spec m (lo + 2 ^ m) t ht (by rw [pow_succ] at h2; omega)
      have hA : bisectAnswers lo (m + 1) t = false :: bisectAnswers (lo + 2 ^ m) m t := by
        simp [bisectAnswers, not_lt.2 ht]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [hA, bisectLow]
        simpa using ih.1
      · rw [hA]
        cases k with
        | zero =>
          refine ⟨by simp [bisectNext, bisectLow], ?_⟩
          simp only [List.getElem?_cons_zero, List.take_zero, bisectLow, Nat.add_sub_cancel,
            Nat.sub_zero, Option.some.injEq]
          exact (decide_eq_false (by omega)).symm
        | succ k =>
          obtain ⟨h3, h4⟩ := ih.2 k (by omega)
          have hlen : ((bisectAnswers (lo + 2 ^ m) m t).take k).length = k := by
            simp [length_bisectAnswers]; omega
          refine ⟨?_, ?_⟩
          · simp only [List.take_succ_cons, bisectNext, List.length_cons, hlen, bisectLow,
              Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
            rw [ite_eq_right (by omega)]
          · simp only [List.take_succ_cons, bisectLow, Bool.false_eq_true, ↓reduceIte,
              Nat.add_sub_cancel, List.getElem?_cons_succ]
            rw [show m - (k + 1) = m - 1 - k by omega]
            exact h4

-- At the end of the answers, bisection stops with the target.
private theorem bisectNext_answers {m lo t : ℕ} (h1 : lo ≤ t) (h2 : t < lo + 2 ^ m) :
    bisectNext lo m (bisectAnswers lo m t) = .inr t := by
  simp only [bisectNext, length_bisectAnswers, le_refl, ↓reduceIte]
  rw [(bisect_spec m lo t h1 h2).1]

/-! ### Doubling then bisection -/

/-- **The next step of doubling then bisection.** For answers $h$ with $i$ answers and no yes, the
question whether the number lies below $2^{i+1}$ (as a left value); after the first yes, at position
$j$, the next step of bisection on $[2^j, 2^{j+1})$ with the later answers.

Source: introduced here, as notation. -/
def doublingNext (h : List Bool) : ℕ ⊕ ℕ :=
  if h.idxOf true = h.length then .inl (2 ^ (h.idxOf true + 1))
  else bisectNext (2 ^ h.idxOf true) (h.idxOf true) (h.drop (h.idxOf true + 1))

/-- **Doubling then bisection.** After the answers so far, the strategy asks "is $n < 2^{i+1}$?"
while the $i$ answers so far are all no; after the first yes, to "is $n < 2^{j+1}$?", it bisects the
interval $[2^j, 2^{j+1})$, asking whether $n$ lies below the middle until one number is left, and
stops with it. Every question has the form "is $n < x$?".

Source: in substance, the doubling search of J. L. Bentley and A. C. Yao, *An almost optimal
algorithm for unbounded searching*, Information Processing Letters 5 (1976); written here as a
strategy. -/
def doublingSearch : Strategy := fun h =>
  (doublingNext h).elim (fun x => .ask fun n => decide (n < x)) .stop

-- The answers of doubling then bisection for `v`: `j` noes, a yes, and the answers of bisection
-- on `[2 ^ j, 2 ^ (j + 1))`, with `j = ⌊log₂ v⌋`.
private def doublingAnswers (v : ℕ) : List Bool :=
  List.replicate (Nat.log 2 v) false ++ true :: bisectAnswers (2 ^ Nat.log 2 v) (Nat.log 2 v) v

-- Doubling then bisection gives `2 ⌊log₂ v⌋ + 1` answers.
private theorem length_doublingAnswers (v : ℕ) :
    (doublingAnswers v).length = 2 * Nat.log 2 v + 1 := by
  simp [doublingAnswers, length_bisectAnswers]
  ring

-- Small list lemmas: the first yes after `k` noes, and the answers after it.
private theorem idxOf_replicate (k : ℕ) : (List.replicate k false).idxOf true = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ]

private theorem idxOf_replicate_append (k : ℕ) (l : List Bool) :
    (List.replicate k false ++ true :: l).idxOf true = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.idxOf_cons_ne _ (by decide : false ≠ true), ih]

private theorem drop_replicate_append (k : ℕ) (l : List Bool) :
    (List.replicate k false ++ true :: l).drop (k + 1) = l := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

-- Each prefix of the answers of `v`: a question "below `x`?", with `x ≥ 1`, whose answer is the
-- next answer, and the guess `v` at the end; the shape of the prefixes, for doubling the doubling.
private theorem doubling_spec {v : ℕ} (hv : 1 ≤ v) :
    (∀ k < 2 * Nat.log 2 v + 1, ∃ x, 1 ≤ x ∧
      doublingNext ((doublingAnswers v).take k) = .inl x ∧
        (doublingAnswers v)[k]? = some (decide (v < x)) ∧
        ((((doublingAnswers v).take k).idxOf true = ((doublingAnswers v).take k).length) ∨
          ((doublingAnswers v).take k).length < 2 * ((doublingAnswers v).take k).idxOf true + 1)) ∧
      doublingNext (doublingAnswers v) = .inr v ∧
        (doublingAnswers v).idxOf true = Nat.log 2 v := by
  set j := Nat.log 2 v with hj
  have hlo : 2 ^ j ≤ v := Nat.pow_log_le_self 2 (by omega)
  have hhi : v < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  have hhi' : v < 2 ^ j + 2 ^ j := by rw [pow_succ] at hhi; omega
  have hidx : (doublingAnswers v).idxOf true = j := idxOf_replicate_append j _
  have hB := bisect_spec j (2 ^ j) v hlo hhi'
  refine ⟨fun k hk => ?_, ?_, hidx⟩
  · by_cases hkj : k ≤ j
    · have htake : (doublingAnswers v).take k = List.replicate k false := by
        simp only [doublingAnswers]
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate, min_eq_left hkj]
      refine ⟨2 ^ (k + 1), Nat.one_le_two_pow, ?_, ?_, ?_⟩
      · rw [htake, doublingNext, idxOf_replicate, List.length_replicate]
        simp
      · simp only [doublingAnswers]
        rcases hkj.lt_or_eq with hlt | heq
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
            ite_eq_left hlt]
          congr 1
          exact (decide_eq_false (by
            have : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)).symm
        · rw [heq, List.getElem?_append_right (by simp; omega), List.length_replicate,
            show j - Nat.log 2 v = 0 by omega, List.getElem?_cons_zero]
          exact congrArg some (decide_eq_true hhi).symm
      · left
        rw [htake, idxOf_replicate, List.length_replicate]
    · push Not at hkj
      set r := k - (j + 1) with hr
      have hr' : r < j := by omega
      have htake : (doublingAnswers v).take k =
          List.replicate j false ++ true :: (bisectAnswers (2 ^ j) j v).take r := by
        simp only [doublingAnswers]
        rw [List.take_append, List.take_replicate, min_eq_right (by omega), List.length_replicate,
          show k - j = r + 1 by omega, List.take_succ_cons]
      obtain ⟨h3, h4⟩ := hB.2 r hr'
      refine ⟨bisectLow (2 ^ j) j ((bisectAnswers (2 ^ j) j v).take r) + 2 ^ (j - 1 - r), ?_, ?_,
        ?_, ?_⟩
      · have := Nat.one_le_two_pow (n := j - 1 - r)
        omega
      · rw [htake, doublingNext, idxOf_replicate_append, ite_eq_right (by simp),
          drop_replicate_append]
        exact h3
      · rw [← h4]
        simp only [doublingAnswers]
        rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          show k - j = r + 1 by omega, List.getElem?_cons_succ]
      · right
        rw [htake, idxOf_replicate_append]
        simp [length_bisectAnswers]
        omega
  · rw [doublingNext, hidx, ite_eq_right (by rw [length_doublingAnswers]; omega)]
    simp only [doublingAnswers]
    rw [drop_replicate_append]
    exact bisectNext_answers hlo hhi'

-- A strategy finds `n` with exactly `c` questions when it asks, at each prefix of a list of `c`
-- answers, a question whose answer on `n` is the next answer, and stops with `n` at the end.
private theorem findsWith_of_answers {σ : Strategy} {n : ℕ} (A : List Bool)
    (hask : ∀ k < A.length, ∃ q : ℕ → Bool, σ (A.take k) = .ask q ∧ A[k]? = some (q n))
    (hstop : σ A = .stop n) : FindsWith σ n A.length := by
  have hhist : ∀ k ≤ A.length, history σ n k = A.take k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨q, hq, hqn⟩ := hask k (by omega)
      rw [history, ih (by omega), hq]
      simp only
      rw [List.take_add_one, hqn]
      rfl
  refine ⟨?_, ?_⟩
  · rw [hhist _ le_rfl, List.take_length]
  · rw [hhist _ le_rfl, List.take_length, hstop]

/-- **For every $n \ge 1$, doubling then bisection finds $n$ with exactly
$2\lfloor \log_2 n \rfloor + 1$ questions of the form "is $n < x$?".** Let $n \ge 1$. The strategy
that asks "is $n < 2^1$?", "is $n < 2^2$?", … until the first yes and then bisects stops with the
guess $n$ after exactly $2\lfloor \log_2 n \rfloor + 1$ answers: $\lfloor \log_2 n \rfloor + 1$ in
the doubling and $\lfloor \log_2 n \rfloor$ in the bisection.

Source: in substance, J. L. Bentley and A. C. Yao, *An almost optimal algorithm for unbounded
searching*, Information Processing Letters 5 (1976); the count is the length of the codeword
$\gamma(n)$ of P. Elias, *Universal codeword sets and representations of the integers*, IEEE
Transactions on Information Theory 21 (1975). Derived here: this statement. -/
theorem findsWith_doublingSearch {n : ℕ} (hn : 1 ≤ n) :
    FindsWith doublingSearch n (2 * Nat.log 2 n + 1) := by
  obtain ⟨hask, hstop, -⟩ := doubling_spec hn
  rw [← length_doublingAnswers]
  refine findsWith_of_answers _ (fun k hk => ?_) ?_
  · obtain ⟨x, -, hx, hxa, -⟩ := hask k (by rw [length_doublingAnswers] at hk; exact hk)
    exact ⟨fun m => decide (m < x), by simp [doublingSearch, hx], hxa⟩
  · simp [doublingSearch, hstop]

/-! ### Doubling the doubling -/

/-- **Doubling the doubling.** The strategy first finds $J = \lfloor \log_2 n \rfloor + 1$ by
doubling then bisection, asking "is $J < y$?" in the form "is $n < 2^{y-1}$?"; then it bisects the
interval $[2^{J-1}, 2^J)$, asking whether $n$ lies below the middle until one number is left, and
stops with it. Every question has the form "is $n < x$?".

Source: in substance, the second algorithm of J. L. Bentley and A. C. Yao, *An almost optimal
algorithm for unbounded searching*, Information Processing Letters 5 (1976); written here as a
strategy. -/
def doublingSearch2 : Strategy := fun h =>
  if h.idxOf true = h.length ∨ h.length < 2 * h.idxOf true + 1 then
    (doublingNext h).elim (fun x => .ask fun n => decide (n < 2 ^ (x - 1))) fun _ => .stop 0
  else
    match doublingNext (h.take (2 * h.idxOf true + 1)) with
    | .inr J => (bisectNext (2 ^ (J - 1)) (J - 1) (h.drop (2 * h.idxOf true + 1))).elim
        (fun x => .ask fun n => decide (n < x)) .stop
    | .inl _ => .stop 0

-- For `n ≥ 1` and `x ≥ 1`, the question "is `⌊log₂ n⌋ + 1 < x`?" is "is `n < 2 ^ (x - 1)`?".
private theorem log_add_one_lt_iff {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) :
    Nat.log 2 n + 1 < x ↔ n < 2 ^ (x - 1) := by
  rw [show Nat.log 2 n + 1 < x ↔ Nat.log 2 n < x - 1 by omega]
  exact Nat.log_lt_iff_lt_pow (by norm_num) (by omega)

/-- **For every $n \ge 1$, doubling the doubling finds $n$ with exactly
$\lfloor \log_2 n \rfloor + 2\lfloor \log_2(\lfloor \log_2 n \rfloor + 1) \rfloor + 1$ questions of
the form "is $n < x$?".** Let $n \ge 1$ and $J = \lfloor \log_2 n \rfloor + 1$. The strategy that
finds $J$ by doubling then bisection and then bisects $[2^{J-1}, 2^J)$ stops with the guess $n$
after exactly $2\lfloor \log_2 J \rfloor + 1$ answers for $J$ and $\lfloor \log_2 n \rfloor$ answers
for $n$.

Source: in substance, J. L. Bentley and A. C. Yao, *An almost optimal algorithm for unbounded
searching*, Information Processing Letters 5 (1976); the count is the length of the codeword
$\delta(n)$ of P. Elias, *Universal codeword sets and representations of the integers*, IEEE
Transactions on Information Theory 21 (1975). Derived here: this statement. -/
theorem findsWith_doublingSearch2 {n : ℕ} (hn : 1 ≤ n) :
    FindsWith doublingSearch2 n (Nat.log 2 n + 2 * Nat.log 2 (Nat.log 2 n + 1) + 1) := by
  set J := Nat.log 2 n + 1 with hJ
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨hask, hstop, hidx⟩ := doubling_spec hJ1
  have hlo : 2 ^ (J - 1) ≤ n := by
    rw [hJ, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (J - 1) + 2 ^ (J - 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ] at this
    rw [hJ, Nat.add_sub_cancel]
    omega
  set A := doublingAnswers J
  set B := bisectAnswers (2 ^ (J - 1)) (J - 1) n
  have hB := bisect_spec (J - 1) (2 ^ (J - 1)) n hlo hhi
  have hlenA : A.length = 2 * Nat.log 2 J + 1 := length_doublingAnswers J
  have hlenB : B.length = J - 1 := length_bisectAnswers _ _ _
  have hcount : Nat.log 2 n + 2 * Nat.log 2 (Nat.log 2 n + 1) + 1 = (A ++ B).length := by
    rw [List.length_append, hlenA, hlenB, hJ]
    omega
  rw [hcount]
  -- the prefixes that end in the second phase
  have hidxAB : ∀ r, (A ++ B.take r).idxOf true = Nat.log 2 J := by
    intro r
    simp only [A, doublingAnswers]
    rw [List.append_assoc, List.cons_append]
    exact idxOf_replicate_append _ _
  have hphase2 : ∀ r, ¬ ((A ++ B.take r).idxOf true = (A ++ B.take r).length ∨
      (A ++ B.take r).length < 2 * (A ++ B.take r).idxOf true + 1) := by
    intro r
    rw [hidxAB, List.length_append, hlenA]
    omega
  have htakeA : ∀ r, (A ++ B.take r).take (2 * (A ++ B.take r).idxOf true + 1) = A := by
    intro r
    rw [hidxAB, ← hlenA, List.take_left]
  have hdropA : ∀ r, (A ++ B.take r).drop (2 * (A ++ B.take r).idxOf true + 1) = B.take r := by
    intro r
    rw [hidxAB, ← hlenA, List.drop_left]
  refine findsWith_of_answers _ (fun k hk => ?_) ?_
  · by_cases hkA : k < A.length
    · obtain ⟨x, hx1, hx, hxa, hshape⟩ := hask k (by rw [← hlenA]; exact hkA)
      have htk : (A ++ B).take k = A.take k := List.take_append_of_le_length hkA.le
      refine ⟨fun m => decide (m < 2 ^ (x - 1)), ?_, ?_⟩
      · simp only [doublingSearch2, htk]
        rw [ite_eq_left hshape, hx]
        rfl
      · rw [List.getElem?_append_left hkA, hxa]
        congr 1
        exact decide_eq_decide.2 (log_add_one_lt_iff hn hx1)
    · push Not at hkA
      set r := k - A.length with hr
      have hr' : r < J - 1 := by rw [List.length_append, hlenB] at hk; omega
      have htk : (A ++ B).take k = A ++ B.take r := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      obtain ⟨h3, h4⟩ := hB.2 r hr'
      refine ⟨fun m => decide (m < bisectLow (2 ^ (J - 1)) (J - 1) (B.take r) +
        2 ^ (J - 1 - 1 - r)), ?_, ?_⟩
      · simp only [doublingSearch2, htk]
        rw [ite_eq_right (hphase2 r), htakeA, hstop, hdropA]
        simp only
        rw [h3]
        rfl
      · rw [List.getElem?_append_right hkA]
        exact h4
  · have hfull : A ++ B = A ++ B.take (J - 1) := by rw [← hlenB, List.take_length]
    rw [hfull]
    simp only [doublingSearch2]
    rw [ite_eq_right (hphase2 _), htakeA, hstop, hdropA]
    simp only
    rw [List.take_of_length_le (le_of_eq hlenB), bisectNext_answers hlo hhi]
    rfl

/-- **Doubling then bisection and doubling the doubling ask only questions of the form "is
$n < x$?".** For every list of answers $h$ and every question $q$: if either strategy asks $q$ after
$h$, then $q$ is the question "is $n < x$?" for some natural number $x$.

Source: derived here. -/
theorem doublingSearch_questions (h : List Bool) (q : ℕ → Bool) :
    (doublingSearch h = .ask q → ∃ x, q = fun n => decide (n < x)) ∧
      (doublingSearch2 h = .ask q → ∃ x, q = fun n => decide (n < x)) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · simp only [doublingSearch] at hq
    rcases hd : doublingNext h with x | g <;> rw [hd] at hq <;> simp at hq
    exact ⟨x, hq.symm⟩
  · simp only [doublingSearch2] at hq
    split_ifs at hq
    · rcases hd : doublingNext h with x | g <;> rw [hd] at hq <;> simp at hq
      exact ⟨2 ^ (x - 1), hq.symm⟩
    · split at hq
      · rcases hd : bisectNext _ _ _ with x | g <;> rw [hd] at hq <;> simp at hq
        exact ⟨x, hq.symm⟩
      · simp at hq

/-! ### The lower bound -/

-- Along a strategy that finds `n` with `c` questions, the answers after `k ≤ c` steps are the
-- first `k` final answers, and the strategy asks a question after each of them for `k < c`.
private theorem history_take {σ : Strategy} {n c : ℕ} (h : FindsWith σ n c) :
    ∀ k ≤ c, history σ n k = (history σ n c).take k ∧
      (k < c → ∃ q, σ (history σ n k) = .ask q) := by
  -- the history grows exactly when a question is asked
  have hgrow : ∀ k, (history σ n (k + 1) = history σ n k ∧
      ∃ g, σ (history σ n k) = .stop g) ∨
      ∃ q, σ (history σ n k) = .ask q ∧ history σ n (k + 1) = history σ n k ++ [q n] := by
    intro k
    rcases hs : σ (history σ n k) with g | q
    · left; exact ⟨by simp [history, hs], g, rfl⟩
    · right; exact ⟨q, rfl, by simp [history, hs]⟩
  have hlen : ∀ k, (history σ n k).length ≤ k := by
    intro k
    induction k with
    | zero => simp [history]
    | succ k ih =>
      rcases hgrow k with ⟨h1, -⟩ | ⟨q, -, h1⟩
      · rw [h1]; omega
      · rw [h1]; simp; omega
  have hpre : ∀ k l, history σ n k <+: history σ n (k + l) := by
    intro k l
    induction l with
    | zero => exact List.prefix_refl _
    | succ l ih =>
      rcases hgrow (k + l) with ⟨h1, -⟩ | ⟨q, -, h1⟩
      · rw [← Nat.add_assoc, h1]; exact ih
      · rw [← Nat.add_assoc, h1]; exact ih.trans (List.prefix_append _ _)
  -- a history of length `k + 1` after `k + 1` steps comes from a question after `k` steps
  have hback : ∀ k, (history σ n (k + 1)).length = k + 1 →
      (history σ n k).length = k ∧ ∃ q, σ (history σ n k) = .ask q := by
    intro k hk
    rcases hgrow k with ⟨h1, -⟩ | ⟨q, hq, h1⟩
    · rw [h1] at hk
      have := hlen k
      omega
    · rw [h1] at hk
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hk
      exact ⟨hk, q, hq⟩
  have hfull : ∀ d k, k + d = c → (history σ n k).length = k := by
    intro d
    induction d with
    | zero => intro k hk; rw [Nat.add_zero] at hk; subst hk; exact h.1
    | succ d ih => intro k hk; exact (hback k (ih (k + 1) (by omega))).1
  intro k hk
  refine ⟨?_, fun hkc => ?_⟩
  · have hp := hpre k (c - k)
    rw [Nat.add_sub_cancel' hk] at hp
    rw [List.prefix_iff_eq_take.1 hp, hfull (c - k) k (by omega)]
  · exact (hback k (hfull (c - (k + 1)) (k + 1) (by omega))).2

-- The final answers of two different numbers found by one strategy are different, and neither
-- is a prefix of the other.
private theorem answers_prefix {σ : Strategy} {n m cn cm : ℕ} (hn : FindsWith σ n cn)
    (hm : FindsWith σ m cm) (hp : history σ n cn <+: history σ m cm) : n = m := by
  have hle : cn ≤ cm := by
    have := hp.length_le
    rwa [hn.1, hm.1] at this
  obtain ⟨hmk, hask⟩ := history_take hm cn hle
  have heq : history σ m cn = history σ n cn := by
    rw [hmk, List.prefix_iff_eq_take.1 hp, hn.1]
  rcases hle.lt_or_eq with hlt | heq'
  · obtain ⟨q, hq⟩ := hask hlt
    rw [heq, hn.2] at hq
    cases hq
  · subst heq'
    have h1 := hn.2
    rw [← heq] at h1
    rw [hm.2] at h1
    cases h1
    rfl

/-- **For every strategy of yes/no questions that finds every $n \ge 1$, with $c(n)$ questions,
$\sum_{1 \le n \le N} 2^{-c(n)} \le 1$ for every $N$, and no constant $C$ satisfies
$c(n) \le \lfloor \log_2 n \rfloor + C$ for every $n \ge 1$.** Let $\sigma$ be a strategy whose
questions are any yes/no questions, and let $c(n)$ be such that $\sigma$ finds every $n \ge 1$ with
exactly $c(n)$ questions. Then $\sum_{1 \le n \le N} 2^{-c(n)} \le 1$ for every $N$, and for every
constant $C$ some $n \ge 1$ has $c(n) > \lfloor \log_2 n \rfloor + C$.

Source: in substance, the lower bound of J. L. Bentley and A. C. Yao, *An almost optimal algorithm
for unbounded searching*, Information Processing Letters 5 (1976), through the inequality of Kraft
for prefix-free sets of words; derived here: this statement. -/
theorem sum_le_one_and_not_le_log (σ : Strategy) (c : ℕ → ℕ)
    (hc : ∀ n, 1 ≤ n → FindsWith σ n (c n)) :
    (∀ N, ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ c n ≤ 1) ∧
      ¬ ∃ C, ∀ n, 1 ≤ n → c n ≤ Nat.log 2 n + C := by
  classical
  set w : ℕ → List Bool := fun n => history σ n (c n) with hw
  have hlen : ∀ n, 1 ≤ n → (w n).length = c n := fun n hn => (hc n hn).1
  have hinj : Set.InjOn w (Set.Icc 1 (0 : ℕ) ∪ {n | 1 ≤ n}) := by
    intro n hn m hm hnm
    have hn1 : 1 ≤ n := by rcases hn with h | h <;> simp_all
    have hm1 : 1 ≤ m := by rcases hm with h | h <;> simp_all
    exact answers_prefix (hc n hn1) (hc m hm1) (by rw [show history σ n (c n) = w n from rfl,
      show history σ m (c m) = w m from rfl, hnm])
  have hkraft : ∀ N, ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ c n ≤ 1 := by
    intro N
    have hpf : InformationTheory.IsPrefixFree (((Finset.Icc 1 N).image w : Finset (List Bool)) :
        Set (List Bool)) := by
      intro u hu v hv huv
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hu hv
      obtain ⟨n, hn, rfl⟩ := hu
      obtain ⟨m, hm, rfl⟩ := hv
      rw [answers_prefix (hc n hn.1) (hc m hm.1) huv]
    have h := InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one hpf
    rw [Finset.sum_image (fun n hn m hm hnm => hinj (Or.inr (Finset.mem_Icc.1 hn).1)
      (Or.inr (Finset.mem_Icc.1 hm).1) hnm)] at h
    simp only [Fintype.card_bool, Nat.cast_ofNat] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) h
    rw [hlen n (Finset.mem_Icc.1 hn).1]
  refine ⟨hkraft, ?_⟩
  rintro ⟨C, hC⟩
  -- the terms `2 ^ (-c n)` are at least `2 ^ (-C) / n`, whose sums are not bounded
  have hterm : ∀ n, 1 ≤ n → (1 / 2 : ℝ) ^ C * (1 / n) ≤ (1 / 2 : ℝ) ^ c n := by
    intro n hn
    have h1 : (1 / 2 : ℝ) ^ (Nat.log 2 n + C) ≤ (1 / 2 : ℝ) ^ c n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hC n hn)
    have h2 : (1 / (n : ℝ)) ≤ (1 / 2 : ℝ) ^ Nat.log 2 n := by
      have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact_mod_cast hpow
    calc (1 / 2 : ℝ) ^ C * (1 / n) ≤ (1 / 2 : ℝ) ^ C * (1 / 2 : ℝ) ^ Nat.log 2 n :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 2 : ℝ) ^ (Nat.log 2 n + C) := by rw [pow_add, mul_comm]
      _ ≤ _ := h1
  have hshift : ∀ N, ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ c (i + 1) =
      ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ c n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
  have hbound : ∀ N, ∑ i ∈ Finset.range N, (1 / (i + 1) : ℝ) ≤ 2 ^ C := by
    intro N
    have h2 : (2 : ℝ) ^ C * (1 / 2) ^ C = 1 := by rw [← mul_pow]; norm_num
    calc ∑ i ∈ Finset.range N, (1 / (i + 1) : ℝ)
        ≤ ∑ i ∈ Finset.range N, 2 ^ C * (1 / 2 : ℝ) ^ c (i + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hterm (i + 1) (by omega)
          push_cast at this
          calc (1 / (i + 1) : ℝ) = 2 ^ C * ((1 / 2) ^ C * (1 / ((i : ℝ) + 1))) := by
                rw [← mul_assoc, h2, one_mul]
            _ ≤ 2 ^ C * (1 / 2 : ℝ) ^ c (i + 1) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ C * ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ c n := by rw [← Finset.mul_sum, hshift]
      _ ≤ 2 ^ C * 1 := mul_le_mul_of_nonneg_left (hkraft N) (by positivity)
      _ = 2 ^ C := mul_one _
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    ((2 : ℝ) ^ C)).exists
  linarith [hbound N]

end Cslib.Algorithms.Lean.Search.UnboundedSearch
