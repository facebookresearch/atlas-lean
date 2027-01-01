/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finding a code with two kinds of feedback

A solution has $H$ steps, each with $A$ choices, and only one sequence of choices is right. A
learner tries whole solutions. If it is told only whether a solution is right, it searches in the
dark; if it is told which step is the first wrong one, it can correct that step. How many attempts
does each kind of feedback need? Here a solution is a code $x = (x_0, \dots, x_{H-1})$ of $H$ digits
with values $0, \dots, A - 1$, hidden and equally likely among the $A^H$ codes. A strategy chooses
each attempt as a function of the past feedbacks, and $T(x)$ is the number of attempts up to and
including the first right one, infinite when $x$ is never tried.

* With the feedback right or wrong, every strategy has $2 \sum_x T(x) \ge A^H (A^H + 1)$: on average
  at least $(A^H + 1)/2$ attempts.
* For $A \ge 1$, trying the codes one after the other attains $(A^H + 1)/2$ exactly.
* With the feedback of the first wrong digit, every strategy has
  $2 \sum_x T(x) \ge A^H (2 + H (A - 1))$: on average at least $1 + H (A - 1)/2$ attempts.
* For $A \ge 1$, raising the first wrong digit by one finds $x$ after exactly $1 + \sum_h x_h$
  attempts, and attains $1 + H (A - 1)/2$ on average.

For $A \ge 2$ the first count grows exponentially in $H$ and the second linearly: with $A = 10$ and
$H = 4$, $5000.5$ attempts on average against $19$. Read for learning from feedback: a reward for
the final answer only, against a check that shows the first wrong step. The model has one right
solution and exact feedback. The learner may use the entire feedback history to choose every digit.


## Main results

* `outcome_lower_bound`: the lower bound with the feedback right or wrong.
* `listStrategy_attempts`: trying the codes one after the other.
* `firstWrong_lower_bound`: the lower bound with the first wrong digit.
* `stepStrategy_attempts`: raising the first wrong digit.

## Implementation notes

Codes are functions `Fin H → Fin A`. A strategy is a function from the list of past feedbacks to the
next attempt; `history` lists the feedbacks of a run, `attempt` gives its attempts and `attempts`
the number of attempts in `ℕ∞`. The feedbacks are `outcome` (a boolean) and `firstWrong` (an
optional step). `listStrategy` tries the codes in the order of `Fintype.equivFin`; `stepStrategy`
folds `stepUpdate` over the feedbacks, with `nextChoice` the next digit. The bounds use twice the
sum over the codes in `ℕ∞`, so an infinite number of attempts is allowed. Averages refer only to the
case $A^H > 0$.

## References

* H. Lightman and others, *Let's Verify Step by Step*, 2023, arXiv:2305.20050, p. 6 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.CodeGuessingFeedback

open Finset

variable {A H : ℕ}

/-! ### Codes, feedback and strategies -/

/-- **Codes of $H$ digits with $A$ values.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$
digits, each one of the $A$ values $0, \dots, A - 1$.

Source: introduced here as notation. -/
abbrev Code (A H : ℕ) := Fin H → Fin A

/-- **Feedback right or wrong.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$ digits,
each one of the $A$ values $0, \dots, A - 1$. For an attempt $g$ and a hidden code $x$, the feedback
is true when $g = x$ and false otherwise.

Source: introduced here as notation. -/
def outcome (g x : Code A H) : Bool := decide (g = x)

/-- **Feedback of the first wrong digit.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$
digits, each one of the $A$ values $0, \dots, A - 1$. For an attempt $g$ and a hidden code $x$, the
feedback is the least position $h$ with $g_h \ne x_h$, or the answer that $g$ is right when $g = x$.

Source: introduced here as notation. -/
def firstWrong (g x : Code A H) : Option (Fin H) :=
  if h : ∃ i, g i ≠ x i then some (Fin.find (fun i => g i ≠ x i) h) else none

variable {F : Type*}

/-- **Feedbacks of a run.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$ digits, each one
of the $A$ values $0, \dots, A - 1$. A strategy $\sigma$ maps each finite list of feedbacks to the
next attempt, a code, and a feedback rule $f$ maps an attempt $g$ and the hidden code $x$ to a
feedback $f(g, x)$. For a hidden code $x$, the list of the feedbacks to the first $t$ attempts is
empty for $t = 0$, and for $t + 1$ it is the list for $t$ followed by $f(\sigma(L_t), x)$, where
$L_t$ is the list for $t$.

Source: introduced here. -/
def history (σ : List F → Code A H) (fb : Code A H → Code A H → F) (x : Code A H) :
    ℕ → List F
  | 0 => []
  | t + 1 => history σ fb x t ++ [fb (σ (history σ fb x t)) x]

/-- **Attempt of a run.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$ digits, each one
of the $A$ values $0, \dots, A - 1$. A strategy $\sigma$ maps each finite list of feedbacks to the
next attempt, a code, and a feedback rule $f$ maps an attempt $g$ and the hidden code $x$ to a
feedback $f(g, x)$. For a hidden code $x$, the attempt with index $t \ge 0$ is $\sigma$ applied to
the list of the feedbacks to the first $t$ attempts.

Source: introduced here as notation. -/
def attempt (σ : List F → Code A H) (fb : Code A H → Code A H → F) (x : Code A H) (t : ℕ) :
    Code A H :=
  σ (history σ fb x t)

/-- **Number of attempts until the hidden code is tried.** A code is a sequence $x = (x_0, \dots,
x_{H-1})$ of $H$ digits, each one of the $A$ values $0, \dots, A - 1$. A strategy $\sigma$ maps each
finite list of feedbacks to the next attempt, a code, and a feedback rule $f$ maps an attempt $g$
and the hidden code $x$ to a feedback $f(g, x)$. For a hidden code $x$, $T(x) = n + 1$ for the least
$n$ such that the attempt with index $n$ equals $x$, and $T(x) = \infty$ when no attempt equals $x$.

Source: introduced here as notation. -/
noncomputable def attempts (σ : List F → Code A H) (fb : Code A H → Code A H → F)
    (x : Code A H) : ℕ∞ := by
  classical
  exact if h : ∃ t, attempt σ fb x t = x then ((Nat.find h + 1 : ℕ) : ℕ∞) else ⊤

/-! ### General facts on runs -/

-- Runs on two codes agree as long as the attempts get the same feedback on both.
private theorem history_eq {σ : List F → Code A H} {fb : Code A H → Code A H → F}
    {x x' : Code A H} {t : ℕ}
    (h : ∀ s < t, fb (attempt σ fb x s) x = fb (attempt σ fb x s) x') :
    history σ fb x t = history σ fb x' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs => h s (by omega)
    have ht := h t (by omega)
    simp only [history]
    rw [← ih']
    exact congrArg _ (congrArg (fun f => [f]) ht)

-- The number of attempts, when the code is tried.
private theorem attempts_eq (σ : List F → Code A H) (fb : Code A H → Code A H → F)
    {x : Code A H} (hx : ∃ t, attempt σ fb x t = x) :
    attempts σ fb x = ((Nat.find hx + 1 : ℕ) : ℕ∞) := by
  classical
  simp only [attempts, hx, dite_true]

-- A code that is never tried makes the sum infinite.
private theorem sum_attempts_eq_top (σ : List F → Code A H) (fb : Code A H → Code A H → F)
    {x : Code A H} (hx : ¬ ∃ t, attempt σ fb x t = x) :
    2 * ∑ y, attempts σ fb y = ⊤ := by
  classical
  have h1 : attempts σ fb x = ⊤ := by simp only [attempts, hx, dite_false]
  have h2 : ∑ y, attempts σ fb y = ⊤ := by
    apply top_le_iff.mp
    calc ⊤ = attempts σ fb x := h1.symm
      _ ≤ ∑ y, attempts σ fb y :=
        single_le_sum (f := fun y => attempts σ fb y) (fun _ _ => zero_le) (mem_univ x)
  rw [h2]
  exact ENat.mul_top two_ne_zero

-- With every code tried, the sum of the numbers of attempts is a natural number.
private theorem sum_attempts_of_forall (σ : List F → Code A H) (fb : Code A H → Code A H → F)
    (hall : ∀ x, ∃ t, attempt σ fb x t = x) :
    ∑ x, attempts σ fb x = ((∑ x, (Nat.find (hall x) + 1) : ℕ) : ℕ∞) := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun x _ => attempts_eq σ fb (hall x)

-- `n` distinct natural numbers sum to at least `0 + 1 + ⋯ + (n - 1)`.
private theorem card_mul_le_sum (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ k ∈ s, k := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcard : s.card ≤ a := by
      have : s ⊆ range a := fun x hx => mem_range.mpr (hlt x hx)
      simpa using card_le_card this
    rw [card_insert_of_notMem ha, sum_insert ha]
    have : (s.card + 1) * (s.card + 1 - 1) = s.card * (s.card - 1) + 2 * s.card := by
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · rw [h0]
      · obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
    rw [this]
    nlinarith

-- `0 + 1 + ⋯ + n` counted twice.
private theorem two_mul_sum_range_succ (n : ℕ) : 2 * ∑ i ∈ range n, (i + 1) = n * (n + 1) := by
  have h := sum_range_id_mul_two (n + 1)
  rw [sum_range_succ'] at h
  simp only [add_zero, Nat.add_sub_cancel] at h
  linarith

/-! ### Only the outcome -/

-- Before the code is found, every outcome is "wrong".
private theorem history_outcome {σ : List Bool → Code A H} {x : Code A H} {t : ℕ}
    (h : ∀ s < t, attempt σ outcome x s ≠ x) :
    history σ outcome x t = List.replicate t false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs => h s (by omega)
    have ht := h t (by omega)
    rw [attempt, ih'] at ht
    rw [history, ih', List.replicate_succ']
    simp [outcome, ht]

/-- **For $A \ge 1$, when an attempt is only told right or wrong, every strategy needs on average at
least $(A^H + 1)/2$ attempts to find a hidden code of $H$ digits with $A$ values each, all codes
having equal weights.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$ digits, each one of
the $A$ values $0, \dots, A - 1$, so that there are $A^H$ codes. A strategy chooses each attempt, a
code, as a function of the feedbacks to the previous attempts, the same function for every hidden
code. The number of attempts $T(x)$ on the hidden code $x$ counts the attempts up to and including
the first one that equals $x$; it is infinite when $x$ is never tried. After each attempt the
strategy is told only whether it is right. Then $2 \sum_x T(x) \ge A^H (A^H + 1)$, the sum over all
codes, for every strategy and all $A$ and $H$: when there are codes, the average of $T$ over the
$A^H$ codes with equal weights is at least $(A^H + 1)/2$.

Source: derived here. The comparison of a check of each step with a check of the final answer only,
for language models, is the subject of H. Lightman and others, *Let's Verify Step by Step*, 2023,
arXiv:2305.20050 (not read; unverified), an empirical study in which process supervision labels the
steps of a solution up to the first incorrect one, p. 6 (not read; unverified). -/
theorem outcome_lower_bound (σ : List Bool → Code A H) :
    ((A ^ H * (A ^ H + 1) : ℕ) : ℕ∞) ≤ 2 * ∑ x, attempts σ outcome x := by
  classical
  by_cases hall : ∀ x, ∃ t, attempt σ outcome x t = x
  swap
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    rw [sum_attempts_eq_top σ outcome hx]
    exact le_top
  rw [sum_attempts_of_forall σ outcome hall]
  set τ : Code A H → ℕ := fun x => Nat.find (hall x) with hτ
  have hfix : ∀ x, σ (List.replicate (τ x) false) = x := by
    intro x
    have h := Nat.find_spec (hall x)
    rwa [attempt, history_outcome fun s hs => Nat.find_min (hall x) hs] at h
  have hinj : Function.Injective τ := fun x y hxy => by rw [← hfix x, ← hfix y, hxy]
  have hcard : Fintype.card (Code A H) = A ^ H := by simp
  have key := card_mul_le_sum (univ.image τ)
  rw [card_image_of_injective _ hinj, card_univ, hcard,
    sum_image fun x _ y _ h => hinj h] at key
  have hle : A ^ H * (A ^ H + 1) ≤ 2 * ∑ x, (τ x + 1) := by
    rw [sum_add_distrib, sum_const, card_univ, hcard, smul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos (A ^ H) with h0 | hpos
    · rw [h0]
      simp
    · have : A ^ H * (A ^ H + 1) = A ^ H * (A ^ H - 1) + 2 * A ^ H := by
        obtain ⟨k, hk⟩ : ∃ k, A ^ H = k + 1 := ⟨A ^ H - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]
        ring
      omega
  exact_mod_cast hle

/-- **Trying the codes one after the other.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of
$H$ digits, each one of the $A$ values $0, \dots, A - 1$. For $A \ge 1$, the strategy whose attempt
after a list of $l$ feedbacks is the code with index $l \bmod A^H$ in a fixed enumeration of the
$A^H$ codes.

Source: introduced here. -/
noncomputable def listStrategy [NeZero A] (l : List Bool) : Code A H :=
  (Fintype.equivFin (Code A H)).symm
    ⟨l.length % Fintype.card (Code A H), Nat.mod_lt _ Fintype.card_pos⟩

/-- **For $A \ge 1$, trying the codes one after the other needs $(A^H + 1)/2$ attempts on average.**
A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$ digits, each one of the $A$ values $0,
\dots, A - 1$, so that there are $A^H$ codes. A strategy chooses each attempt, a code, as a function
of the feedbacks to the previous attempts, the same function for every hidden code. The number of
attempts $T(x)$ on the hidden code $x$ counts the attempts up to and including the first one that
equals $x$; it is infinite when $x$ is never tried. After each attempt the strategy is told only
whether it is right. Let $A \ge 1$, and let the strategy try the codes one after the other, in the
order of a fixed enumeration of the $A^H$ codes. Then $2 \sum_x T(x) = A^H (A^H + 1)$, the sum over
all codes: the average of $T$ over the codes with equal weights is $(A^H + 1)/2$.

Source: derived here. -/
theorem listStrategy_attempts [NeZero A] :
    2 * ∑ x, attempts (listStrategy (A := A) (H := H)) outcome x =
      ((A ^ H * (A ^ H + 1) : ℕ) : ℕ∞) := by
  classical
  set e := Fintype.equivFin (Code A H) with he
  have hN : Fintype.card (Code A H) = A ^ H := by simp
  -- the attempt number `t + 1`, while the code is not found, is the code of index `t`
  have hatt : ∀ x t, (∀ s < t, attempt listStrategy outcome x s ≠ x) →
      ∀ ht : t < Fintype.card (Code A H), attempt listStrategy outcome x t = e.symm ⟨t, ht⟩ := by
    intro x t h ht
    rw [attempt, history_outcome h, listStrategy]
    congr 2
    simp only [List.length_replicate]
    exact Nat.mod_eq_of_lt ht
  have hbefore : ∀ x s, s < (e x).val → attempt listStrategy outcome x s ≠ x := by
    intro x s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs heq
      rw [hatt x s (fun r hr => ih r hr (by omega)) (by omega)] at heq
      have := congrArg (fun y => (e y).val) heq
      simp at this
      omega
  have hat : ∀ x, attempt listStrategy outcome x (e x).val = x := by
    intro x
    rw [hatt x _ (hbefore x) (e x).isLt]
    simp
  have hall : ∀ x, ∃ t, attempt listStrategy outcome x t = x := fun x => ⟨_, hat x⟩
  have hfind : ∀ x, Nat.find (hall x) = (e x).val := fun x =>
    (Nat.find_eq_iff (hall x)).mpr ⟨hat x, fun s hs => hbefore x s hs⟩
  rw [sum_attempts_of_forall _ outcome hall]
  simp_rw [hfind]
  have hsum : ∑ x, ((e x).val + 1) = ∑ i ∈ range (Fintype.card (Code A H)), (i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact e.sum_comp (fun i => i.val + 1)
  rw [hsum, ← hN]
  exact_mod_cast two_mul_sum_range_succ _

/-! ### The first wrong step -/

-- The first wrong step is `h` exactly when the steps before `h` are right and step `h` is wrong.
private theorem firstWrong_eq_some_iff {g x : Code A H} {h : Fin H} :
    firstWrong g x = some h ↔ g h ≠ x h ∧ ∀ j < h, g j = x j := by
  unfold firstWrong
  split_ifs with hex
  · rw [Option.some_inj, Fin.find_eq_iff]
    simp only [ne_eq, not_not]
  · push Not at hex
    simp [hex]

-- There is no wrong step exactly when the attempt is the code.
private theorem firstWrong_eq_none_iff {g x : Code A H} : firstWrong g x = none ↔ g = x := by
  unfold firstWrong
  split_ifs with hex
  · obtain ⟨i, hi⟩ := hex
    simp only [false_iff]
    intro hgx
    exact hi (by rw [hgx])
  · push Not at hex
    simp [funext hex]

-- Two codes that differ at most at step `h` give the same first wrong step to every attempt,
-- unless the attempt is right before `h` and takes at `h` the choice of one of the two codes.
private theorem firstWrong_congr {g x x' : Code A H} {h : Fin H} (hagree : ∀ i ≠ h, x' i = x i)
    (hg : ¬ ((∀ i < h, g i = x i) ∧ (g h = x h ∨ g h = x' h))) :
    firstWrong g x = firstWrong g x' := by
  rcases hfw : firstWrong g x with _ | j
  · rw [firstWrong_eq_none_iff] at hfw
    exact absurd ⟨fun i _ => by rw [hfw], Or.inl (by rw [hfw])⟩ hg
  · obtain ⟨hj, hbelow⟩ := firstWrong_eq_some_iff.mp hfw
    symm
    rw [firstWrong_eq_some_iff]
    rcases lt_trichotomy j h with hjh | hjh | hjh
    · refine ⟨by rwa [hagree j hjh.ne], fun k hk => ?_⟩
      rw [hagree k (hk.trans hjh).ne]
      exact hbelow k hk
    · subst hjh
      refine ⟨fun hx' => hg ⟨hbelow, Or.inr hx'⟩, fun k hk => ?_⟩
      rw [hagree k hk.ne]
      exact hbelow k hk
    · exact absurd ⟨fun i hi => hbelow i (hi.trans hjh), Or.inl (hbelow h hjh)⟩ hg

-- The attempts, before the code is found, whose first wrong step is `h`.
private noncomputable def wrongAt (σ : List (Option (Fin H)) → Code A H)
    (hall : ∀ x, ∃ t, attempt σ firstWrong x t = x) (h : Fin H) (x : Code A H) : ℕ := by
  classical
  exact ((range (Nat.find (hall x))).filter
    fun t => firstWrong (attempt σ firstWrong x t) x = some h).card

-- Every attempt before the code is found has a first wrong step.
private theorem find_eq_sum_wrongAt (σ : List (Option (Fin H)) → Code A H)
    (hall : ∀ x, ∃ t, attempt σ firstWrong x t = x) (x : Code A H) :
    Nat.find (hall x) = ∑ h, wrongAt σ hall h x := by
  classical
  have hne : ∀ t ∈ range (Nat.find (hall x)), firstWrong (attempt σ firstWrong x t) x ≠ none :=
    fun t ht hnone => Nat.find_min (hall x) (mem_range.mp ht) (firstWrong_eq_none_iff.mp hnone)
  have hfib := card_eq_sum_card_fiberwise (s := range (Nat.find (hall x)))
    (t := (univ : Finset (Option (Fin H))))
    (f := fun t => firstWrong (attempt σ firstWrong x t) x) (fun _ _ => mem_univ _)
  rw [card_range, Fintype.sum_option] at hfib
  have hempty : ((range (Nat.find (hall x))).filter
      fun t => firstWrong (attempt σ firstWrong x t) x = none) = ∅ :=
    filter_eq_empty_iff.mpr fun t ht => hne t ht
  rw [hempty, card_empty, zero_add] at hfib
  rw [hfib]
  rfl

-- For each step `h`, the attempts whose first wrong step is `h` number at least
-- `A ^ H (A - 1) / 2` in total over the codes.
private theorem sum_wrongAt (σ : List (Option (Fin H)) → Code A H)
    (hall : ∀ x, ∃ t, attempt σ firstWrong x t = x) (h : Fin H) :
    A ^ H * (A - 1) ≤ 2 * ∑ x, wrongAt σ hall h x := by
  classical
  -- `x'` differs from `x` exactly at step `h`
  let Q : Code A H → Code A H → Prop := fun x x' => x' ≠ x ∧ ∀ i ≠ h, x' i = x i
  -- before finding `x`, the run on `x` tries the choice of `x'` at `h`, right before `h`
  let E : Code A H → Code A H → Prop := fun x x' => ∃ t, t < Nat.find (hall x) ∧
    (∀ i < h, attempt σ firstWrong x t i = x i) ∧ attempt σ firstWrong x t h = x' h
  have hdiff : ∀ x x', Q x x' → x' h ≠ x h := by
    intro x x' ⟨hne, hagree⟩ heq
    exact hne (funext fun i => if hi : i = h then hi ▸ heq else hagree i hi)
  have hQsymm : ∀ x x', Q x x' ↔ Q x' x := fun x x' =>
    ⟨fun ⟨hne, ha⟩ => ⟨Ne.symm hne, fun i hi => (ha i hi).symm⟩,
      fun ⟨hne, ha⟩ => ⟨Ne.symm hne, fun i hi => (ha i hi).symm⟩⟩
  -- the number of codes that differ from `x` exactly at `h`
  have hQcard : ∀ x, (univ.filter (Q x)).card = A - 1 := by
    intro x
    have hA : (univ.filter fun a : Fin A => a ≠ x h).card = A - 1 := by
      rw [filter_ne' univ (x h), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← hA]
    symm
    refine card_nbij' (fun a => Function.update x h a) (fun x' => x' h) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      refine ⟨fun heq => ha ?_, fun i hi => Function.update_of_ne hi _ _⟩
      rw [← heq, Function.update_self]
    · intro x' hx'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx' ⊢
      exact hdiff x x' hx'
    · intro a _
      simp
    · intro x' hx'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx'
      funext i
      by_cases hi : i = h
      · subst hi
        simp
      · dsimp only
        rw [Function.update_of_ne hi, hx'.2 i hi]
  -- each pair is seen from one of its two codes
  have hpair : ∀ x x', Q x x' → E x x' ∨ E x' x := by
    intro x x' hQ
    have hagree := hQ.2
    let P : Code A H → Prop := fun g => (∀ i < h, g i = x i) ∧ (g h = x h ∨ g h = x' h)
    have hfx := Nat.find_spec (hall x)
    have hfx' := Nat.find_spec (hall x')
    have hPx : P x := ⟨fun _ _ => rfl, Or.inl rfl⟩
    have hPx' : P x' := ⟨fun i hi => hagree i hi.ne, Or.inr rfl⟩
    have hex : ∃ t, P (attempt σ firstWrong x t) := ⟨_, by rw [hfx]; exact hPx⟩
    have hmin : ∀ s < Nat.find hex, ¬ P (attempt σ firstWrong x s) := fun s hs =>
      Nat.find_min hex hs
    have hP := Nat.find_spec hex
    have hle : Nat.find hex ≤ Nat.find (hall x) := Nat.find_min' hex (by rw [hfx]; exact hPx)
    have hhist : ∀ t ≤ Nat.find hex,
        attempt σ firstWrong x' t = attempt σ firstWrong x t := by
      intro t ht
      unfold attempt
      rw [history_eq (x := x) (x' := x') fun s hs => firstWrong_congr hagree (hmin s (by omega))]
    have hxh := hdiff x x' hQ
    rcases hP.2 with hd | hd
    · right
      refine ⟨Nat.find hex, ?_, fun i hi => ?_, ?_⟩
      · by_contra hge
        push Not at hge
        rcases hge.lt_or_eq with hlt | heq
        · apply hmin _ hlt
          rw [← hhist _ hlt.le, hfx']
          exact hPx'
        · have h1 := hhist _ le_rfl
          rw [← heq, hfx'] at h1
          rw [← heq, ← h1] at hd
          exact hxh hd
      · rw [hhist _ le_rfl, hP.1 i hi, hagree i hi.ne]
      · rw [hhist _ le_rfl, hd]
    · left
      refine ⟨Nat.find hex, ?_, hP.1, hd⟩
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        rw [heq, hfx] at hd
        exact hxh hd.symm
  -- the pairs seen from `x` are attempts of the run on `x` with first wrong step `h`
  have hW : ∀ x, (univ.filter fun x' => Q x x' ∧ E x x').card ≤ wrongAt σ hall h x := by
    intro x
    unfold wrongAt
    refine card_le_card_of_injOn (fun x' => if hE : E x x' then Nat.find hE else 0) ?_ ?_
    · intro x' hx'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx'
      obtain ⟨hQ, hE⟩ := hx'
      simp only [hE, ↓reduceDIte, coe_filter, mem_range, Set.mem_ofPred_eq]
      obtain ⟨hlt, hbelow, hdigit⟩ := Nat.find_spec hE
      refine ⟨hlt, firstWrong_eq_some_iff.mpr ⟨?_, hbelow⟩⟩
      rw [hdigit]
      exact hdiff x x' hQ
    · intro x' hx' x'' hx'' heq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx' hx''
      simp only [hx'.2, hx''.2, ↓reduceDIte] at heq
      have h1 := (Nat.find_spec hx'.2).2.2
      have h2 := (Nat.find_spec hx''.2).2.2
      rw [heq] at h1
      funext i
      by_cases hi : i = h
      · subst hi
        rw [← h1, h2]
      · rw [hx'.1.2 i hi, hx''.1.2 i hi]
  -- double counting of the pairs
  have hcount : ∑ x, (univ.filter (Q x)).card ≤
      2 * ∑ x, (univ.filter fun x' => Q x x' ∧ E x x').card := by
    simp only [card_filter]
    have hle : ∀ x x', (if Q x x' then 1 else 0) ≤
        (if Q x x' ∧ E x x' then 1 else 0) + (if Q x' x ∧ E x' x then 1 else 0) := by
      intro x x'
      by_cases hQ : Q x x'
      · rcases hpair x x' hQ with hE | hE
        · simp [hQ, hE]
        · simp [hQ, (hQsymm x x').mp hQ, hE]
      · simp [hQ]
    calc ∑ x, ∑ x', (if Q x x' then 1 else 0)
        ≤ ∑ x, ∑ x', ((if Q x x' ∧ E x x' then 1 else 0) +
            (if Q x' x ∧ E x' x then 1 else 0)) :=
          sum_le_sum fun x _ => sum_le_sum fun x' _ => hle x x'
      _ = ∑ x, ∑ x', (if Q x x' ∧ E x x' then 1 else 0) +
            ∑ x, ∑ x', (if Q x' x ∧ E x' x then 1 else 0) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_add_distrib
      _ = 2 * ∑ x, ∑ x', (if Q x x' ∧ E x x' then 1 else 0) := by
          rw [sum_comm (f := fun x x' => if Q x' x ∧ E x' x then 1 else 0)]
          ring
  have hcard : Fintype.card (Code A H) = A ^ H := by simp
  calc A ^ H * (A - 1) = ∑ x, (univ.filter (Q x)).card := by
        rw [sum_congr rfl fun x _ => hQcard x, sum_const, card_univ, hcard, smul_eq_mul]
    _ ≤ 2 * ∑ x, (univ.filter fun x' => Q x x' ∧ E x x').card := hcount
    _ ≤ 2 * ∑ x, wrongAt σ hall h x := by
        gcongr with x
        exact hW x

/-- **For $A \ge 1$, when an attempt is told its first wrong digit, every strategy needs on average
at least $1 + H(A - 1)/2$ attempts, all codes having equal weights.** A code is a sequence $x =
(x_0, \dots, x_{H-1})$ of $H$ digits, each one of the $A$ values $0, \dots, A - 1$, so that there
are $A^H$ codes. A strategy chooses each attempt, a code, as a function of the feedbacks to the
previous attempts, the same function for every hidden code. The number of attempts $T(x)$ on the
hidden code $x$ counts the attempts up to and including the first one that equals $x$; it is
infinite when $x$ is never tried. After each attempt the strategy is told the first wrong digit: the
least $h$ with $g_h \ne x_h$, or that the attempt $g$ is right. Then $2 \sum_x T(x) \ge A^H (2 + H
(A - 1))$, the sum over all codes, for every strategy and all $A$ and $H$, with $A - 1$ read as $0$
when $A = 0$: when there are codes, the average of $T$ over the $A^H$ codes with equal weights is at
least $1 + H (A - 1)/2$.

Source: derived here. -/
theorem firstWrong_lower_bound (σ : List (Option (Fin H)) → Code A H) :
    ((A ^ H * (2 + H * (A - 1)) : ℕ) : ℕ∞) ≤ 2 * ∑ x, attempts σ firstWrong x := by
  classical
  by_cases hall : ∀ x, ∃ t, attempt σ firstWrong x t = x
  swap
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    rw [sum_attempts_eq_top σ firstWrong hx]
    exact le_top
  rw [sum_attempts_of_forall σ firstWrong hall]
  have hcard : Fintype.card (Code A H) = A ^ H := by simp
  have hle : A ^ H * (2 + H * (A - 1)) ≤ 2 * ∑ x, (Nat.find (hall x) + 1) := by
    rw [sum_add_distrib, sum_const, card_univ, hcard, smul_eq_mul, mul_one]
    simp_rw [find_eq_sum_wrongAt σ hall]
    rw [sum_comm]
    have hsum := sum_le_sum fun h (_ : h ∈ (univ : Finset (Fin H))) => sum_wrongAt σ hall h
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hsum
    nlinarith
  exact_mod_cast hle

/-! ### Raising the first wrong step -/

/-- **Next value of a digit.** For a digit $c \in \{0, \dots, A - 1\}$, the value $c + 1$ if $c + 1
< A$, and $c$ otherwise.

Source: introduced here as notation. -/
def nextChoice (c : Fin A) : Fin A := if hc : c.val + 1 < A then ⟨c.val + 1, hc⟩ else c

/-- **Raising the first wrong digit.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$
digits, each one of the $A$ values $0, \dots, A - 1$. For a code $g$ and a feedback of the first
wrong digit, the result is $g$ when the feedback says that $g$ is right, and otherwise $g$ with the
digit $g_h$ at the first wrong position $h$ replaced by $g_h + 1$ if $g_h + 1 < A$, and kept
otherwise.

Source: introduced here. -/
def stepUpdate (g : Code A H) : Option (Fin H) → Code A H
  | none => g
  | some h => Function.update g h (nextChoice (g h))

/-- **The strategy that raises the first wrong digit.** A code is a sequence $x = (x_0, \dots,
x_{H-1})$ of $H$ digits, each one of the $A$ values $0, \dots, A - 1$. For $A \ge 1$, the strategy
starts with the code $(0, \dots, 0)$ and, for each feedback of the first wrong digit in the list, in
order, raises by one the digit at that position, a digit equal to $A - 1$ being kept.

Source: introduced here. -/
def stepStrategy [NeZero A] (l : List (Option (Fin H))) : Code A H :=
  l.foldl stepUpdate fun _ => 0

-- The attempts of this strategy follow its updates.
private theorem attempt_stepStrategy_succ [NeZero A] (x : Code A H) (t : ℕ) :
    attempt stepStrategy firstWrong x (t + 1) =
      stepUpdate (attempt stepStrategy firstWrong x t)
        (firstWrong (attempt stepStrategy firstWrong x t) x) := by
  simp only [attempt, history, stepStrategy, List.foldl_append, List.foldl_cons, List.foldl_nil]

-- The invariant of the run on `x`: no choice is beyond the one of `x`, and after a step whose
-- choice is still below the one of `x` every choice is the first one.
private def StepInv (x g : Code A H) : Prop :=
  ∀ i, (g i : ℕ) ≤ x i ∧ ((g i : ℕ) < x i → ∀ j, i < j → (g j : ℕ) = 0)

-- One update keeps the invariant and raises the sum of the choices by one.
private theorem stepUpdate_spec {x g : Code A H} (hinv : StepInv x g) (hne : g ≠ x) :
    StepInv x (stepUpdate g (firstWrong g x)) ∧
      ∑ i, ((stepUpdate g (firstWrong g x)) i : ℕ) = ∑ i, (g i : ℕ) + 1 := by
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.mp (fun hn => hne (firstWrong_eq_none_iff.mp hn))
  obtain ⟨hwrong, hbelow⟩ := firstWrong_eq_some_iff.mp hh
  have hlt : (g h : ℕ) < x h :=
    lt_of_le_of_ne (hinv h).1 fun heq => hwrong (Fin.ext heq)
  have hA : (g h : ℕ) + 1 < A := by omega
  have hnext : nextChoice (g h) = ⟨(g h : ℕ) + 1, hA⟩ := by simp [nextChoice, hA]
  have hval : ∀ i, ((stepUpdate g (firstWrong g x)) i : ℕ) =
      (g i : ℕ) + if i = h then 1 else 0 := by
    intro i
    rw [hh, stepUpdate, hnext]
    by_cases hi : i = h
    · subst hi
      simp
    · simp [hi]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hval i]
    rcases lt_trichotomy i h with hih | hih | hih
    · have hgi : (g i : ℕ) = x i := congrArg Fin.val (hbelow i hih)
      refine ⟨by simp [hih.ne, hgi], fun hlt' => absurd hlt' (by simp [hih.ne, hgi])⟩
    · subst hih
      refine ⟨by simp; omega, fun _ j hj => ?_⟩
      simp only [hval j, hj.ne', ↓reduceIte, add_zero]
      exact (hinv i).2 hlt j hj
    · have hgi : (g i : ℕ) = 0 := (hinv h).2 hlt i hih
      refine ⟨by simp [hih.ne', hgi], fun _ j hj => ?_⟩
      simp only [hval j, (hih.trans hj).ne', ↓reduceIte, add_zero]
      exact (hinv h).2 hlt j (hih.trans hj)
  · simp only [hval, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

-- Along the run on `x`, the sum of the choices counts the attempts.
private theorem stepStrategy_run [NeZero A] (x : Code A H) :
    ∀ t ≤ ∑ i, (x i : ℕ), StepInv x (attempt stepStrategy firstWrong x t) ∧
      ∑ i, ((attempt stepStrategy firstWrong x t) i : ℕ) = t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun i => ⟨by simp [attempt, history, stepStrategy], fun _ j _ => ?_⟩, ?_⟩
    · simp [attempt, history, stepStrategy]
    · simp [attempt, history, stepStrategy]
  | succ t ih =>
    intro ht
    obtain ⟨hinv, hsum⟩ := ih (by omega)
    have hne : attempt stepStrategy firstWrong x t ≠ x := fun heq => by
      rw [heq] at hsum
      omega
    rw [attempt_stepStrategy_succ]
    obtain ⟨hinv', hsum'⟩ := stepUpdate_spec hinv hne
    exact ⟨hinv', by rw [hsum', hsum]⟩

-- Twice the sum over the codes of the choice at one step.
private theorem two_mul_sum_apply (h : Fin H) :
    2 * ∑ x : Code A H, (x h : ℕ) = A ^ H * (A - 1) := by
  let r : Code A H → Code A H := fun x => Function.update x h (Fin.rev (x h))
  have hr : Function.Involutive r := fun x => by simp [r]
  have hsum : ∑ x : Code A H, (x h : ℕ) = ∑ x : Code A H, ((r x) h : ℕ) :=
    (Equiv.sum_comp (hr.toPerm r) (fun x => (x h : ℕ))).symm
  have hcard : Fintype.card (Code A H) = A ^ H := by simp
  calc 2 * ∑ x : Code A H, (x h : ℕ) = ∑ x : Code A H, ((x h : ℕ) + ((r x) h : ℕ)) := by
        rw [sum_add_distrib, ← hsum]
        ring
    _ = ∑ _x : Code A H, (A - 1) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [r, Function.update_self, Fin.val_rev]
        have := (x h).isLt
        omega
    _ = A ^ H * (A - 1) := by rw [sum_const, card_univ, hcard, smul_eq_mul]

/-- **For $A \ge 1$, raising the first wrong digit by one finds the code $x$ after $1 + \sum_h x_h$
attempts, $1 + H(A - 1)/2$ on average.** A code is a sequence $x = (x_0, \dots, x_{H-1})$ of $H$
digits, each one of the $A$ values $0, \dots, A - 1$, so that there are $A^H$ codes. A strategy
chooses each attempt, a code, as a function of the feedbacks to the previous attempts, the same
function for every hidden code. The number of attempts $T(x)$ on the hidden code $x$ counts the
attempts up to and including the first one that equals $x$; it is infinite when $x$ is never tried.
After each attempt the strategy is told the first wrong digit: the least $h$ with $g_h \ne x_h$, or
that the attempt $g$ is right. Let $A \ge 1$, and let the strategy start with the code $(0, \dots,
0)$ and, after each wrong attempt, raise by one the digit at the first wrong position, keeping the
other digits (a digit already equal to $A - 1$ is kept). Then:

1. $T(x) = 1 + \sum_h x_h$ for every code $x$;
2. $2 \sum_x T(x) = A^H (2 + H (A - 1))$, the sum over all codes: the average of $T$ over the $A^H$
   codes with equal weights is $1 + H (A - 1)/2$.

Source: derived here. -/
theorem stepStrategy_attempts [NeZero A] :
    (∀ x : Code A H, attempts stepStrategy firstWrong x = ((1 + ∑ h, (x h : ℕ) : ℕ) : ℕ∞)) ∧
    2 * ∑ x : Code A H, attempts stepStrategy firstWrong x =
      ((A ^ H * (2 + H * (A - 1)) : ℕ) : ℕ∞) := by
  classical
  have hfound : ∀ x : Code A H, attempt stepStrategy firstWrong x (∑ i, (x i : ℕ)) = x := by
    intro x
    obtain ⟨hinv, hsum⟩ := stepStrategy_run x _ le_rfl
    funext i
    apply Fin.ext
    have hle : ∀ j ∈ univ, ((attempt stepStrategy firstWrong x (∑ i, (x i : ℕ))) j : ℕ) ≤ x j :=
      fun j _ => (hinv j).1
    exact (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ i)
  have hbefore : ∀ x : Code A H, ∀ s < ∑ i, (x i : ℕ), attempt stepStrategy firstWrong x s ≠ x := by
    intro x s hs heq
    have := (stepStrategy_run x s hs.le).2
    rw [heq] at this
    omega
  have hall : ∀ x : Code A H, ∃ t, attempt stepStrategy firstWrong x t = x := fun x => ⟨_, hfound x⟩
  have hfind : ∀ x : Code A H, Nat.find (hall x) = ∑ i, (x i : ℕ) := fun x =>
    (Nat.find_eq_iff (hall x)).mpr ⟨hfound x, hbefore x⟩
  have hone : ∀ x : Code A H,
      attempts stepStrategy firstWrong x = ((1 + ∑ h, (x h : ℕ) : ℕ) : ℕ∞) := by
    intro x
    rw [attempts_eq _ _ (hall x), hfind, add_comm]
  refine ⟨hone, ?_⟩
  rw [sum_attempts_of_forall _ firstWrong hall]
  simp_rw [hfind]
  have hcard : Fintype.card (Code A H) = A ^ H := by simp
  have hnat : 2 * ∑ x : Code A H, (∑ i, (x i : ℕ) + 1) = A ^ H * (2 + H * (A - 1)) := by
    rw [sum_add_distrib, sum_comm, mul_add, mul_sum]
    simp_rw [two_mul_sum_apply]
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, hcard, smul_eq_mul,
      smul_eq_mul]
    ring
  exact_mod_cast hnat

end MathlibExt.Combinatorics.Enumerative.CodeGuessingFeedback
