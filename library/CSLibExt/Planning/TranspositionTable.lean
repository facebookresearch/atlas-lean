/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.IterativeDeepening
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Depth-limited search with a table of budgets

Depth-limited search follows every path of at most $n$ actions from a start state, and a state
reached by several paths is searched again each time. A table of the states already searched
saves this work. Which states may such a table skip, and how much work is left?

**Setting.** A deterministic search problem whose actions at each state are listed in a fixed
order. A pass with limit $n$ keeps a table of natural numbers on the states, $0$ everywhere at the
start. Expanding a state means looking at its successors. When the pass reaches a state that is
not a goal with limit $k \ge 1$ left, it skips the state if the table holds a number at least
$k$ there; otherwise it writes $k$ there and expands the state, searching its successors with
limit $k - 1$.

* `tablePass`: the pass, which returns a plan if it finds one, the final table, and the number of
  expansions of each state.
* `tablePass_length_le`: a plan that a pass returns has at most its limit of actions.
* `tablePass_eq_none_iff`: from the table $0$, the pass with limit $n$ returns no plan exactly when
  every plan to a goal has more than $n$ actions.
* `tablePass_expansions_le`: with limit $n$, the start is expanded at most $\min(n, 1)$ times and
  every other state at most $n - 1$ times.
* `sum_tablePass_expansions_le`: with limit $n$ and $N$ states, at most
  $\min(n, 1) + (n - 1)(N - 1)$ expansions in total.

**Reading.** The table skips a state only when the state was expanded before with a limit at
least the current one. Skipping every state seen before is not enough: on a problem with five
states it misses a plan with three actions that the pass with the table finds (tests). The bound
$n - 1$ for a state other than the start is attained: on a chain with shortcuts to one state, that
state is expanded $n - 1$ times with limit $n = 5$ (tests).

## References

* A. Reinefeld and T. A. Marsland, *Enhanced iterative-deepening search*, IEEE Transactions on
  Pattern Analysis and Machine Intelligence 16(7) (1994).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Planning.DeterministicSearch

namespace TranspositionTable

variable {State : Type*} (P : Problem State)

-- Goals are decided by the problem's own decision procedure.
@[nolint docBlame]
local instance : DecidablePred P.goal := P.goalDecidable

/-- **Depth-limited search with a table of budgets.** Let $P$ be a deterministic search problem
whose actions at each state are listed in a fixed order. The pass with limit $n$ from a state $s$
and a table $T$ of natural numbers on the states works as follows. If $s$ is a goal, it returns
the plan with no action. Otherwise, if $n = 0$ or $T(s) \ge n$, it returns no plan. Otherwise it
expands $s$, that is, looks at its successors: it sets $T(s) = n$ and runs the pass with limit
$n - 1$ from each successor of $s$ in the order of the actions, each with the table left by the
previous one, until one returns a plan, and then puts the action that leads to that successor in
front of it. Besides the plan, if any, it returns the final table and, for each state, the number
of times it was expanded.

Source: in substance, the transposition table of iterative deepening, which stores for each state
the depth to which it was searched: A. Reinefeld and T. A. Marsland, *Enhanced iterative-deepening
search*, IEEE Transactions on Pattern Analysis and Machine Intelligence 16(7) (1994); written here
for one depth-limited pass. -/
def tablePass [DecidableEq State] (actions : ∀ s, FinEnum (P.Action s)) :
    (limit : ℕ) → (s : State) → (State → ℕ) → Option (P.Solution s) × (State → ℕ) × (State → ℕ)
  | 0, s, T => if h : P.goal s then (some ⟨.nil s, h⟩, T, 0) else (none, T, 0)
  | n + 1, s, T =>
    if h : P.goal s then (some ⟨.nil s, h⟩, T, 0)
    else if n + 1 ≤ T s then (none, T, 0)
    else
      let r := visit s (fun a T' => tablePass actions n (P.step s a) T')
        (@FinEnum.toList _ (actions s)) (Function.update T s (n + 1))
      (r.1, r.2.1, Pi.single s 1 + r.2.2)
where
  /-- **The successors of a state in order, with one table.** For a state $s$, a function $f$
  that runs a search from the successor of $s$ by each action with a given table, a list of actions
  and a table $T$: runs $f$ on the actions of the list in order, each time with the table left by
  the previous run and starting from $T$, until a run returns a plan, and puts the action of that
  run in front of the plan. Besides the plan, if any, it returns the last table and the sum of the
  counts of the runs.

  Source: introduced here. -/
  visit (s : State)
      (f : (a : P.Action s) → (State → ℕ) →
        Option (P.Solution (P.step s a)) × (State → ℕ) × (State → ℕ)) :
      List (P.Action s) → (State → ℕ) → Option (P.Solution s) × (State → ℕ) × (State → ℕ)
    | [], T => (none, T, 0)
    | a :: rest, T =>
      match f a T with
      | (some p, T', c) => (some ⟨.cons a p.1, p.2⟩, T', c)
      | (none, T', c) =>
        let r := visit s f rest T'
        (r.1, r.2.1, c + r.2.2)

variable {P}

/-! ### The children in order -/

section Visit

variable {s : State}
  {f : (a : P.Action s) → (State → ℕ) →
    Option (P.Solution (P.step s a)) × (State → ℕ) × (State → ℕ)}

private theorem visit_cons_none {a : P.Action s} {l : List (P.Action s)} {T : State → ℕ}
    (h : (f a T).1 = none) :
    tablePass.visit P s f (a :: l) T =
      ((tablePass.visit P s f l (f a T).2.1).1, (tablePass.visit P s f l (f a T).2.1).2.1,
        (f a T).2.2 + (tablePass.visit P s f l (f a T).2.1).2.2) := by
  rcases hfa : f a T with ⟨r, T', c⟩
  simp only [hfa] at h
  subst h
  simp [tablePass.visit, hfa]

private theorem visit_cons_some {a : P.Action s} {l : List (P.Action s)} {T : State → ℕ}
    {p : P.Solution (P.step s a)} (h : (f a T).1 = some p) :
    tablePass.visit P s f (a :: l) T = (some ⟨.cons a p.1, p.2⟩, (f a T).2.1, (f a T).2.2) := by
  rcases hfa : f a T with ⟨r, T', c⟩
  simp only [hfa] at h
  subst h
  simp [tablePass.visit, hfa]

private theorem visit_length_le {m : ℕ}
    (h : ∀ a T p, (f a T).1 = some p → p.1.length ≤ m) (l : List (P.Action s))
    (T : State → ℕ) {p : P.Solution s} (hp : (tablePass.visit P s f l T).1 = some p) :
    p.1.length ≤ m + 1 := by
  induction l generalizing T with
  | nil => simp [tablePass.visit] at hp
  | cons a l ih =>
    cases hfa : (f a T).1 with
    | none => exact ih _ (by rw [visit_cons_none hfa] at hp; exact hp)
    | some q =>
      rw [visit_cons_some hfa] at hp
      injection hp with heq
      rw [← heq]
      exact Nat.succ_le_succ (h a T q hfa)

private theorem visit_mono (h : ∀ a T, T ≤ (f a T).2.1) (l : List (P.Action s))
    (T : State → ℕ) : T ≤ (tablePass.visit P s f l T).2.1 := by
  induction l generalizing T with
  | nil => simp [tablePass.visit]
  | cons a l ih =>
    cases hfa : (f a T).1 with
    | none =>
      rw [visit_cons_none hfa]
      exact (h a T).trans (ih _)
    | some q =>
      rw [visit_cons_some hfa]
      exact h a T

private theorem visit_frame {m : ℕ}
    (h : ∀ a T u, m ≤ T u → (f a T).2.1 u = T u ∧ (f a T).2.2 u = 0)
    (l : List (P.Action s)) (T : State → ℕ) (u : State) (hu : m ≤ T u) :
    (tablePass.visit P s f l T).2.1 u = T u ∧ (tablePass.visit P s f l T).2.2 u = 0 := by
  induction l generalizing T with
  | nil => simp [tablePass.visit]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h a T u hu
    cases hfa : (f a T).1 with
    | none =>
      rw [visit_cons_none hfa]
      obtain ⟨h3, h4⟩ := ih (f a T).2.1 (by rw [h1]; exact hu)
      exact ⟨h3.trans h1, by simp [h2, h4]⟩
    | some q =>
      rw [visit_cons_some hfa]
      exact ⟨h1, h2⟩

private theorem visit_count {m : ℕ}
    (h : ∀ a T u, T u + (f a T).2.2 u ≤ (f a T).2.1 u ∧ (f a T).2.1 u ≤ max (T u) m)
    (l : List (P.Action s)) (T : State → ℕ) (u : State) :
    T u + (tablePass.visit P s f l T).2.2 u ≤ (tablePass.visit P s f l T).2.1 u ∧
      (tablePass.visit P s f l T).2.1 u ≤ max (T u) m := by
  induction l generalizing T with
  | nil => simp [tablePass.visit]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h a T u
    cases hfa : (f a T).1 with
    | none =>
      rw [visit_cons_none hfa]
      obtain ⟨h3, h4⟩ := ih (f a T).2.1
      refine ⟨?_, h4.trans (max_le (h2) (le_max_right _ _))⟩
      simp only [Pi.add_apply]
      omega
    | some q =>
      rw [visit_cons_some hfa]
      exact ⟨h1, h2⟩

end Visit

-- A table closed off a set `E`: every state `t ∉ E` with an entry `k ≥ 1` is not a goal, and
-- each of its successors is not a goal and has an entry at least `k - 1` when `k ≥ 2`.
private def ClosedOn (P : Problem State) (E : Set State) (T : State → ℕ) : Prop :=
  ∀ t ∉ E, 1 ≤ T t → ¬ P.goal t ∧
    ∀ a, ¬ P.goal (P.step t a) ∧ (T t - 1 = 0 ∨ T t - 1 ≤ T (P.step t a))

private theorem visit_fail {s : State}
    {f : (a : P.Action s) → (State → ℕ) →
      Option (P.Solution (P.step s a)) × (State → ℕ) × (State → ℕ)} {m : ℕ}
    (hmono : ∀ a T, T ≤ (f a T).2.1)
    (hfail : ∀ a T, (f a T).1 = none →
      (¬ P.goal (P.step s a) ∧ (m = 0 ∨ m ≤ (f a T).2.1 (P.step s a))) ∧
        ∀ E, ClosedOn P E T → ClosedOn P E (f a T).2.1)
    (l : List (P.Action s)) (T : State → ℕ) (hl : (tablePass.visit P s f l T).1 = none) :
    (∀ a ∈ l, ¬ P.goal (P.step s a) ∧
      (m = 0 ∨ m ≤ (tablePass.visit P s f l T).2.1 (P.step s a))) ∧
      ∀ E, ClosedOn P E T → ClosedOn P E (tablePass.visit P s f l T).2.1 := by
  induction l generalizing T with
  | nil => simp [tablePass.visit]
  | cons a l ih =>
    cases hfa : (f a T).1 with
    | some q => rw [visit_cons_some hfa] at hl; simp at hl
    | none =>
      rw [visit_cons_none hfa] at hl ⊢
      obtain ⟨h1, h2⟩ := ih (f a T).2.1 hl
      obtain ⟨⟨h3, h4⟩, h5⟩ := hfail a T hfa
      refine ⟨fun a' ha' => ?_, fun E hE => h2 E (h5 E hE)⟩
      rcases List.mem_cons.1 ha' with rfl | ha'
      · refine ⟨h3, h4.imp id fun h => h.trans ?_⟩
        exact visit_mono hmono l _ _
      · exact h1 a' ha'

-- In a table closed off the empty set, no plan of at most `T t ≥ 1` actions from `t` reaches a
-- goal.
private theorem not_goal_of_closedOn {T : State → ℕ} (hT : ClosedOn P ∅ T) {t : State}
    (p : P.Plan t) (ht : 1 ≤ T t) (hp : p.length ≤ T t) : ¬ P.goal p.endState := by
  induction p with
  | nil t => exact (hT t (Set.notMem_empty t) ht).1
  | cons a q ih =>
    rename_i t'
    obtain ⟨-, h2⟩ := hT t' (Set.notMem_empty t') ht
    obtain ⟨h3, h4⟩ := h2 a
    simp only [Problem.Plan.length] at hp
    simp only [Problem.Plan.endState]
    by_cases h0 : T t' - 1 = 0
    · cases q with
      | nil => exact h3
      | cons b r => simp only [Problem.Plan.length] at hp; omega
    · have h5 := h4.resolve_left h0
      exact ih (by omega) (by omega)

/-! ### One pass -/

section Pass

variable [DecidableEq State] (actions : ∀ s, FinEnum (P.Action s))

private theorem tablePass_zero (s : State) (T : State → ℕ) :
    (tablePass P actions 0 s T).2 = (T, 0) ∧
      ((tablePass P actions 0 s T).1 = none ↔ ¬ P.goal s) := by
  by_cases h : P.goal s
  · simp [tablePass, h]
  · simp [tablePass, h]

private theorem tablePass_succ_of_goal {n : ℕ} {s : State} (T : State → ℕ) (h : P.goal s) :
    tablePass P actions (n + 1) s T = (some ⟨.nil s, h⟩, T, 0) := by
  simp [tablePass, h]

private theorem tablePass_succ_of_le {n : ℕ} {s : State} {T : State → ℕ} (h : ¬ P.goal s)
    (hT : n + 1 ≤ T s) : tablePass P actions (n + 1) s T = (none, T, 0) := by
  simp [tablePass, h, hT]

private theorem tablePass_succ_of_lt {n : ℕ} {s : State} {T : State → ℕ} (h : ¬ P.goal s)
    (hT : T s < n + 1) :
    tablePass P actions (n + 1) s T =
      ((tablePass.visit P s (fun a T' => tablePass P actions n (P.step s a) T')
          (@FinEnum.toList _ (actions s)) (Function.update T s (n + 1))).1,
        (tablePass.visit P s (fun a T' => tablePass P actions n (P.step s a) T')
          (@FinEnum.toList _ (actions s)) (Function.update T s (n + 1))).2.1,
        Pi.single s 1 + (tablePass.visit P s (fun a T' => tablePass P actions n (P.step s a) T')
          (@FinEnum.toList _ (actions s)) (Function.update T s (n + 1))).2.2) := by
  have hT' : ¬ (n + 1 ≤ T s) := by omega
  simp only [tablePass, h, hT', ↓reduceDIte, ↓reduceIte]

-- The facts on one pass, by induction on the limit.
private theorem tablePass_props (n : ℕ) (s : State) (T : State → ℕ) :
    T ≤ (tablePass P actions n s T).2.1 ∧
    (∀ u, n ≤ T u → (tablePass P actions n s T).2.1 u = T u ∧
      (tablePass P actions n s T).2.2 u = 0) ∧
    (∀ u, T u + (tablePass P actions n s T).2.2 u ≤ (tablePass P actions n s T).2.1 u ∧
      (tablePass P actions n s T).2.1 u ≤ max (T u) (if u = s then n else n - 1)) ∧
    ((tablePass P actions n s T).1 = none →
      (¬ P.goal s ∧ (n = 0 ∨ n ≤ (tablePass P actions n s T).2.1 s)) ∧
        ∀ E, ClosedOn P E T → ClosedOn P E (tablePass P actions n s T).2.1) := by
  induction n generalizing s T with
  | zero =>
    obtain ⟨h1, h2⟩ := tablePass_zero actions s T
    rw [h1]
    refine ⟨le_rfl, fun u _ => ⟨rfl, rfl⟩, fun u => ⟨by simp, le_max_left _ _⟩,
      fun h => ⟨⟨h2.1 h, Or.inl rfl⟩, fun E hE => hE⟩⟩
  | succ n ih =>
    by_cases hg : P.goal s
    · rw [tablePass_succ_of_goal actions T hg]
      exact ⟨le_rfl, fun u _ => ⟨rfl, rfl⟩, fun u => ⟨by simp, le_max_left _ _⟩,
        fun h => absurd h (by simp)⟩
    by_cases hT : n + 1 ≤ T s
    · rw [tablePass_succ_of_le actions hg hT]
      exact ⟨le_rfl, fun u _ => ⟨rfl, rfl⟩, fun u => ⟨by simp, le_max_left _ _⟩,
        fun _ => ⟨⟨hg, Or.inr hT⟩, fun E hE => hE⟩⟩
    push Not at hT
    rw [tablePass_succ_of_lt actions hg hT]
    set T₁ := Function.update T s (n + 1) with hT₁
    set f : (a : P.Action s) → (State → ℕ) →
        Option (P.Solution (P.step s a)) × (State → ℕ) × (State → ℕ) :=
      fun a T' => tablePass P actions n (P.step s a) T' with hf
    set l := @FinEnum.toList _ (actions s)
    have hmono : ∀ a T', T' ≤ (f a T').2.1 := fun a T' => (ih (P.step s a) T').1
    have hframe : ∀ a T' u, n ≤ T' u → (f a T').2.1 u = T' u ∧ (f a T').2.2 u = 0 :=
      fun a T' u hu => (ih (P.step s a) T').2.1 u hu
    have hcount : ∀ a T' u, T' u + (f a T').2.2 u ≤ (f a T').2.1 u ∧
        (f a T').2.1 u ≤ max (T' u) n := by
      intro a T' u
      obtain ⟨h1, h2⟩ := (ih (P.step s a) T').2.2.1 u
      refine ⟨h1, h2.trans (max_le_max le_rfl ?_)⟩
      split_ifs <;> omega
    have hT₁s : T₁ s = n + 1 := by simp [hT₁]
    have hT₁u : ∀ u, u ≠ s → T₁ u = T u := fun u hu => by simp [hT₁, hu]
    have hTT₁ : T ≤ T₁ := by
      intro u
      by_cases hu : u = s
      · rw [hu, hT₁s]; exact hT.le
      · rw [hT₁u u hu]
    have hvs := visit_frame hframe l T₁ s (by rw [hT₁s]; omega)
    refine ⟨hTT₁.trans (visit_mono hmono l T₁), fun u hu => ?_, fun u => ?_, fun hnone => ?_⟩
    · -- An entry at least `n + 1` is not at `s` and stays.
      have hus : u ≠ s := by rintro rfl; omega
      obtain ⟨h1, h2⟩ := visit_frame hframe l T₁ u (by rw [hT₁u u hus]; omega)
      refine ⟨h1.trans (hT₁u u hus), ?_⟩
      simp [h2, hus]
    · obtain ⟨h1, h2⟩ := visit_count hcount l T₁ u
      by_cases hus : u = s
      · subst hus
        refine ⟨?_, ?_⟩
        · simp only [Pi.add_apply, Pi.single_eq_same]
          rw [hT₁s] at h1
          omega
        · rw [hT₁s] at h2
          simp only [↓reduceIte]
          exact h2.trans (max_le (le_max_right _ _) (by omega))
      · rw [hT₁u u hus] at h1 h2
        refine ⟨?_, ?_⟩
        · simp only [Pi.add_apply, Pi.single_apply, hus, ↓reduceIte]
          omega
        · simpa [hus] using h2
    · -- A failing pass: closedness is kept, with the new entry `n + 1` at `s`.
      obtain ⟨hch, hcl⟩ := visit_fail hmono (fun a T' h => (ih (P.step s a) T').2.2.2 h) l T₁
        hnone
      refine ⟨⟨hg, Or.inr (by rw [hvs.1, hT₁s])⟩, fun E hE => ?_⟩
      have hE₁ : ClosedOn P (insert s E) T₁ := by
        intro t ht h1
        have hts : t ≠ s := fun h => ht (h ▸ Set.mem_insert _ _)
        have htE : t ∉ E := fun h => ht (Set.mem_insert_of_mem _ h)
        rw [hT₁u t hts] at h1 ⊢
        obtain ⟨h2, h3⟩ := hE t htE h1
        exact ⟨h2, fun a => ⟨(h3 a).1, (h3 a).2.imp id fun h => h.trans (hTT₁ _)⟩⟩
      have hE₂ := hcl _ hE₁
      intro t ht h1
      by_cases hts : t = s
      · subst hts
        rw [hvs.1, hT₁s]
        refine ⟨hg, fun a => ?_⟩
        obtain ⟨h2, h3⟩ := hch a (FinEnum.mem_toList a)
        exact ⟨h2, by simpa using h3⟩
      · exact hE₂ t (by simp [hts, ht]) h1

/-- **A plan returned by a pass with a table has at most the limit of the pass as its number of
actions.** For a deterministic search problem, every limit $n$, start $s$ and table $T$, if the
pass with limit $n$ from $s$ and $T$ returns a plan to a goal, that plan has at most $n$ actions.

Source: derived here. -/
theorem tablePass_length_le {n : ℕ} {s : State} {T : State → ℕ} {p : P.Solution s}
    (hp : (tablePass P actions n s T).1 = some p) : p.1.length ≤ n := by
  induction n generalizing s T p with
  | zero =>
    by_cases hg : P.goal s
    · simp only [tablePass, dite_eq_left hg] at hp
      injection hp with heq
      rw [← heq]
      exact le_rfl
    · simp [tablePass, hg] at hp
  | succ n ih =>
    by_cases hg : P.goal s
    · rw [tablePass_succ_of_goal actions T hg] at hp
      injection hp with heq
      rw [← heq]
      exact Nat.zero_le _
    by_cases hT : n + 1 ≤ T s
    · rw [tablePass_succ_of_le actions hg hT] at hp
      simp at hp
    push Not at hT
    rw [tablePass_succ_of_lt actions hg hT] at hp
    exact visit_length_le (fun a T' q hq => ih hq) _ _ hp

/-- **From the table $0$, a pass with a table and limit $n$ returns no plan exactly when every
plan to a goal has more than $n$ actions.** For a deterministic search problem, every limit $n$
and start $s$, the pass with limit $n$ from $s$ and the table equal to $0$ at every state returns
no plan if and only if every plan from $s$ that ends at a goal has more than $n$ actions.

Source: derived here. -/
theorem tablePass_eq_none_iff (n : ℕ) (s : State) :
    (tablePass P actions n s 0).1 = none ↔ ∀ p : P.Solution s, n < p.1.length := by
  constructor
  · intro hnone p
    obtain ⟨⟨hg, hn⟩, hcl⟩ := (tablePass_props actions n s 0).2.2.2 hnone
    have hT := hcl ∅ (fun t _ h => absurd h (by simp))
    by_contra hlen
    push Not at hlen
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · obtain ⟨q, hq⟩ := p
      cases q with
      | nil => exact hg hq
      | cons a r => simp [Problem.Plan.length] at hlen
    · have hn' := hn.resolve_left hn0.ne'
      exact not_goal_of_closedOn hT p.1 (by omega) (by omega) p.2
  · intro h
    cases hr : (tablePass P actions n s 0).1 with
    | none => rfl
    | some p => exact absurd (tablePass_length_le actions hr) (not_le.2 (h p))

-- The start of a pass is expanded at most once, and not at all with limit `0`.
private theorem tablePass_count_self (n : ℕ) (s : State) (T : State → ℕ) :
    (tablePass P actions n s T).2.2 s ≤ min n 1 := by
  cases n with
  | zero => simp [(tablePass_zero actions s T).1]
  | succ n =>
    by_cases hg : P.goal s
    · simp [tablePass_succ_of_goal actions T hg]
    by_cases hT : n + 1 ≤ T s
    · simp [tablePass_succ_of_le actions hg hT]
    push Not at hT
    rw [tablePass_succ_of_lt actions hg hT]
    have hframe : ∀ a T' u, n ≤ T' u → (tablePass P actions n (P.step s a) T').2.1 u = T' u ∧
        (tablePass P actions n (P.step s a) T').2.2 u = 0 :=
      fun a T' u hu => (tablePass_props actions n (P.step s a) T').2.1 u hu
    have h := (visit_frame hframe (@FinEnum.toList _ (actions s))
      (Function.update T s (n + 1)) s (by simp)).2
    simp [h]

/-- **From the table $0$, a pass with a table and limit $n$ expands its start at most
$\min(n, 1)$ times and every other state at most $n - 1$ times.** For a deterministic search
problem, every limit $n$ and start $s$, the pass with limit $n$ from $s$ and the table equal to $0$
at every state expands $s$ at most once and every other state at most $n - 1$ times, where
expanding a state means looking at its successors. With $n = 0$ it expands no state.

Source: derived here. -/
theorem tablePass_expansions_le (n : ℕ) (s t : State) :
    (tablePass P actions n s 0).2.2 t ≤ if t = s then min n 1 else n - 1 := by
  split_ifs with hts
  · subst hts
    exact tablePass_count_self actions n t 0
  · obtain ⟨h1, h2⟩ := (tablePass_props actions n s 0).2.2.1 t
    simp only [Pi.zero_apply, zero_add, hts, ↓reduceIte, zero_le, max_eq_right] at h1 h2
    exact h1.trans h2

/-- **From the table $0$, a pass with a table and limit $n$ on $N$ states makes at most
$\min(n, 1) + (n - 1)(N - 1)$ expansions.** For a deterministic search problem with $N$ states,
every limit $n$ and start $s$, the pass with limit $n$ from $s$ and the table equal to $0$ at every
state expands states at most $\min(n, 1) + (n - 1)(N - 1)$ times in total, where expanding a state
means looking at its successors. With $n = 0$ it expands no state; with $n \ge 1$ the bound is
$1 + (n - 1)(N - 1)$.

Source: derived here. -/
theorem sum_tablePass_expansions_le [Fintype State] (n : ℕ) (s : State) :
    ∑ t, (tablePass P actions n s 0).2.2 t ≤ min n 1 + (n - 1) * (Fintype.card State - 1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have h1 := tablePass_expansions_le actions n s s
  simp only [↓reduceIte] at h1
  have h2 : ∑ t ∈ Finset.univ.erase s, (tablePass P actions n s 0).2.2 t ≤
      ∑ t ∈ Finset.univ.erase s, (n - 1) := Finset.sum_le_sum fun t ht => by
    have := tablePass_expansions_le actions n s t
    simpa [Finset.ne_of_mem_erase ht] using this
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
    smul_eq_mul] at h2
  rw [mul_comm] at h2
  omega

end Pass

end TranspositionTable

end Cslib.Planning.DeterministicSearch
