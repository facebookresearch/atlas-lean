/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.IterativeDeepening
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.Set.Card

/-!
# Iterative-deepening A*

IDA* runs cost-bounded depth-first passes from the initial state of a deterministic search
problem. A pass with threshold `t` cuts off every node whose value `f = g + h` exceeds `t`,
where `g` is the cost so far and `h` a heuristic; it returns a plan to the first goal it
reaches in depth-first order, and otherwise the least value that exceeded `t`, if any. The
first pass uses the threshold `h` of the initial state, and each later pass the least value
that exceeded the previous threshold.

`idaStar_optimal` states that, with finitely many applicable actions at each state, positive
integer step costs, a solution of optimal cost `C*` and an admissible heuristic, the thresholds
strictly increase and are at most `C*`, and IDA* returns a solution of cost `C*` after finitely
many passes.

## Implementation notes

* A pass is `bounded`, with the actions at each state visited in the order of a `FinEnum`. It
  also limits the depth to a number of actions `D`; by `bounded_depth_congr`, the outcome is the
  same for every `D` with `t < g + D` when step costs are at least one. `run` uses
  `D = ⌊t⌋₊ + 1` at the initial state, where `g = 0`.
* `run n t` runs at most `n + 1` passes from threshold `t` and also returns the thresholds used.
* Korf's Theorem 1 also asserts optimality in time and space over admissible best-first tree
  searches; nothing here states those.

## References

* Richard E. Korf, *Iterative-Deepening-A\*: An Optimal Admissible Tree Search*, Proceedings
  of the Ninth International Joint Conference on Artificial Intelligence (IJCAI-85),
  pp. 1034–1036 (the version read), §3 and Theorem 1.
* Richard E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
  Artificial Intelligence 27 (1985), 97–109, §6 (not read).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace Cslib.Planning.DeterministicSearch

namespace IterativeDeepeningAStar

variable {State : Type*} (P : Problem State)

-- Goals are decided by the problem's own decision procedure.
@[nolint docBlame]
local instance : DecidablePred P.goal := P.goalDecidable

-- Visit child subtrees in order, stopping at the first solution. Without one, return the least
-- value reported by the children, or `⊤` if there is none.
@[nolint docBlame]
def visit (s : State) (child : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞) :
    List (P.Action s) → Option (P.Solution s) × ℝ≥0∞
  | [] => (none, ⊤)
  | a :: rest =>
    match child a with
    | (some p, m) => (some ⟨.cons a p.1, p.2⟩, m)
    | (none, m) =>
      let next := visit s child rest
      (next.1, min m next.2)

-- One cost-bounded depth-first pass below `s`, reached at cost `g`, with threshold `t` and at
-- most `depth` further actions. A node whose value `g + h` exceeds `t` is cut off and reports
-- that value; otherwise a goal is returned, and other nodes visit their children in order.
@[nolint docBlame]
noncomputable def bounded (actions : ∀ s, FinEnum (P.Action s)) (h : State → ℝ≥0) (t : ℝ≥0) :
    ℕ → (s : State) → ℝ≥0 → Option (P.Solution s) × ℝ≥0∞
  | 0, s, g =>
    if t < g + h s then (none, ((g + h s : ℝ≥0) : ℝ≥0∞))
    else if hs : P.goal s then (some ⟨.nil s, hs⟩, ⊤) else (none, ⊤)
  | d + 1, s, g =>
    if t < g + h s then (none, ((g + h s : ℝ≥0) : ℝ≥0∞))
    else if hs : P.goal s then (some ⟨.nil s, hs⟩, ⊤)
    else visit P s (fun a => bounded actions h t d (P.step s a) (g + P.stepCost s a))
      (@FinEnum.toList _ (actions s))

-- IDA* from threshold `t` with at most `n` further passes: a pass from the initial state at cost
-- zero; on failure, if a pass is left and some value exceeded `t`, run again from the least such
-- value. Return the solution found and the thresholds used, in order.
@[nolint docBlame]
noncomputable def run (actions : ∀ s, FinEnum (P.Action s)) (h : State → ℝ≥0) :
    ℕ → ℝ≥0 → Option (P.Solution P.initial) × List ℝ≥0
  | 0, t => ((bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1, [t])
  | n + 1, t =>
    match bounded P actions h t (⌊t⌋₊ + 1) P.initial 0 with
    | (some p, _) => (some p, [t])
    | (none, m) =>
      if m = ⊤ then (none, [t])
      else
        let rest := run actions h n m.toNNReal
        (rest.1, t :: rest.2)

variable {P}

/-! ### Visiting children -/

private theorem visit_fst_eq_none_iff (s : State)
    (child : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞) (xs : List (P.Action s)) :
    (visit P s child xs).1 = none ↔ ∀ a ∈ xs, (child a).1 = none := by
  induction xs with
  | nil => simp [visit]
  | cons a rest ih =>
    rcases hc : child a with ⟨_ | p, m⟩ <;> simp [visit, hc, ih]

private theorem visit_snd_le (s : State)
    (child : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞) (xs : List (P.Action s))
    (hnone : (visit P s child xs).1 = none) : ∀ a ∈ xs, (visit P s child xs).2 ≤ (child a).2 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have hall := (visit_fst_eq_none_iff s child _).1 hnone
    rcases hc : child a with ⟨_ | p, m⟩
    · have hrest : (visit P s child rest).1 = none :=
        (visit_fst_eq_none_iff s child rest).2 fun b hb => hall b (List.mem_cons_of_mem a hb)
      intro b hb
      simp only [visit, hc]
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [hc]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hrest b hb)
    · have := hall a List.mem_cons_self
      rw [hc] at this
      cases this

private theorem visit_lt_snd (s : State)
    (child : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞) (xs : List (P.Action s))
    {t : ℝ≥0} (ht : ∀ a ∈ xs, (child a).1 = none → (t : ℝ≥0∞) < (child a).2)
    (hnone : (visit P s child xs).1 = none) : (t : ℝ≥0∞) < (visit P s child xs).2 := by
  induction xs with
  | nil => simp [visit]
  | cons a rest ih =>
    have hall := (visit_fst_eq_none_iff s child _).1 hnone
    have ha := hall a List.mem_cons_self
    have hrest : (visit P s child rest).1 = none :=
      (visit_fst_eq_none_iff s child rest).2 fun b hb => hall b (List.mem_cons_of_mem a hb)
    rcases hc : child a with ⟨_ | p, m⟩
    · simp only [visit, hc]
      have hm : (t : ℝ≥0∞) < m := by simpa [hc] using ht a List.mem_cons_self ha
      exact lt_min hm (ih (fun b hb => ht b (List.mem_cons_of_mem a hb)) hrest)
    · rw [hc] at ha
      cases ha

private theorem visit_snd_cases (s : State)
    (child : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞) (xs : List (P.Action s))
    (hnone : (visit P s child xs).1 = none) :
    (visit P s child xs).2 = ⊤ ∨ ∃ a ∈ xs, (visit P s child xs).2 = (child a).2 := by
  induction xs with
  | nil => simp [visit]
  | cons a rest ih =>
    have hall := (visit_fst_eq_none_iff s child _).1 hnone
    have hrest : (visit P s child rest).1 = none :=
      (visit_fst_eq_none_iff s child rest).2 fun b hb => hall b (List.mem_cons_of_mem a hb)
    rcases hc : child a with ⟨_ | p, m⟩
    · simp only [visit, hc]
      rcases min_choice m (visit P s child rest).2 with hmin | hmin <;> rw [hmin]
      · exact Or.inr ⟨a, List.mem_cons_self, by rw [hc]⟩
      · rcases ih hrest with htop | ⟨b, hb, hval⟩
        · exact Or.inl htop
        · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, hval⟩
    · have := hall a List.mem_cons_self
      rw [hc] at this
      cases this

private theorem visit_eq_some (s : State)
    (child : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞) (xs : List (P.Action s))
    {p : P.Solution s} (hp : (visit P s child xs).1 = some p) :
    ∃ a ∈ xs, ∃ q : P.Solution (P.step s a), (child a).1 = some q ∧ p.1 = .cons a q.1 := by
  induction xs with
  | nil => simp [visit] at hp
  | cons a rest ih =>
    rcases hc : child a with ⟨_ | q, m⟩
    · simp only [visit, hc] at hp
      obtain ⟨b, hb, q, hq, hpq⟩ := ih hp
      exact ⟨b, List.mem_cons_of_mem a hb, q, hq, hpq⟩
    · simp only [visit, hc] at hp
      obtain rfl := Option.some.inj hp
      exact ⟨a, List.mem_cons_self, q, by rw [hc], rfl⟩

private theorem visit_congr (s : State)
    {child child' : (a : P.Action s) → Option (P.Solution (P.step s a)) × ℝ≥0∞}
    (h : ∀ a, child a = child' a) (xs : List (P.Action s)) :
    visit P s child xs = visit P s child' xs := by
  rw [funext h]

/-! ### One pass -/

variable {actions : ∀ s, FinEnum (P.Action s)} {h : State → ℝ≥0} {t : ℝ≥0}

-- The largest value `g + h` at a node of a plan from `s`, reached at cost `g`.
private def maxValue (h : State → ℝ≥0) : ℝ≥0 → {s : State} → P.Plan s → ℝ≥0
  | g, _, .nil s => g + h s
  | g, _, .cons (s := s) a tail => max (g + h s) (maxValue h (g + P.stepCost s a) tail)

private theorem le_maxValue (g : ℝ≥0) {s : State} (q : P.Plan s) : g + h s ≤ maxValue h g q := by
  cases q with
  | nil => exact le_rfl
  | cons a tail => exact le_max_left _ _

private theorem bounded_succ (d : ℕ) (s : State) (g : ℝ≥0) :
    bounded P actions h t (d + 1) s g =
      if t < g + h s then (none, ((g + h s : ℝ≥0) : ℝ≥0∞))
      else if hs : P.goal s then (some ⟨.nil s, hs⟩, ⊤)
      else visit P s (fun a => bounded P actions h t d (P.step s a) (g + P.stepCost s a))
        (@FinEnum.toList _ (actions s)) :=
  rfl

-- A solution returned by a pass from a node reached at cost `g` has `g` plus its cost at most
-- the threshold.
private theorem bounded_some_cost (d : ℕ) (s : State) (g : ℝ≥0) {p : P.Solution s}
    (hp : (bounded P actions h t d s g).1 = some p) : g + p.1.cost ≤ t := by
  induction d generalizing s g with
  | zero =>
    simp only [bounded] at hp
    split_ifs at hp with hcut hs
    obtain rfl := Option.some.inj hp
    simpa [Problem.Plan.cost] using (le_self_add.trans (not_lt.1 hcut))
  | succ d ih =>
    rw [bounded_succ] at hp
    split_ifs at hp with hcut hs
    · obtain rfl := Option.some.inj hp
      simpa [Problem.Plan.cost] using (le_self_add.trans (not_lt.1 hcut))
    · obtain ⟨a, -, q, hq, hpq⟩ := visit_eq_some s _ _ hp
      have := ih (P.step s a) (g + P.stepCost s a) hq
      rw [hpq, Problem.Plan.cost, ← add_assoc]
      exact this

-- A failed pass reports a value above the threshold.
private theorem lt_bounded_snd (d : ℕ) (s : State) (g : ℝ≥0)
    (hnone : (bounded P actions h t d s g).1 = none) :
    (t : ℝ≥0∞) < (bounded P actions h t d s g).2 := by
  induction d generalizing s g with
  | zero =>
    simp only [bounded] at hnone ⊢
    split_ifs at hnone ⊢ with hcut hs
    · exact ENNReal.coe_lt_coe.2 hcut
    · exact ENNReal.coe_lt_top
  | succ d ih =>
    rw [bounded_succ] at hnone ⊢
    split_ifs at hnone ⊢ with hcut hs
    · exact ENNReal.coe_lt_coe.2 hcut
    · exact visit_lt_snd s _ _ (fun a _ ha => ih _ _ ha) hnone

-- A failed pass reports a value that is `⊤` or the value `g + h` of a node below `s`.
private theorem bounded_snd_cases (d : ℕ) (s : State) (g : ℝ≥0)
    (hnone : (bounded P actions h t d s g).1 = none) :
    (bounded P actions h t d s g).2 = ⊤ ∨
      ∃ q : P.Plan s,
        (bounded P actions h t d s g).2 = ((g + q.cost + h q.endState : ℝ≥0) : ℝ≥0∞) := by
  induction d generalizing s g with
  | zero =>
    simp only [bounded] at hnone ⊢
    split_ifs at hnone ⊢ with hcut hs
    · exact Or.inr ⟨.nil s, by simp [Problem.Plan.cost, Problem.Plan.endState]⟩
    · exact Or.inl rfl
  | succ d ih =>
    rw [bounded_succ] at hnone ⊢
    split_ifs at hnone ⊢ with hcut hs
    · exact Or.inr ⟨.nil s, by simp [Problem.Plan.cost, Problem.Plan.endState]⟩
    · rcases visit_snd_cases s _ _ hnone with htop | ⟨a, ha, hval⟩
      · exact Or.inl htop
      · have hchild := (visit_fst_eq_none_iff s _ _).1 hnone a ha
        rcases ih (P.step s a) (g + P.stepCost s a) hchild with htop | ⟨q, hq⟩
        · exact Or.inl (hval.trans htop)
        · refine Or.inr ⟨.cons a q, hval.trans (hq.trans ?_)⟩
          simp [Problem.Plan.cost, Problem.Plan.endState, add_assoc]

private theorem add_succ_le {c : ℝ≥0} (hc : 1 ≤ c) (g : ℝ≥0) (d : ℕ) :
    g + ((d + 1 : ℕ) : ℝ≥0) ≤ g + c + d := by
  push_cast
  calc g + (d + 1) = g + 1 + d := by ring
    _ ≤ g + c + d := by gcongr

-- With step costs at least one and enough depth, a failed pass reports a value at most the
-- largest value `g + h` along any solution from `s`.
private theorem bounded_snd_le_maxValue (hstep : ∀ s (a : P.Action s), 1 ≤ P.stepCost s a)
    (d : ℕ) (s : State) (g : ℝ≥0) (hdepth : t < g + d)
    (hnone : (bounded P actions h t d s g).1 = none) (q : P.Solution s) :
    (bounded P actions h t d s g).2 ≤ maxValue h g q.1 := by
  induction d generalizing s g with
  | zero =>
    have hcut : t < g + h s := (by simpa using hdepth : t < g).trans_le le_self_add
    simp only [bounded, hcut, ↓reduceIte]
    exact ENNReal.coe_le_coe.2 (le_maxValue g q.1)
  | succ d ih =>
    rw [bounded_succ] at hnone ⊢
    split_ifs at hnone ⊢ with hcut hs
    · exact ENNReal.coe_le_coe.2 (le_maxValue g q.1)
    · obtain ⟨q, hq⟩ := q
      cases q with
      | nil => exact (hs hq).elim
      | cons a tail =>
        have hchild := (visit_fst_eq_none_iff s _ _).1 hnone a (FinEnum.mem_toList a)
        have hdepth' : t < g + P.stepCost s a + (d : ℝ≥0) :=
          hdepth.trans_le (add_succ_le (hstep s a) g d)
        refine (visit_snd_le s _ _ hnone a (FinEnum.mem_toList a)).trans ?_
        refine (ih (P.step s a) (g + P.stepCost s a) hdepth' hchild ⟨tail, hq⟩).trans ?_
        exact ENNReal.coe_le_coe.2 (le_max_right _ _)

-- With step costs at least one, the depth limit of a pass does not change its outcome once it
-- exceeds the threshold minus the cost so far.
theorem bounded_depth_congr (hstep : ∀ s (a : P.Action s), 1 ≤ P.stepCost s a) (d d' : ℕ)
    (s : State) (g : ℝ≥0) (hd : t < g + d) (hd' : t < g + d') :
    bounded P actions h t d s g = bounded P actions h t d' s g := by
  induction d generalizing d' s g with
  | zero =>
    have hcut : t < g + h s := (by simpa using hd : t < g).trans_le le_self_add
    cases d' <;> simp [bounded, hcut]
  | succ d ih =>
    cases d' with
    | zero =>
      have hcut : t < g + h s := (by simpa using hd' : t < g).trans_le le_self_add
      simp [bounded, hcut]
    | succ d' =>
      rw [bounded_succ, bounded_succ]
      split_ifs with hcut hs
      · rfl
      · rfl
      · refine visit_congr s (fun a => ?_) _
        exact ih d' (P.step s a) (g + P.stepCost s a) (hd.trans_le (add_succ_le (hstep s a) g d))
          (hd'.trans_le (add_succ_le (hstep s a) g d'))

/-! ### Admissible heuristics -/

-- An admissible heuristic is zero at goals.
theorem heuristic_eq_zero_of_goal (hadm : ∀ s, (h s : ℝ≥0∞) ≤ P.optimalCost s) {s : State}
    (hs : P.goal s) : h s = 0 := by
  have := hadm s
  rw [Problem.optimalCost_eq_zero_of_goal hs] at this
  exact ENNReal.coe_eq_zero.1 (le_antisymm this bot_le)

-- Along a solution, an admissible heuristic keeps every value `g + h` at most `g` plus the cost.
private theorem maxValue_le (hadm : ∀ s, (h s : ℝ≥0∞) ≤ P.optimalCost s) (g : ℝ≥0) {s : State}
    (q : P.Solution s) : maxValue h g q.1 ≤ g + q.1.cost := by
  obtain ⟨q, hq⟩ := q
  induction q generalizing g with
  | nil s =>
    have h0 : h s = 0 := heuristic_eq_zero_of_goal hadm (s := s) hq
    simp [maxValue, Problem.Plan.cost, h0]
  | cons a tail ih =>
    rename_i s
    refine max_le ?_ ?_
    · have h1 := (hadm s).trans (Problem.optimalCost_le ⟨.cons a tail, hq⟩)
      exact add_le_add le_rfl (ENNReal.coe_le_coe.1 h1)
    · refine (ih (g + P.stepCost s a) hq).trans ?_
      simp [Problem.Plan.cost, add_assoc]

/-! ### Finitely many cheap plans -/

private theorem le_cost (hstep : ∀ s (a : P.Action s), 1 ≤ P.stepCost s a) {s : State}
    (p : P.Plan s) : (p.length : ℝ≥0) ≤ p.cost := by
  induction p with
  | nil => simp [Problem.Plan.length, Problem.Plan.cost]
  | cons a tail ih =>
    rename_i s
    simp only [Problem.Plan.length, Problem.Plan.cost]
    push_cast
    rw [add_comm]
    exact add_le_add (hstep s a) ih

private theorem finite_length_le (actions : ∀ s, FinEnum (P.Action s)) (n : ℕ) (s : State) :
    {p : P.Plan s | p.length ≤ n}.Finite := by
  induction n generalizing s with
  | zero =>
    refine (Set.finite_singleton (Problem.Plan.nil s)).subset ?_
    intro p hp
    cases p with
    | nil => rfl
    | cons a tail => simp [Problem.Plan.length] at hp
  | succ n ih =>
    have : Finite (P.Action s) := inferInstance
    refine ((Set.finite_singleton (Problem.Plan.nil s)).union
      (Set.finite_iUnion fun a => (ih (P.step s a)).image (Problem.Plan.cons a))).subset ?_
    intro p hp
    cases p with
    | nil => exact Or.inl rfl
    | cons a tail =>
      refine Or.inr (Set.mem_iUnion.2 ⟨a, tail, ?_, rfl⟩)
      simpa [Problem.Plan.length] using hp

private theorem finite_cost_le (actions : ∀ s, FinEnum (P.Action s))
    (hstep : ∀ s (a : P.Action s), 1 ≤ P.stepCost s a) (C : ℝ≥0) :
    {p : P.Plan P.initial | p.cost ≤ C}.Finite := by
  refine (finite_length_le actions ⌊C⌋₊ P.initial).subset fun p hp => ?_
  exact Nat.le_floor ((le_cost hstep p).trans hp)

/-! ### The passes -/

-- The number of cheap plans whose last value `g + h` still exceeds `t`.
private noncomputable def remaining (P : Problem State) (h : State → ℝ≥0) (C t : ℝ≥0) : ℕ :=
  {p : P.Plan P.initial | p.cost ≤ C ∧ t < p.cost + h p.endState}.ncard

private theorem run_zero (t : ℝ≥0) :
    run P actions h 0 t = ((bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1, [t]) :=
  rfl

private theorem run_succ_of_some {n : ℕ} {t : ℝ≥0} {p : P.Solution P.initial}
    (hp : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 = some p) :
    run P actions h (n + 1) t = (some p, [t]) := by
  rcases hpair : bounded P actions h t (⌊t⌋₊ + 1) P.initial 0 with ⟨r, m⟩
  rw [hpair] at hp
  subst hp
  simp only [run, hpair]

private theorem run_succ_of_none {n : ℕ} {t : ℝ≥0}
    (hp : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 = none)
    (htop : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2 ≠ ⊤) :
    run P actions h (n + 1) t =
      ((run P actions h n (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal).1,
        t :: (run P actions h n (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal).2) := by
  rcases hpair : bounded P actions h t (⌊t⌋₊ + 1) P.initial 0 with ⟨r, m⟩
  rw [hpair] at hp htop
  simp only at hp htop
  subst hp
  simp only [run, hpair, htop, ↓reduceIte]

private theorem run_succ_of_top {n : ℕ} {t : ℝ≥0}
    (hp : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 = none)
    (htop : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2 = ⊤) :
    run P actions h (n + 1) t = (none, [t]) := by
  rcases hpair : bounded P actions h t (⌊t⌋₊ + 1) P.initial 0 with ⟨r, m⟩
  rw [hpair] at hp htop
  simp only at hp htop
  subst hp htop
  simp only [run, hpair, ↓reduceIte]

-- One more pass changes nothing once IDA* has returned a solution.
private theorem run_succ_of_eq_some {n : ℕ} {t : ℝ≥0} {p : P.Solution P.initial} {ts : List ℝ≥0}
    (hrun : run P actions h n t = (some p, ts)) : run P actions h (n + 1) t = (some p, ts) := by
  induction n generalizing t ts with
  | zero =>
    rw [run_zero] at hrun
    cases hpass : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 with
    | none => rw [hpass] at hrun; cases hrun
    | some q =>
      rw [hpass] at hrun
      rw [run_succ_of_some hpass]
      exact hrun
  | succ n ih =>
    cases hpass : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 with
    | some q =>
      rw [run_succ_of_some hpass] at hrun
      rw [run_succ_of_some hpass]
      exact hrun
    | none =>
      by_cases htop : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2 = ⊤
      · rw [run_succ_of_top hpass htop] at hrun
        cases hrun
      · rw [run_succ_of_none hpass htop] at hrun ⊢
        rcases hr : run P actions h n
          (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal with ⟨r1, r2⟩
        rw [hr] at hrun
        simp only [Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [ih hr]

/-- **IDA\* optimality.** Let $P$ be a deterministic search problem with finitely many
applicable actions at each state, enumerated in a fixed order, positive integer step costs and
a solution of optimal cost $C^*$, and let $h \ge 0$ be an admissible heuristic: $h(s)$ is at
most the optimal cost from $s$. Then $h$ is zero at goals. IDA\* runs cost-bounded depth-first
passes from the initial state $s_0$: a pass with threshold $t$ cuts off every node whose value
$f = g + h$, with $g$ the cost so far, exceeds $t$, returns a plan to the first goal it
reaches in depth-first order, and otherwise reports the least value that exceeded $t$. The
first pass uses the threshold $h(s_0)$, and each later pass the least value that exceeded the
previous threshold. The thresholds strictly increase and are at most $C^*$, and after finitely
many passes IDA\* returns a solution of cost $C^*$.

Here `run n t` runs at most $n + 1$ passes from threshold $t$, each a `bounded` depth-first
pass, and returns the solution found and the list of thresholds used. The problem is a
`Problem`, the order of the actions at each state is a `FinEnum`, the heuristic takes values in
`ℝ≥0`, admissibility compares it with `Problem.optimalCost`, and the optimal solution is given
with its cost.

Source's version: Korf defines IDA\* with first threshold the heuristic estimate of the initial
state and each next threshold the minimum of the values that exceeded the previous one (§3).
His Theorem 1, for an admissible heuristic with constant relative error, gives optimality in
solution cost. The solution-cost part of its proof uses only admissibility, and shows that the
thresholds reach the optimal cost $C^*$ without exceeding it. Termination, which uses the
finite branching and positive integer step costs assumed here, and $h = 0$ at goals are
derived here.

Source: R. E. Korf, *Iterative-Deepening-A\*: An Optimal Admissible Tree Search*, Proceedings
of the Ninth International Joint Conference on Artificial Intelligence (IJCAI-85),
pp. 1034–1036 (the version read): §3 and Theorem 1 with its proof (p. 1035). The journal
version, R. E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
Artificial Intelligence 27 (1985), 97–109, §6, was not read. -/
theorem idaStar_optimal (actions : ∀ s, FinEnum (P.Action s))
    (hcost : ∀ s (a : P.Action s), ∃ k : ℕ, 0 < k ∧ P.stepCost s a = k) (h : State → ℝ≥0)
    (hadm : ∀ s, (h s : ℝ≥0∞) ≤ P.optimalCost s) (optimal : P.Solution P.initial)
    (hopt : P.optimalCost P.initial = optimal.1.cost) :
    (∀ s, P.goal s → h s = 0) ∧
    ∃ (N : ℕ) (p : P.Solution P.initial) (thresholds : List ℝ≥0),
      (∀ n, N ≤ n → run P actions h n (h P.initial) = (some p, thresholds)) ∧
      thresholds.head? = some (h P.initial) ∧
      (∀ t ∈ thresholds, t ≤ optimal.1.cost) ∧
      thresholds.Pairwise (· < ·) ∧
      p.1.cost = optimal.1.cost := by
  have hstep : ∀ s (a : P.Action s), 1 ≤ P.stepCost s a := fun s a => by
    obtain ⟨k, hk, hka⟩ := hcost s a
    rw [hka]
    exact_mod_cast hk
  set C := optimal.1.cost with hC
  have hfin := finite_cost_le actions hstep C
  -- Every value along the optimal solution is at most `C*`.
  have hmax : maxValue h 0 optimal.1 ≤ C := by
    simpa using maxValue_le hadm 0 optimal
  -- A pass with threshold `t ≤ C*` returns a solution of cost `C*`, or reports the value of a
  -- cheap plan in `(t, C*]`.
  have hpass : ∀ t : ℝ≥0, t ≤ C →
      (∀ p, (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 = some p → p.1.cost = C) ∧
      ((bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 = none →
        (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2 ≠ ⊤ ∧
        ∃ q : P.Plan P.initial, q.cost ≤ C ∧ t < q.cost + h q.endState ∧
          q.cost + h q.endState ≤ C ∧
          (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal = q.cost + h q.endState) := by
    intro t htC
    have hdepth : t < (0 : ℝ≥0) + ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) := by
      simpa using Nat.lt_floor_add_one t
    refine ⟨fun p hp => ?_, fun hnone => ?_⟩
    · have h1 := bounded_some_cost (⌊t⌋₊ + 1) P.initial 0 hp
      have h2 := Problem.optimalCost_le p
      rw [hopt] at h2
      exact le_antisymm ((by simpa using h1 : p.1.cost ≤ t).trans htC) (ENNReal.coe_le_coe.1 h2)
    · have hlt := lt_bounded_snd (⌊t⌋₊ + 1) P.initial 0 hnone
      have hle := (bounded_snd_le_maxValue hstep (⌊t⌋₊ + 1) P.initial 0 hdepth hnone optimal).trans
        (ENNReal.coe_le_coe.2 hmax)
      have htop : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top hle
      refine ⟨htop, ?_⟩
      rcases bounded_snd_cases (⌊t⌋₊ + 1) P.initial 0 hnone with htop' | ⟨q, hq⟩
      · exact (htop htop').elim
      · rw [zero_add] at hq
        rw [hq] at hlt hle
        have hqC : q.cost + h q.endState ≤ C := ENNReal.coe_le_coe.1 hle
        exact ⟨q, le_self_add.trans hqC, ENNReal.coe_lt_coe.1 hlt, hqC, by rw [hq]; rfl⟩
  -- Induction on the number of cheap plans whose value still exceeds the threshold.
  have hmain : ∀ n (t : ℝ≥0), t ≤ C → remaining P h C t ≤ n →
      ∃ (p : P.Solution P.initial) (ts : List ℝ≥0), run P actions h n t = (some p, ts) ∧
        ts.head? = some t ∧ (∀ x ∈ ts, t ≤ x ∧ x ≤ C) ∧ ts.Pairwise (· < ·) ∧ p.1.cost = C := by
    intro n
    induction n with
    | zero =>
      intro t htC hrem
      cases hp : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 with
      | some p =>
        refine ⟨p, [t], by rw [run_zero, hp], rfl, ?_, List.pairwise_singleton _ _,
          (hpass t htC).1 p hp⟩
        simpa using htC
      | none =>
        obtain ⟨-, q, hqC, htq, -, -⟩ := (hpass t htC).2 hp
        have hpos : 0 < remaining P h C t := by
          unfold remaining
          have hsub : {r : P.Plan P.initial | r.cost ≤ C ∧ t < r.cost + h r.endState} ⊆
              {r | r.cost ≤ C} := fun _ hr => hr.1
          exact (Set.ncard_pos (hfin.subset hsub)).2 ⟨q, hqC, htq⟩
        omega
    | succ n ih =>
      intro t htC hrem
      cases hp : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).1 with
      | some p =>
        refine ⟨p, [t], run_succ_of_some hp, rfl, ?_, List.pairwise_singleton _ _,
          (hpass t htC).1 p hp⟩
        simpa using htC
      | none =>
        obtain ⟨htop, q, hqC, htq, hqC', hnext⟩ := (hpass t htC).2 hp
        have htt' : t < (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal := by
          rw [hnext]
          exact htq
        have ht'C : (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal ≤ C := by
          rw [hnext]
          exact hqC'
        have hrem' : remaining P h C (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal <
            remaining P h C t := by
          unfold remaining
          have hsub : {r : P.Plan P.initial | r.cost ≤ C ∧ t < r.cost + h r.endState} ⊆
              {r | r.cost ≤ C} := fun _ hr => hr.1
          have hsub' : {r : P.Plan P.initial | r.cost ≤ C ∧
              (bounded P actions h t (⌊t⌋₊ + 1) P.initial 0).2.toNNReal < r.cost + h r.endState} ⊆
              {r | r.cost ≤ C ∧ t < r.cost + h r.endState} := fun _ hr => ⟨hr.1, htt'.trans hr.2⟩
          refine Set.ncard_lt_ncard ?_ (hfin.subset hsub)
          refine (Set.ssubset_iff_of_subset hsub').2 ⟨q, ⟨hqC, htq⟩, fun hq => ?_⟩
          have hq2 := hq.2
          rw [hnext] at hq2
          exact lt_irrefl _ hq2
        obtain ⟨p, ts, hrun, -, hbound, hpw, hcost⟩ := ih _ ht'C (by omega)
        refine ⟨p, t :: ts, ?_, rfl, ?_, ?_, hcost⟩
        · rw [run_succ_of_none hp htop, hrun]
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨le_rfl, htC⟩
          · exact ⟨htt'.le.trans (hbound x hx).1, (hbound x hx).2⟩
        · exact List.pairwise_cons.2 ⟨fun x hx => htt'.trans_le (hbound x hx).1, hpw⟩
  have h0C : h P.initial ≤ C := by
    have := hadm P.initial
    rw [hopt] at this
    exact ENNReal.coe_le_coe.1 this
  obtain ⟨p, ts, hrun, hhead, hbound, hpw, hcost⟩ := hmain _ _ h0C le_rfl
  refine ⟨fun s hs => heuristic_eq_zero_of_goal hadm hs, remaining P h C (h P.initial), p, ts,
    fun n hn => ?_, hhead, fun x hx => (hbound x hx).2, hpw, hcost⟩
  induction n, hn using Nat.le_induction with
  | base => exact hrun
  | succ n _ ih => exact run_succ_of_eq_some ih

end IterativeDeepeningAStar

end Cslib.Planning.DeterministicSearch
