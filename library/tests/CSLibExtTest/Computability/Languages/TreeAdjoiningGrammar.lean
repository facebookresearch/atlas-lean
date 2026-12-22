/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.TreeAdjoiningGrammar

/-! # Tests for tree-adjoining grammars -/

namespace Cslib.Language.TAG

private abbrev ExampleTree := Tree (Fin 5) Unit Unit

private def initialTree : ExampleTree := .branch () .unrestricted (.terminal 2) .nil

private def auxiliaryTree : ExampleTree :=
  .branch () .none (.terminal 0) (.cons
    (.branch () .unrestricted (.terminal 1) (.cons (.foot () .none) (.cons (.terminal 3) .nil)))
    (.cons (.terminal 4) .nil))

private def exampleGrammar : Grammar (Fin 5) Unit Unit where
  terminalFinite := inferInstance
  nonterminalFinite := inferInstance
  start := ()
  initial := {initialTree}
  auxiliary := fun _ => some auxiliaryTree
  initialFinite := Set.finite_singleton _
  auxiliaryFinite := Set.toFinite _
  initialShape t ht := by
    have e : t = initialTree := Set.mem_singleton_iff.mp ht
    subst t
    exact ⟨rfl, rfl⟩
  auxiliaryShape i t ht := by
    have e : auxiliaryTree = t := Option.some.inj ht
    subst t
    exact ⟨(), rfl, rfl⟩
  initialConstraints t ht := by
    have e : t = initialTree := Set.mem_singleton_iff.mp ht
    subst t
    simp [initialTree, Tree.ConstraintsWithin, Forest.ConstraintsWithin]
  auxiliaryConstraints i t ht := by
    have e : auxiliaryTree = t := Option.some.inj ht
    subst t
    simp [auxiliaryTree, Tree.ConstraintsWithin, Forest.ConstraintsWithin]

private def epsilonTree : ExampleTree := .branch () .none .epsilon .nil

private def epsilonGrammar : Grammar (Fin 5) Unit Unit where
  terminalFinite := inferInstance
  nonterminalFinite := inferInstance
  start := ()
  initial := {epsilonTree}
  auxiliary := fun _ => none
  initialFinite := Set.finite_singleton _
  auxiliaryFinite := Set.toFinite _
  initialShape t ht := by
    have e : t = epsilonTree := Set.mem_singleton_iff.mp ht
    subst t
    exact ⟨rfl, rfl⟩
  auxiliaryShape _ _ h := by cases h
  initialConstraints t ht := by
    have e : t = epsilonTree := Set.mem_singleton_iff.mp ht
    subst t
    simp [epsilonTree, Tree.ConstraintsWithin, Forest.ConstraintsWithin, Constraint.none,
      Constraint.Allows]
  auxiliaryConstraints _ _ h := by cases h

-- The empty leaf is already complete, does not introduce a foot, and emits nothing.
example : (Tree.epsilon : ExampleTree).Completed ∧
    (Tree.epsilon : ExampleTree).feet = [] ∧ (Tree.epsilon : ExampleTree).yield = [] :=
  ⟨trivial, rfl, rfl⟩

private theorem epsilon_root_no_step {s t : ExampleTree} (h : epsilonGrammar.RootStep s t) :
    ∃ n, s = .substitution n := by
  cases h with
  | substitute _ _ => exact ⟨_, rfl⟩
  | adjoin he _ _ => cases he

private theorem epsilon_no_step {t : ExampleTree} (h : epsilonGrammar.Step epsilonTree t) :
    False := by
  unfold epsilonTree at h
  cases h with
  | root hr =>
    obtain ⟨_, he⟩ := epsilon_root_no_step hr
    cases he
  | first hf =>
    cases hf with
    | root hr =>
      obtain ⟨_, he⟩ := epsilon_root_no_step hr
      cases he
  | rest hr => cases hr

private theorem epsilon_derives_eq {t : ExampleTree}
    (h : epsilonGrammar.Derives epsilonTree t) : t = epsilonTree := by
  induction h with
  | refl => rfl
  | tail _ last ih =>
    rw [ih] at last
    exact (epsilon_no_step last).elim

-- The one-tree grammar S(ε) generates exactly the empty word, not a one-letter word.
example (w : List (Fin 5)) : w ∈ epsilonGrammar.language ↔ w = [] := by
  constructor
  · rintro ⟨t, ⟨_, s, hs, _, hst⟩, hw⟩
    have h : s = epsilonTree := Set.mem_singleton_iff.mp hs
    subst s
    rw [epsilon_derives_eq hst] at hw
    exact hw.symm
  · rintro rfl
    exact ⟨epsilonTree, ⟨⟨trivial, trivial, trivial⟩, epsilonTree, rfl, rfl, .refl⟩, rfl⟩

private def firstDerived : ExampleTree :=
  auxiliaryTree.fillFoot (fun c => .branch () c (.terminal 2) .nil)

private theorem step_first : exampleGrammar.Step initialTree firstDerived :=
  .root (.adjoin (i := ()) (t := auxiliaryTree) rfl rfl trivial)

example : [2] ∈ exampleGrammar.language :=
  ⟨initialTree, ⟨⟨trivial, trivial, trivial⟩, initialTree, rfl, rfl, .refl⟩, rfl⟩

example : [0, 1, 2, 3, 4] ∈ exampleGrammar.language :=
  ⟨firstDerived, ⟨by
    simp [firstDerived, auxiliaryTree, Tree.fillFoot, Forest.fillFoot, Tree.Completed,
      Forest.Completed, Constraint.none, Constraint.Discharged],
    initialTree, rfl, rfl, .single step_first⟩, rfl⟩

-- A marked substitution node is incomplete and cannot be treated as a terminal yield.
example : ¬ (Tree.substitution () : ExampleTree).Completed := id

-- Substitution uses the initial-tree set, not the auxiliary tree set.
example : exampleGrammar.Step (.substitution ()) initialTree :=
  .root (.substitute rfl rfl)

-- The old constraint is replaced by the constraints carried by the auxiliary root and foot.
example : firstDerived =
    .branch () .none (.terminal 0) (.cons
      (.branch () .unrestricted (.terminal 1) (.cons
        (.branch () .none (.terminal 2) .nil) (.cons (.terminal 3) .nil)))
      (.cons (.terminal 4) .nil)) := rfl

example : ¬ (Constraint.none : Constraint Unit).Allows () := id

example : ¬ (Tree.branch () (.obligatory {()}) (.terminal 2) .nil : ExampleTree).Completed :=
  fun h => h.1

private def outer (t : ExampleTree) : ExampleTree :=
  .branch () .none (.terminal 0) (.cons t (.cons (.terminal 4) .nil))

private def inner : Nat → Constraint Unit → ExampleTree
  | 0, c => .branch () c (.terminal 2) .nil
  | n + 1, c =>
      .branch () c (.terminal 1) (.cons (inner n .none) (.cons (.terminal 3) .nil))

private def surround : Nat → ExampleTree → ExampleTree
  | 0, t => t
  | n + 1, t => surround n (outer t)

private def form (n : Nat) : ExampleTree := surround n (inner n .unrestricted)

private theorem terminal_no_step {a : Fin 5} {t : ExampleTree}
    (h : exampleGrammar.Step (.terminal a) t) : False := by
  cases h with
  | root h => cases h

private theorem null_no_root {s : ExampleTree} {r : Forest (Fin 5) Unit Unit} {t : ExampleTree}
    (h : exampleGrammar.RootStep (.branch () .none s r) t) : False := by
  cases h with
  | adjoin _ _ ha => exact ha

private theorem final_child_no_step {a : Fin 5} {ss : Forest (Fin 5) Unit Unit}
    (h : Forest.RewriteAt exampleGrammar.RootStep (.cons (.terminal a) .nil) ss) : False := by
  cases h with
  | first h => exact terminal_no_step h
  | rest h => cases h

private theorem outer_step {s t : ExampleTree} :
    exampleGrammar.Step (outer s) t ↔ ∃ v, exampleGrammar.Step s v ∧ t = outer v := by
  constructor
  · intro h
    unfold outer at h
    cases h with
    | root h => exact (null_no_root h).elim
    | first h => exact (terminal_no_step h).elim
    | rest h =>
      cases h with
      | first h => exact ⟨_, h, rfl⟩
      | rest h => exact (final_child_no_step h).elim
  · rintro ⟨v, h, rfl⟩
    exact .rest (.first h)

private theorem surround_step {s t : ExampleTree} (n : Nat) :
    exampleGrammar.Step (surround n s) t ↔
      ∃ v, exampleGrammar.Step s v ∧ t = surround n v := by
  induction n generalizing s t with
  | zero => simp [surround]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := (ih (s := outer s)).mp h
      obtain ⟨v', hv', rfl⟩ := outer_step.mp hv
      exact ⟨v', hv', rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (ih (s := outer s)).mpr ⟨outer v, outer_step.mpr ⟨v, hv, rfl⟩, rfl⟩

private theorem inner_null_no_step (n : Nat) {t : ExampleTree}
    (h : exampleGrammar.Step (inner n .none) t) : False := by
  induction n generalizing t with
  | zero =>
    unfold inner at h
    cases h with
    | root h => exact null_no_root h
    | first h => exact terminal_no_step h
    | rest h => cases h
  | succ n ih =>
    unfold inner at h
    cases h with
    | root h => exact null_no_root h
    | first h => exact terminal_no_step h
    | rest h =>
      cases h with
      | first h => exact ih h
      | rest h => exact final_child_no_step h

private theorem unrestricted_root_step {s : ExampleTree} {r : Forest (Fin 5) Unit Unit}
    {t : ExampleTree} (h : exampleGrammar.RootStep (.branch () .unrestricted s r) t) :
    t = auxiliaryTree.fillFoot (fun d => .branch () d s r) := by
  cases h with
  | adjoin ht _ _ => rw [← Option.some.inj ht]

private theorem inner_open_step (n : Nat) {t : ExampleTree} :
    exampleGrammar.Step (inner n .unrestricted) t ↔ t = outer (inner (n + 1) .unrestricted) := by
  cases n with
  | zero =>
    constructor
    · intro h
      unfold inner at h
      cases h with
      | root h => exact unrestricted_root_step h
      | first h => exact (terminal_no_step h).elim
      | rest h => cases h
    · rintro rfl
      exact .root (.adjoin (i := ()) (t := auxiliaryTree) rfl rfl trivial)
  | succ n =>
    constructor
    · intro h
      unfold inner at h
      cases h with
      | root h => exact unrestricted_root_step h
      | first h => exact (terminal_no_step h).elim
      | rest h =>
        cases h with
        | first h => exact (inner_null_no_step n h).elim
        | rest h => exact (final_child_no_step h).elim
    · rintro rfl
      exact .root (.adjoin (i := ()) (t := auxiliaryTree) rfl rfl trivial)

private theorem form_step (n : Nat) {t : ExampleTree} :
    exampleGrammar.Step (form n) t ↔ t = form (n + 1) := by
  rw [form, surround_step]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [inner_open_step] at hv
    rw [hv]
    rfl
  · rintro rfl
    exact ⟨outer (inner (n + 1) .unrestricted), (inner_open_step n).mpr rfl, rfl⟩

private theorem form_reachable (n : Nat) : exampleGrammar.Derives initialTree (form n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .tail ih ((form_step n).2 rfl)

private theorem reachable_form {t : ExampleTree} (h : exampleGrammar.Derives initialTree t) :
    ∃ n, t = form n := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ last ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, (form_step n).1 last⟩

private theorem inner_completed (n : Nat) (c : Constraint Unit) (hc : c.Discharged) :
    (inner n c).Completed := by
  induction n generalizing c with
  | zero => exact ⟨hc, trivial, trivial⟩
  | succ n ih => exact ⟨hc, trivial, ih .none trivial, trivial, trivial⟩

private theorem surround_completed (n : Nat) {t : ExampleTree} (h : t.Completed) :
    (surround n t).Completed := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact ih ⟨trivial, trivial, h, trivial, trivial⟩

private theorem inner_yield (n : Nat) (c : Constraint Unit) :
    (inner n c).yield = List.replicate n 1 ++ [2] ++ List.replicate n 3 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [inner, Tree.yield, Forest.yield, List.append_nil, ih]
    rw [List.replicate_succ (a := (1 : Fin 5)), List.replicate_succ' (a := (3 : Fin 5))]
    simp only [List.cons_append, List.nil_append, List.append_assoc]

private theorem surround_yield (n : Nat) (t : ExampleTree) :
    (surround n t).yield = List.replicate n 0 ++ t.yield ++ List.replicate n 4 := by
  induction n generalizing t with
  | zero => simp [surround]
  | succ n ih =>
    simp only [surround, ih, outer, Tree.yield, Forest.yield, List.append_nil]
    rw [List.replicate_succ' (a := (0 : Fin 5)), List.replicate_succ (a := (4 : Fin 5))]
    simp only [List.cons_append, List.nil_append, List.append_assoc]

-- The constrained grammar of Schabes and Joshi, Figure 12, with (a,b,e,c,d) = (0,1,2,3,4).
example (w : List (Fin 5)) : w ∈ exampleGrammar.language ↔
    ∃ n, w = List.replicate n 0 ++ List.replicate n 1 ++ [2] ++
      List.replicate n 3 ++ List.replicate n 4 := by
  have hy (n : Nat) : (form n).yield =
      List.replicate n 0 ++ List.replicate n 1 ++ [2] ++
        List.replicate n 3 ++ List.replicate n 4 := by
    simp only [form, surround_yield, inner_yield, List.append_assoc]
  constructor
  · intro hw
    obtain ⟨t, ht, hwy⟩ := hw
    obtain ⟨_, s, hs, _, hd⟩ := ht
    have hs' : s = initialTree := Set.mem_singleton_iff.mp hs
    subst s
    obtain ⟨n, hn⟩ := reachable_form hd
    subst t
    exact ⟨n, hwy.symm.trans (hy n)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨form n, ⟨?_, initialTree, rfl, rfl, form_reachable n⟩, hy n⟩
    exact surround_completed n (inner_completed n .unrestricted trivial)

end Cslib.Language.TAG
