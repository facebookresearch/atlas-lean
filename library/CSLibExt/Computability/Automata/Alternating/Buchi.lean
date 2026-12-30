/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Alternating.FiniteWord
public import CSLibExt.Computability.Automata.NA.MathlibNFA
public import Mathlib.SetTheory.Descriptive.Tree
import CSLibExt.Computability.Automata.NA.BuchiEmptiness

/-!
# Alternating Büchi automata

The same positive transition formulas govern finite and infinite words. On an infinite word,
only infinite branches have to visit final states infinitely often.
-/

@[expose] public section

namespace Cslib.Automata.AlternatingFinite

open Filter

variable {Q R α : Type*} [Fintype Q] [Fintype R] [Fintype α] [Nonempty α]

/-- A run of an alternating Büchi automaton on an infinite word. A node at depth `i` reads
letter `w i`. Its transition tests the set of its children's labels. In particular, a true
transition allows the branch to stop.

Source: M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in
*Logics for Concurrency: Structure versus Automata*, Lecture Notes in Computer Science 1043,
Springer, 1996, pp. 238–266; numbering from the author's posted version,
<https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf>: Section 2.6, the definition of alternating
Büchi automata and their runs, and Proposition 19 (Muller and Schupp). (not read; unverified) -/
structure BuchiRun (T : AlternatingFinite Q α) (w : ωSequence α) where
  /-- The prefix-closed tree of finite child addresses. -/
  nodes : Descriptive.tree ℕ
  /-- The empty address is present. -/
  root : [] ∈ nodes
  /-- State labels, ignored outside the tree. -/
  label : List ℕ → Q
  /-- The root carries the start state. -/
  init : label [] = T.start
  /-- Every node satisfies its transition, including nodes without children. -/
  rule : ∀ t ∈ nodes, (T.step (label t) (w t.length)).Satisfies
    {q | ∃ i, t ++ [i] ∈ nodes ∧ label (t ++ [i]) = q}

/-- Every infinite branch, given by a sequence whose finite prefixes all belong to the tree,
visits final states infinitely often. Finite branches have no finality condition. -/
def BuchiRun.Accepting {T : AlternatingFinite Q α} {w : ωSequence α} (r : T.BuchiRun w) : Prop :=
  ∀ a : ωSequence ℕ, (∀ n, a.take n ∈ r.nodes) → ∃ᶠ n in atTop, r.label (a.take n) ∈ T.final

/-- The infinite words admitting an accepting run tree. -/
def buchiLanguage (T : AlternatingFinite Q α) : ωLanguage α :=
  {w | ∃ r : T.BuchiRun w, r.Accepting}

/-- If the initial transition on the first letter is true, the automaton accepts the word
regardless of the final states. -/
theorem mem_buchiLanguage_of_true (T : AlternatingFinite Q α) (w : ωSequence α)
    (h : T.step T.start (w 0) = .const true) : w ∈ T.buchiLanguage := by
  let leaf : Descriptive.tree ℕ := ⟨{[]}, by
    intro t i ht
    exact False.elim (List.append_ne_nil_of_right_ne_nil t (by simp) ht)⟩
  refine ⟨⟨leaf, rfl, fun _ => T.start, rfl, ?_⟩, ?_⟩
  · intro t ht
    change t = [] at ht
    subst t
    rw [List.length_nil, h]
    rfl
  · intro a ha
    have hh : a.take 1 = [] := ha 1
    simp at hh

private theorem buchiLanguage_fromStarts (N : NA.Buchi Q α) (root : R) (origins : R → Set Q)
    (label : Q → R) (start : origins root = N.start) (single : ∀ q, origins (label q) = {q}) :
    (fromStarts (NA.FinAcc.toNFA ⟨N.toNA, N.accept⟩) root origins label).buchiLanguage =
      ωAcceptor.language N := by
  ext w
  refine Iff.trans ?_ (NA.Buchi.mem_language_iff (na := N) (xs := w)).symm
  constructor
  · rintro ⟨r, hr⟩
    -- The disjunction gives an actual child together with the edge it represents.
    have child (p : r.nodes) : ∃ i q q', p.val ++ [i] ∈ r.nodes ∧
        q ∈ origins (r.label p.val) ∧ N.Tr q (w p.val.length) q' ∧
        r.label (p.val ++ [i]) = label q' := by
      have h := r.rule p.val p.property
      simp only [fromStarts, satisfies_disjoin, NFA.mem_stepSet, Set.mem_ofPred_eq] at h
      obtain ⟨q', ⟨q, hq, ht⟩, i, hi, hl⟩ := h
      exact ⟨i, q, q', hi, hq, ht, hl⟩
    choose idx src dst hnode hsrc hstep hlabel using child
    let path : ℕ → r.nodes := Nat.rec ⟨[], r.root⟩
      (fun _ p => ⟨p.val ++ [idx p], hnode p⟩)
    let a : ωSequence ℕ := fun n => idx (path n)
    have addr (n : ℕ) : a.take n = (path n).val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [ωSequence.take_succ', ih]
        rfl
    have next (n : ℕ) : origins (r.label (path (n + 1)).val) = {dst (path n)} := by
      exact (congrArg origins (hlabel (path n))).trans (single _)
    have target (n : ℕ) : src (path (n + 1)) = dst (path n) := by
      have hs := hsrc (path (n + 1))
      rwa [next, Set.mem_singleton_iff] at hs
    refine ⟨⟨fun n => src (path n)⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← start, ← show r.label [] = root from r.init]
      exact hsrc (path 0)
    · intro n
      change N.Tr (src (path n)) (w n) (src (path (n + 1)))
      have ht := hstep (path n)
      rw [show (path n).val.length = n by rw [← addr, ωSequence.length_take]] at ht
      rwa [target]
    · have visits := hr a (fun n => by rw [addr]; exact (path n).property)
      apply frequently_atTop'.mpr
      intro k
      obtain ⟨_ | n, hk, hf⟩ := frequently_atTop'.mp visits k
      · exact (Nat.not_lt_zero _ hk).elim
      refine ⟨n + 1, hk, ?_⟩
      obtain ⟨q, hq, hfinal⟩ := hf
      rw [addr, next, Set.mem_singleton_iff, ← target] at hq
      rw [hq] at hfinal
      exact hfinal
  · rintro ⟨ss, run, visits⟩
    -- A single branch suffices. Only its root may represent several states.
    let f (n : ℕ) := if n = 0 then root else label (ss n)
    have represented (n : ℕ) : ss n ∈ origins (f n) := by
      cases n with
      | zero => simpa [f, start] using run.start
      | succ n => simp [f, single]
    let line : Descriptive.tree ℕ :=
      ⟨{t | ∀ i ∈ t, i = 0}, fun _ _ ht i hi => ht i (List.mem_append_left _ hi)⟩
    refine ⟨⟨line, fun _ hi => False.elim (List.not_mem_nil hi), fun t => f t.length,
      by simp [f, fromStarts], ?_⟩, ?_⟩
    · intro t ht
      simp only [fromStarts, satisfies_disjoin, NFA.mem_stepSet, Set.mem_ofPred_eq]
      refine ⟨ss (t.length + 1), ⟨ss t.length, represented _, run.trans _⟩, 0, ?_, ?_⟩
      · change ∀ i ∈ t ++ [0], i = 0
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and]
        exact ⟨ht, fun _ h => h⟩
      · simp [f]
    · intro a _
      apply frequently_atTop.mpr
      intro k
      obtain ⟨n, hk, hf⟩ := frequently_atTop.mp visits k
      exact ⟨n, hk, ss n, by simpa using represented n, hf⟩

/-- A nondeterministic Büchi automaton with sole start `q` keeps its infinite-word language
when its transitions become disjunctions of successors on the same state type. -/
theorem buchiLanguage_ofNFAFrom (N : NA.Buchi Q α) (q : Q) (start : N.start = {q}) :
    (ofNFAFrom (NA.FinAcc.toNFA ⟨N.toNA, N.accept⟩) q).buchiLanguage = ωAcceptor.language N :=
  buchiLanguage_fromStarts N q (fun t => {t}) id start.symm (fun _ => rfl)

/-- For any set of initial states, including the empty set, one fresh root suffices to
preserve the nondeterministic Büchi language. The alternating state type is `Option Q`. -/
theorem buchiLanguage_ofNFA (N : NA.Buchi Q α) :
    (ofNFA (NA.FinAcc.toNFA ⟨N.toNA, N.accept⟩)).buchiLanguage = ωAcceptor.language N :=
  buchiLanguage_fromStarts N none (fun t => t.elim N.start fun q => {q}) some rfl
    (fun _ => rfl)

end Cslib.Automata.AlternatingFinite
