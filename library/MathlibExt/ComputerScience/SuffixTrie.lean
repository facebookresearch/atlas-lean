/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Sublists

/-!
# Suffix trie states, acceptance and suffix links

For a finite input string `T`, the suffix trie has one ordinary state for each distinct
contiguous substring, with the empty string at the root. Trie edges extend a label by one
symbol exactly when the extension is a substring; accepting states are precisely the
suffixes, so the paths accepted from the root spell precisely the suffixes. Ordinary
suffix links delete the first symbol and every ordinary state reaches the root along them; the
auxiliary state is linked from the root and has an arc back for each symbol.

Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §2, https://doi.org/10.1007/BF01206331.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTrie

/-- An ordinary state is a distinct contiguous substring of the input. -/
def State {α : Type*} (T : List α) := {x : List α // x <:+: T}

/-- The root is labelled by the empty string. -/
def root {α : Type*} (T : List α) : State T := ⟨[], List.nil_infix⟩

/-- Trie edges append one symbol; accepting states are suffixes of the input. -/
def automaton {α : Type*} (T : List α) : NFA α (State T) where
  step s a := {t | t.val = s.val ++ [a]}
  start := {root T}
  accept := {s | s.val <:+ T}

/-- An ordinary suffix link deletes the first symbol. The root has no ordinary link. -/
def SuffixLink {α : Type*} (T : List α) (s t : State T) : Prop :=
  ∃ a : α, s.val = a :: t.val

/-- The augmented suffix links also link the root to the auxiliary state `none`. -/
def AugmentedLink {α : Type*} (T : List α) : Option (State T) → Option (State T) → Prop
  | some s, some t => SuffixLink T s t
  | some s, none => s = root T
  | none, _ => False

/-- Augmented arcs include the auxiliary state's arcs to the root for every symbol. -/
def AugmentedArc {α : Type*} (T : List α) :
    Option (State T) → α → Option (State T) → Prop
  | some s, a, some t => t ∈ (automaton T).step s a
  | none, _, some t => t = root T
  | _, _, none => False

/-- Every state label appears in the list of all sublists, so the states are finite. -/
private theorem finite_state {α : Type*} (T : List α) : Finite (State T) := by
  classical
  refine Finite.of_injective
    (fun s : State T => (⟨s.val, ?_⟩ : { x // x ∈ T.sublists })) ?_
  · exact List.mem_sublists.mpr s.property.sublist
  · intro a b h
    have h' := congrArg Subtype.val h
    change a.val = b.val at h'
    exact Subtype.ext h'

/-- Deleting the first symbol of a state label stays a contiguous substring. -/
private theorem tail_mem {α : Type*} (T : List α) (s : State T) (a : α) (x : List α)
    (h : s.val = a :: x) : x <:+: T := by
  have hxsuf : x <:+ s.val := by
    rw [h]
    exact List.suffix_cons a x
  exact hxsuf.isInfix.trans s.property

/-- Evaluation from any start set spells exactly the start labels extended by the input. -/
private theorem mem_evalFrom {α : Type*} (T : List α) (w : List α) (S : Set (State T))
    (s : State T) : s ∈ (automaton T).evalFrom S w ↔ ∃ r ∈ S, s.val = r.val ++ w := by
  induction w generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, List.append_nil]
    constructor
    · intro hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨r, hr, hsr⟩
      have hsr' : s = r := Subtype.ext hsr
      rwa [hsr']
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨r, hr, hsr⟩
      rw [NFA.mem_stepSet] at hr
      obtain ⟨t, ht, htr⟩ := hr
      have htr' : r.val = t.val ++ [a] := htr
      refine ⟨t, ht, ?_⟩
      have h1 : s.val = (t.val ++ [a]) ++ w := by rw [hsr, htr']
      have h2 : (t.val ++ [a]) ++ w = t.val ++ (a :: w) := by
        rw [List.append_assoc]
        rfl
      exact h1.trans h2
    · rintro ⟨t, ht, hst⟩
      have hmem : t.val ++ [a] <:+: T := by
        have hpre : t.val ++ [a] <+: s.val := ⟨w, by
          rw [hst, List.append_assoc]
          rfl⟩
        exact hpre.isInfix.trans s.property
      refine ⟨⟨t.val ++ [a], hmem⟩, ?_, ?_⟩
      · exact NFA.mem_stepSet.mpr ⟨t, ht, rfl⟩
      · have h2 : (t.val ++ [a]) ++ w = t.val ++ (a :: w) := by
          rw [List.append_assoc]
          rfl
        exact hst.trans h2.symm

/-- Evaluation from the start spells exactly the reached state's label. -/
private theorem mem_eval {α : Type*} (T : List α) (w : List α) (s : State T) :
    s ∈ (automaton T).eval w ↔ s.val = w := by
  have h := mem_evalFrom T w {root T} s
  constructor
  · intro hs
    obtain ⟨r, hr, hsr⟩ := h.mp hs
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact hsr
  · intro hsw
    exact h.mpr ⟨root T, rfl, hsw⟩

/-- Every state reaches the root by deleting its label one symbol at a time. -/
private theorem reflTransGen_to_root {α : Type*} (T : List α) (s : State T) :
    Relation.ReflTransGen (SuffixLink T) s (root T) := by
  suffices h : ∀ (n : ℕ) (s : State T), s.val.length ≤ n →
      Relation.ReflTransGen (SuffixLink T) s (root T) from h _ s le_rfl
  intro n
  induction n with
  | zero =>
    intro s hs
    have hlen : s.val = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
    have hsr : s = root T := Subtype.ext (hlen.trans rfl)
    subst hsr
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro s hs
    by_cases hsr : s = root T
    · subst hsr
      exact Relation.ReflTransGen.refl
    · obtain ⟨a, x, hx⟩ := List.exists_cons_of_ne_nil fun hnil =>
        hsr (Subtype.ext (hnil.trans rfl))
      have hxmem : x <:+: T := tail_mem T s a x hx
      have hlen : x.length ≤ n := by
        have h1 : s.val.length = x.length + 1 := by
          rw [hx]
          rfl
        omega
      have hle : (⟨x, hxmem⟩ : State T).val.length ≤ n := hlen
      exact Relation.ReflTransGen.head ⟨a, hx⟩ (ih _ hle)

/-- **Suffix trie.** Every finite string has one ordinary state for each distinct contiguous
substring, including the empty root. An edge labelled `a` extends `x` to `x ++ [a]` exactly
when the extension is a substring. Accepting states are precisely suffixes, including the
root, and trie paths accepted from the root spell precisely the suffixes. If a suffix is a
proper prefix of another suffix, its accepting state has an outgoing trie edge.

Ordinary suffix links delete the first symbol: `a :: x` links to `x`. Every non-root state
has a unique link, decreasing label length by one, and all ordinary states reach the root
by these links. The auxiliary state is `none`, distinct from every ordinary state `some s`;
the root links to it, and it has an arc to the root for each alphabet symbol. Its arcs
are separate from the ordinary trie transitions used for acceptance.

The input is a list, so it is finite; neither a nonempty input nor a finite alphabet is
required. Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §2, https://doi.org/10.1007/BF01206331. -/
public theorem suffixTrie_specification {α : Type*} (T : List α) :
    Finite (State T) ∧
    (∀ x : List α, (∃! s : State T, s.val = x) ↔ x <:+: T) ∧
    (root T).val = [] ∧
    (automaton T).start = {root T} ∧
    (∀ (s t : State T) (a : α),
      t ∈ (automaton T).step s a ↔ t.val = s.val ++ [a]) ∧
    (∀ (s : State T) (a : α),
      (∃ t : State T, t ∈ (automaton T).step s a) ↔ s.val ++ [a] <:+: T) ∧
    (∀ s : State T, s ∈ (automaton T).accept ↔ s.val <:+ T) ∧
    root T ∈ (automaton T).accept ∧
    (∀ (w : List α) (s : State T),
      s ∈ (automaton T).eval w ↔ s.val = w) ∧
    (∀ w : List α, w ∈ (automaton T).accepts ↔ w <:+ T) ∧
    (∀ x y : List α, x <:+ T → y <:+ T → x <+: y → x ≠ y →
      ∃ s : State T, s.val = x ∧ s ∈ (automaton T).accept ∧
        ∃ (a : α) (t : State T), t ∈ (automaton T).step s a) ∧
    (∀ (s : State T) (a : α) (x : List α), s.val = a :: x →
      ∃ t : State T, SuffixLink T s t ∧ t.val = x) ∧
    (∀ s : State T, s ≠ root T → ∃! t : State T, SuffixLink T s t) ∧
    (∀ s t : State T, SuffixLink T s t → t.val.length + 1 = s.val.length) ∧
    (∀ s : State T, ¬SuffixLink T (root T) s) ∧
    (∀ s : State T, Relation.ReflTransGen (SuffixLink T) s (root T)) ∧
    (∀ s : State T, (some s : Option (State T)) ≠ none) ∧
    (∀ s t : State T, AugmentedLink T (some s) (some t) ↔ SuffixLink T s t) ∧
    (∀ s : State T, AugmentedLink T (some s) none ↔ s = root T) ∧
    (∀ q : Option (State T), ¬AugmentedLink T none q) ∧
    (∀ (s t : State T) (a : α),
      AugmentedArc T (some s) a (some t) ↔ t ∈ (automaton T).step s a) ∧
    (∀ (a : α) (t : State T), AugmentedArc T none a (some t) ↔ t = root T) ∧
    (∀ (q : Option (State T)) (a : α), ¬AugmentedArc T q a none)
    := by
  refine ⟨finite_state T, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨s, hs, -⟩
      rw [← hs]
      exact s.property
    · intro h
      exact ⟨⟨x, h⟩, rfl, fun y hy => Subtype.ext hy⟩
  · exact fun s t a => Iff.rfl
  · intro s a
    constructor
    · rintro ⟨t, ht⟩
      have ht' : t.val = s.val ++ [a] := ht
      rw [← ht']
      exact t.property
    · intro h
      exact ⟨⟨s.val ++ [a], h⟩, rfl⟩
  · exact fun s => Iff.rfl
  · exact List.nil_suffix
  · exact fun w s => mem_eval T w s
  · intro w
    rw [NFA.mem_accepts]
    constructor
    · rintro ⟨S, hSacc, hSev⟩
      have hSw : S.val = w := (mem_eval T w S).mp hSev
      have hacc : S.val <:+ T := hSacc
      rw [hSw] at hacc
      exact hacc
    · intro h
      have hmem : w <:+: T := h.isInfix
      refine ⟨⟨w, hmem⟩, h, ?_⟩
      exact (mem_eval T w ⟨w, hmem⟩).mpr rfl
  · intro x y hx hy hpre hne
    obtain ⟨z, hz⟩ := hpre
    have hznil : z ≠ [] := fun h => hne (by rw [← hz, h, List.append_nil])
    obtain ⟨a, z', hz'⟩ := List.exists_cons_of_ne_nil hznil
    have hpre2 : x ++ [a] <+: y := ⟨z', by
      rw [← hz, hz', List.append_assoc]
      rfl⟩
    have hmem : x ++ [a] <:+: T := hpre2.isInfix.trans hy.isInfix
    exact ⟨⟨x, hx.isInfix⟩, rfl, hx, a, ⟨x ++ [a], hmem⟩, rfl⟩
  · intro s a x hs
    exact ⟨⟨x, tail_mem T s a x hs⟩, ⟨a, hs⟩, rfl⟩
  · intro s hs
    have hnil : s.val ≠ [] := fun h => hs (Subtype.ext (h.trans rfl))
    obtain ⟨a, x, hx⟩ := List.exists_cons_of_ne_nil hnil
    have hxmem : x <:+: T := tail_mem T s a x hx
    refine ⟨⟨x, hxmem⟩, ⟨a, hx⟩, ?_⟩
    intro y hy
    obtain ⟨b, hby⟩ := hy
    rw [hx, List.cons.injEq] at hby
    exact Subtype.ext hby.2.symm
  · intro s t h
    obtain ⟨a, ha⟩ := h
    rw [ha]
    rfl
  · intro s h
    obtain ⟨a, ha⟩ := h
    have ha' : ([] : List α) = a :: s.val := ha
    simp at ha'
  · exact reflTransGen_to_root T
  · exact fun s => Option.some_ne_none s
  · exact fun s t => Iff.rfl
  · exact fun s => Iff.rfl
  · intro q h
    cases q with
    | none => exact h
    | some s => exact h
  · exact fun s t a => Iff.rfl
  · exact fun a t => Iff.rfl
  · intro q a h
    cases q with
    | none => exact h
    | some s => exact h

end Cslib.Algorithms.Lean.SuffixTrie
