/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.DisjunctiveMappingRewritable

/-!
# Source rewritability checks

The disjunctive example uses a countermodel to check that the empty union suffices.

## References

* [M. Leclère, M.-L. Mugnier and G. Pérution-Kihli, *Query Rewriting with Disjunctive
  Existential Rules and Mappings* (arXiv:2306.05973v1, §5, Example 9, p. 9)][leclere2023disjunctive]
-/

open Cslib.Databases Cslib.Databases.TgdEgdChase
open Cslib.Databases.ConjunctiveQueries.WithConstants

-- Even an empty rule set and an empty query cannot excuse overlapping schemas.
example (S T : Schema) (C : Set ℕ) (p : ℕ) (hs : p ∈ S.rels) (ht : p ∈ T.rels) :
    ¬DisjunctiveMappingRewritable S T C ∅ ∅ := by
  intro h
  exact Finset.disjoint_left.mp h.1 hs ht

-- The single target predicate has arity one, so an atom with no arguments is invalid.
example : ¬DisjunctiveMappingRewritable ⟨∅, fun _ => 0⟩ ⟨{1}, fun _ => 1⟩ ∅ ∅
    {⟨[], [(1, [])]⟩} := by
  intro h
  have hq := h.2.2.1 ⟨[], [(1, [])]⟩ (by simp)
  exact Nat.zero_ne_one (hq.2.1 (1, []) (by simp)).2

-- Copying a unary predicate gives a nonempty rewriting: ask for a source witness.
example :
    let S : Schema := ⟨{0}, fun _ => 1⟩
    let T : Schema := ⟨{1}, fun _ => 1⟩
    let B : List Atom := [(0, [.var 0])]
    let H : List Atom := [(1, [.var 0])]
    let rule : DisjunctiveExistentialRule :=
      ⟨B, {H}, by simp [B], by simp, by simp [H], by simp⟩
    DisjunctiveMappingRewritable S T Set.univ {rule} {⟨[], H⟩} := by
  intro S T B H rule
  refine ⟨by decide, by simp [rule, B, S, H, T], by simp [H, T], {⟨[], B⟩},
    Set.finite_singleton _, by simp [S, B], ⟨by simp [S, T, B], ?_⟩, ?_⟩
  · intro F _ hB α c D holds hF hR
    obtain ⟨q, hq, _, σ, hσ⟩ := hB α c D hF (by simp)
    obtain rfl := Set.mem_singleton_iff.mp hq
    obtain ⟨K, hk, τ, _, hτ⟩ := hR rule (by simp) σ hσ
    have he : K = H := Finset.mem_singleton.mp hk
    subst K
    exact ⟨⟨[], H⟩, Finset.mem_singleton_self _, rfl, τ, hτ⟩
  · intro F hF hH α c D holds hsat _
    let E : ℕ → Set (List α) := fun _ => D 0
    obtain ⟨q, hq, _, σ, hσ⟩ := hH α c E (by
      obtain ⟨τ, hτ⟩ := hsat
      refine ⟨τ, fun a ha => ?_⟩
      have ha0 : a.1 = 0 := Finset.mem_singleton.mp (hF.1 a ha).1
      simpa only [ha0] using hτ a ha) (by
      intro r hr τ hb
      obtain rfl := Finset.mem_singleton.mp hr
      refine ⟨H, by simp [rule], τ, fun _ _ => rfl, ?_⟩
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact hb (0, [.var 0]) (by simp [rule, B]))
    have he : q = ⟨[], H⟩ := Finset.mem_singleton.mp hq
    subst q
    refine ⟨_, Set.mem_singleton _, rfl, σ, ?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hσ (1, [.var 0]) (by simp [H])

-- Example 9: satisfy every source fact and always choose the first alternative.
-- The second target predicate stays empty, so the empty union is complete on the source.
example :
    let S : Schema := ⟨{0}, fun _ => 2⟩
    let T : Schema := ⟨{1, 2}, fun _ => 1⟩
    let B : List Atom := [(0, [.var 0, .var 1])]
    let H : List Atom := [(1, [.var 0])]
    let K : List Atom := [(2, [.var 1])]
    let rule : DisjunctiveExistentialRule :=
      ⟨B, {H, K}, by simp [B], by simp, by simp [H, K], by
        simp [H, K, B, TGD.exVars, atomVars, Term.vars]⟩
    let q : Query := ⟨[], [(1, [.var 0]), (2, [.var 0])]⟩
    DisjunctiveMappingRewritable S T Set.univ {rule} {q} := by
  intro S T B H K rule q
  refine ⟨by decide, ?_, ?_, ∅, Set.finite_empty, by simp, ⟨by simp, ?_⟩, ?_⟩
  · simp [rule, S, T, B, H, K]
  · simp [q, T]
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · intro F _ hF
    obtain ⟨_, hmem, _⟩ := hF Unit (fun _ => ()) (fun _ => Set.univ)
      ⟨fun _ => (), by simp⟩ (by simp)
    exact False.elim hmem
  · intro F hF hQ
    let D : ℕ → Set (List Unit) := fun p => {_row : List Unit | p ≠ 2}
    obtain ⟨q', hq', _, σ, hσ⟩ := hQ Unit (fun _ => ()) D (by
      refine ⟨fun _ => (), ?_⟩
      intro a ha
      have ha0 : a.1 = 0 := Finset.mem_singleton.mp (hF.1 a ha).1
      change a.1 ≠ 2
      simp [ha0]) (by
      intro r hr τ _
      obtain rfl := Finset.mem_singleton.mp hr
      exact ⟨H, by simp [rule], τ, fun _ _ => rfl, by simp [H, D]⟩)
    have he : q' = q := Finset.mem_singleton.mp hq'
    subst q'
    exact False.elim (hσ (2, [.var 0]) (by simp [q]) rfl)
