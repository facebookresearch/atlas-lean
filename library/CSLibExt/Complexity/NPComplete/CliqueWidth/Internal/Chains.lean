/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs
public import Mathlib.Logic.Relation

/-!
# Two cliques, tripled edges and chains

Internal definitions for the reduction from SAT to CLIQUE-WIDTH: the graph `twoCliques r` of two
cliques joined by the edges of a relation `r`, the graph `triple G` with three paths for each edge
of `G`, and the chains of subsets of the second clique, whose width `HasChain r k` bounds by `k`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal

-- `A` and `B` are cliques, and `a` is adjacent to `b` when `r a b`.
def twoCliques {A B : Type} (r : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inl a' => a ≠ a'
    | .inr b, .inr b' => b ≠ b'
    | .inl a, .inr b => r a b
    | .inr b, .inl a => r a b
  symm := ⟨by rintro (a | b) (a' | b') h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (a | b) h <;> exact h rfl⟩

-- Each vertex `u` of `G` is the center of a star with the leaves `(u, v, i)`, and each edge `u v`
-- of `G` gives the three edges between `(u, v, i)` and `(v, u, i)`.
def triple {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ V × V × Fin 3) where
  Adj
    | .inl _, .inl _ => False
    | .inl u, .inr p => p.1 = u
    | .inr p, .inl u => p.1 = u
    | .inr p, .inr q => q = (p.2.1, p.1, p.2.2) ∧ G.Adj p.1 p.2.1
  symm := ⟨by
    rintro (u | ⟨u, v, i⟩) (u' | ⟨u', v', i'⟩) h
    · exact h
    · exact h
    · exact h
    · obtain ⟨h, a⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, a.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨u, v, i⟩) h
    · exact h
    · obtain ⟨h, a⟩ := h
      simp only [Prod.mk.injEq] at h
      exact a.ne h.1⟩

variable {A B : Type} [Fintype A]

open Classical in
-- The vertices of `A` with a neighbour in `B` outside `S`.
noncomputable def outer (r : A → B → Prop) (S : Finset B) : Finset A :=
  Finset.univ.filter fun a => ∃ b, b ∉ S ∧ r a b

theorem mem_outer {r : A → B → Prop} {S : Finset B} {a : A} :
    a ∈ outer r S ↔ ∃ b, b ∉ S ∧ r a b := by
  simp [outer]

-- One step of a chain: `S` grows to `S'` while `S'` and `outer r S` have at most `k` elements in
-- total.
def Step (r : A → B → Prop) (k : ℕ) (S S' : Finset B) : Prop :=
  S ⊆ S' ∧ (outer r S).card + S'.card ≤ k

-- Some chain of width `k` leads from the empty set to all of `B`.
def HasChain [Fintype B] (r : A → B → Prop) (k : ℕ) : Prop :=
  Relation.ReflTransGen (Step r k) ∅ Finset.univ

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal
