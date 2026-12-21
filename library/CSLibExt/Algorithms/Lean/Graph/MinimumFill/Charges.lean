/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Residual

/-!
# The edge witness forced by an elimination order

Charge a fill edge at its earlier endpoint in the order. Every later recursive charge
has both endpoints in the remaining tail, hence these edge sets are disjoint. In
particular the length objective is the number of distinct missing undirected edges,
not the sum of all clique sizes or the largest neighborhood ever encountered.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset Relation.PivotClosure
variable {n : ℕ}

/-- **Original adjacency or an added undirected edge.** `Link E F a b` holds when `(a, b)`
is in `E` or `key a b` is in `F`; newly emitted pairs are stored only in increasing
orientation.

Source: representation of the graph augmented by a fill certificate. -/
def Link (E F : Edges n) (a b : Fin n) := (a, b) ∈ E ∨ key a b ∈ F

/-- **Collect all edges charged on the supplied suffix order.** `forced E []` is empty, and
`forced E (v :: q)` is the union of `star E T v`, where `T` is the set of vertices of `v :: q`,
with `forced E q`. For a full permutation the initial eliminated set is empty; for a tail its
complement is already eliminated.

Source: earlier-endpoint accounting by `star`. -/
def forced (E : Edges n) : List (Fin n) → Edges n
  | [] => ∅
  | v::q => star E (v::q).toFinset v ∪ forced E q

/-- **Endpoints of a charged pair in an undirected input.** Assume the edge relation
is stored symmetrically, as `input` does. Each charged pair has both endpoints in the
supplied suffix, is strictly increasing, and was absent in both orientations.

Source: only genuinely missing pairs are emitted at their first endpoint. -/
theorem endpoints {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E)
    {l e} (mem : e ∈ forced E l) :
    e.1 ∈ l ∧ e.2 ∈ l ∧ e.1 < e.2 ∧ e ∉ E ∧ (e.2, e.1) ∉ E := by
  induction l with
  | nil => simp [forced] at mem
  | cons v q ih =>
    rcases mem_union.mp mem with m|old
    · obtain ⟨x,inside,diff,_,missing,rfl⟩ := mem_star.mp m
      have mx := List.mem_toFinset.mp inside; have rev := fun h => missing (sym _ _ h)
      unfold key; split <;> simp_all; omega
    · obtain ⟨a,b,h⟩ := ih old; exact ⟨.tail _ a,.tail _ b,h⟩

private theorem key_out {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {v q} (fresh : v ∉ q)
    (x : Fin n) : key v x ∉ forced E q := by
  intro h; obtain ⟨a,b,_⟩ := endpoints sym h; unfold key at a b; split at a <;> simp_all

/-- **The head's incident edges in the completed suffix are exactly its current
restricted-path connections to later vertices.** If `E` is symmetric, `v` is not in `q` and
`x` is in `q`, then `Link E (forced E (v :: q)) v x` holds if and only if `v` and `x` are
joined by an `E`-walk whose internal vertices all lie outside `v :: q`.

Source: disjoint endpoint accounting and the restricted path invariant. -/
theorem link_head {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {v q x} (fresh : v ∉ q)
    (mx : x ∈ q) : Link E (forced E (v::q)) v x ↔
      Via (fun a b => (a, b) ∈ E) (univ \ (v::q).toFinset) v x := by
  have diff : x ≠ v := fun e => fresh (e ▸ mx)
  rw [Link,forced,mem_union]; constructor
  · rintro (edge|new|bad)
    · exact .edge edge
    · obtain ⟨y,_,_,path,_,eq⟩ := mem_star.mp new; obtain e|e := key_eq.mp eq <;> grind
    · exact (key_out sym fresh x bad).elim
  · intro path; by_cases e : (v, x) ∈ E
    · exact .inl e
    · exact .inr (.inl (mem_star.mpr ⟨x,List.mem_toFinset.mpr (.tail _ mx),diff,path,e,rfl⟩))

/-- **For two vertices still in the tail, recording the head's charges changes no
adjacency.** The statement only needs that neither vertex is the head.

Source: every charge in `star` has the current pivot as an endpoint. -/
theorem link_tail {E : Edges n} {v q a b} (av : a ≠ v) (bv : b ≠ v) :
    Link E (forced E (v::q)) a b ↔ Link E (forced E q) a b := by
  have no : key a b ∉ star E (v::q).toFinset v := by
    rintro m; obtain ⟨x,_,_,_,_,eq⟩ := mem_star.mp m; rcases key_eq.mp eq with h|h <;> grind
  simp only [Link,forced,mem_union,no,false_or]

/-- **Cardinality decomposes without double counting.** If `E` is symmetric and `v` is not
in `q`, then `forced E (v :: q)` has as many elements as `star E T v` and `forced E q`
together, where `T` is the set of vertices of `v :: q`.

Source: cardinality of disjoint union over consecutive elimination positions. -/
theorem count_cons {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {v q} (fresh : v ∉ q) :
    (forced E (v::q)).card = (star E (v::q).toFinset v).card + (forced E q).card := by
  rw [forced,card_union_of_disjoint]; apply disjoint_left.mpr; intro e m h
  obtain ⟨x,_,_,_,_,rfl⟩ := mem_star.mp m; exact key_out sym fresh _ h

end Cslib.Algorithms.Lean.MinimumFill
