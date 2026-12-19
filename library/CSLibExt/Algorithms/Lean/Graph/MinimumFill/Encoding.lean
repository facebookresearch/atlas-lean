/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Positions

/-!
# Original edge-list input and canonically oriented output

The existing feasibility predicate permits either orientation of an undirected edge
but forbids reversal duplicates. The output always uses increasing endpoint IDs. The
lower bound does not assume the competitor chooses that orientation: normalize its
pairs before comparing cardinalities.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
variable {n : ℕ}

/-- **Original numeric endpoints of one bounded pair.**

Source: transport to `MinimumFillInInstance` edge-list representation. -/
@[expose] def raw (p : Fin n × Fin n) : ℕ × ℕ := (p.1.val, p.2.val)

private theorem raw_inj : Function.Injective (@raw n) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ e; exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2)

/-- **Read all original undirected adjacencies into a finite matrix.** Both
orientations represent the same edge. Consistently with `GraphAug`, loops do not give
adjacent vertices and endpoint IDs outside the domain supply no edge.

Source: repository `MinimumFillIn.GraphAug` and `Cslib.Complexity.Karp.edgeGraph`. -/
@[expose] def input (i : MinimumFillInInstance) : Edges i.1 :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ (raw p ∈ i.2.1 ∨ raw p.swap ∈ i.2.1))

/-- **Input adjacencies agree in either direction.**

Source: symmetry of the undirected edge-list representation. -/
theorem input_sym (i : MinimumFillInInstance) (a b) (m : (a, b) ∈ input i) : (b, a) ∈ input i := by
  simpa [input,ne_comm,or_comm] using m

/-- **Serialize a bounded edge set without duplicating any pair.** The enumeration is
in the original row-major vertex order, independent of proof or choice data.

Source: filtering the finite product of original vertex ranges. -/
@[expose] def serialize (F : Edges n) :=
  ((((List.finRange n) ×ˢ (List.finRange n)).filter (fun p => p ∈ F)).map raw)

/-- **Serialization preserves the actual count and is duplicate-free.** `serialize F` has no
repeated entries, has as many entries as `F` has elements, and contains `e` exactly when
`e = raw p` for some `p` in `F`.

Source: nodup product enumeration and injective original-ID conversion. -/
theorem serialize_spec (F : Edges n) : (serialize F).Nodup ∧ (serialize F).length = F.card ∧
    ∀ e, e ∈ serialize F ↔ ∃ p ∈ F, raw p = e := by
  let ls := ((List.finRange n) ×ˢ (List.finRange n)).filter (fun p => p ∈ F)
  have nd : ls.Nodup := ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _
  have mem (p) : p ∈ ls ↔ p ∈ F := by obtain ⟨a,b⟩ := p; simp [ls,List.mem_product]
  have eq : ls.toFinset = F := by ext p; simp [mem]
  exact ⟨nd.map raw_inj,by
    change (ls.map raw).length = _; rw [List.length_map,← eq,List.toFinset_card_of_nodup nd],
    fun e => by change e ∈ ls.map raw ↔ _; simp only [List.mem_map,mem]⟩

/-- **Adjacency in the literal augmented graph.** Vertices `a` and `b` are adjacent in
`GraphAug i A` if and only if $a\ne b$ and one of the numeric pairs `(a, b)` and `(b, a)` lies
in the edge list of `i` or in `A`.

Source: `SimpleGraph.fromRel_adj` unfolded in `MinimumFillIn.GraphAug`. -/
theorem aug_adj (i : MinimumFillInInstance) (A : List (ℕ × ℕ)) (a b : Fin i.1) :
    (GraphAug i A).Adj a b ↔ a ≠ b ∧ (raw (a, b) ∈ i.2.1 ∨ raw (b, a) ∈ i.2.1 ∨
      raw (a, b) ∈ A ∨ raw (b, a) ∈ A) := by
  simp [GraphAug,Cslib.Complexity.Karp.edgeGraph,SimpleGraph.fromRel_adj,raw]; tauto

/-- **A serialized forced set puts exactly its certified links in `GraphAug`.** For every
list `l` of vertices, adjacency in `GraphAug i (serialize (forced (input i) l))` is
`Link (input i) (forced (input i) l)`.

Source: positional edge membership, canonical orientation, and `aug_adj`. -/
theorem aug_forced (i : MinimumFillInInstance) (l : List (Fin i.1)) (a b : Fin i.1) :
    (GraphAug i (serialize (forced (input i) l))).Adj a b ↔
      Link (input i) (forced (input i) l) a b := by
  let E := input i; let F := forced E l
  have mem (u v : Fin i.1) : raw (u, v) ∈ serialize F ↔ (u, v) ∈ F := by
    rw [(serialize_spec F).2.2]; constructor
    · rintro ⟨p,m,eq⟩; exact raw_inj eq ▸ m
    · exact fun m => ⟨_,m,rfl⟩
  have up (u v : Fin i.1) (m : (u, v) ∈ F) : u < v := (endpoints (input_sym i) m).2.2.1
  rw [aug_adj]; change (_ ∧ (_ ∨ _ ∨ raw (a, b) ∈ serialize F ∨ raw (b, a) ∈ serialize F)) ↔ _
  rw [mem,mem]; change _ ↔ ((a, b) ∈ input i ∨ key a b ∈ F)
  simp only [input,mem_filter,mem_univ,true_and,Prod.swap_prod_mk,key]; split <;> grind

/-- **Each emitted numeric pair is in bounds, nonreversed and absent initially.** For an instance
with `n` vertices and every list `l` of vertices, each `(u, v)` in `serialize (forced (input i) l)`
has $u,v<n$, $u\ne v$, `(v, u)` not in that list, and neither `(u, v)` nor `(v, u)` in the edge list
of `i`.

Source: structural endpoint invariants for the certified augmentation. -/
theorem legal (i : MinimumFillInInstance) (l : List (Fin i.1)) :
    let A := serialize (forced (input i) l)
    ∀ e ∈ A, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ A ∧
        e ∉ i.2.1 ∧ (e.2, e.1) ∉ i.2.1 := by
  dsimp only; intro e m; obtain ⟨⟨a,b⟩,inF,rfl⟩ := (serialize_spec _).2.2 _ |>.mp m
  obtain ⟨_,_,lt,missing,_⟩ := endpoints (input_sym i) inF
  have ne : a ≠ b := ne_of_lt lt
  have eq : raw (a, b) ∉ i.2.1 ∧ raw (b, a) ∉ i.2.1 := by simpa [input,ne] using missing
  refine ⟨a.isLt,b.isLt,Nat.ne_of_lt lt,?_,eq.1,eq.2⟩
  intro rev; obtain ⟨p,hm,e⟩ := (serialize_spec _).2.2 _ |>.mp rev
  have same : p = (b, a) := raw_inj e; subst p
  exact (not_lt_of_gt lt) (endpoints (input_sym i) hm).2.2.1

end Cslib.Algorithms.Lean.MinimumFill
