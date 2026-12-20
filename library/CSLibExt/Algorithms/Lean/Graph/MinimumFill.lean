/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Encoding

/-!
# An exact minimum-fill elimination order and edge augmentation

Return a minimum number of missing undirected edges, the actual original-ID edges to
insert, and a perfect elimination order for the resulting simple graph. Later-neighbor
cliques must hold in that final graph. This is minimum cardinality, not just an
inclusion-minimal triangulation or minimum maximum elimination width.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset Relation.PivotClosure MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

private def orient (p : ℕ × ℕ) := if p.1 ≤ p.2 then p else p.swap

-- The competitor may list either direction; normalizing its entries cannot increase their
-- number, and it must contain every originally missing pair forced by the order.
/-- **Lower bound against any augmentation supporting a fixed full order.** For every list
`A` of pairs and every ordering `l` of all vertices that is perfect for `GraphAug i A`, the
number of pairs `forced (input i) l` charges along `l` is at most the length of `A`.

Source: `forced_le` applied to the actual `MinimumFillIn.GraphAug` and normalized IDs. -/
theorem order_lower (i : MinimumFillInInstance) (A : List (ℕ × ℕ)) {l : List (Fin i.1)}
    (perm : l.Perm (List.finRange i.1)) (ok : Perfect (GraphAug i A).Adj l) :
    (forced (input i) l).card ≤ A.length := by
  let F := forced (input i) l; let H := GraphAug i A; have ls := lists_univ.mpr perm
  have req : ∀ e ∈ F, H.Adj e.1 e.2 := by
    apply forced_le (input_sym i) (fun _ _ h => H.adj_symm h) ls.1 ok
    intro a _ b _ diff path; rw [ls.2,sdiff_self] at path
    have path := via_empty.mp path
    have edge := (mem_filter.mp path).2.2; exact (aug_adj ..).mpr ⟨diff,by tauto⟩
  let N := (A.map orient).toFinset
  have sub : F.image raw ⊆ N := by
    intro z m; obtain ⟨⟨a,b⟩,f,rfl⟩ := mem_image.mp m
    obtain ⟨_,_,lt,no,_⟩ := endpoints (input_sym i) f
    have h := ((aug_adj ..).mp (req _ f)).2; have ne : a ≠ b := ne_of_lt lt
    have absent : raw (a, b) ∉ i.2.1 ∧ raw (b, a) ∉ i.2.1 := by simpa [input,ne] using no
    rcases h with old|old|yes|rev
    · exact (absent.1 old).elim
    · exact (absent.2 old).elim
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,yes,by simp [orient,raw,Nat.le_of_lt lt]⟩)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,rev,by
        simp [orient,raw,Nat.not_le_of_lt lt]⟩)
  calc F.card = (F.image raw).card := (card_image_of_injective _ (by
         rintro ⟨a,b⟩ ⟨x,y⟩ e
         exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2))).symm
       _ ≤ N.card := card_le_card sub
       _ ≤ A.length := by simpa [N] using (List.toFinset_card_le (A.map orient))

/-- **Optimal score, vertex order and actual fill edges**, using the repository's edge-list
convention. For an instance with `n` vertices, `solve i` returns the score `k` and order `l` that
the table `layer (input i) n` stores for the full vertex set (or `(0, [])` if there is none),
together with the edge list `serialize (forced (input i) l)`.

Source: Wikipedia, *Chordal completion*, minimum fill and elimination,
https://en.wikipedia.org/wiki/Chordal_completion; subset optimization proved here. -/
@[expose] def solve (i : MinimumFillInInstance) : ℕ × List (Fin i.1) × List (ℕ × ℕ) :=
  let E := input i
  let (k, l) := ((layer E i.1).lookup univ).getD (0,[])
  (k,l,serialize (forced E l))

/-- **The reported augmentation attains the true minimum and makes the original graph
chordal.** Let `solve i = (k, l, A)` for an instance with `n` vertices. Then `l` lists each
vertex exactly once; `A` has no repeated entries and exactly `k` entries; every `(u, v)` in
`A` has $u,v<n$, $u\ne v$, `(v, u)` not in `A`, and neither `(u, v)` nor `(v, u)` in the edge
list of `i`. The order `l` is perfect for `GraphAug i A` (the later neighbours of each vertex
are pairwise adjacent), `GraphAug i A` is chordal, and $k\le |D|$ for every list `D` and every
ordering `q` of all vertices that is perfect for `GraphAug i D`.

Source: subset DP optimality, `order_lower`, and the existing perfect-elimination API. -/
theorem solve_spec (i : MinimumFillInInstance) :
    let (k,l,A) := solve i
    l.Perm (List.finRange i.1) ∧ A.Nodup ∧ A.length = k ∧
      (∀ e ∈ A, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ A ∧
        e ∉ i.2.1 ∧ (e.2, e.1) ∉ i.2.1) ∧
      Perfect (GraphAug i A).Adj l ∧ (GraphAug i A).IsChordal ∧
      ∀ D q, q.Perm (List.finRange i.1) → Perfect (GraphAug i D).Adj q → k ≤ D.length := by
  let E := input i; let row := ((layer E i.1).lookup univ).getD (0,[])
  have best : Best E univ row := layer_best E (input_sym i) _ _ (by simp)
  let l := row.2; let A := serialize (forced E l); have order := lists_univ.mp best.1
  have perfect : Perfect (GraphAug i A).Adj l := by
    have eq : (GraphAug i A).Adj = Link E (forced E l) := by
      funext a b; exact propext (aug_forced ..)
    rw [eq]; exact forced_perfect (input_sym i) best.1.1
  obtain ⟨nd,len,_⟩ := serialize_spec (forced E l)
  exact ⟨order,nd,len.trans best.2.1,legal i l,perfect,chordal_of_order _ order perfect,
    fun D q pp pe => (best.2.2 _ (lists_univ.mpr pp)).trans (order_lower _ D pp pe)⟩

/-- **Exact equivalence to the repository's existing `MinimumFillInFeasible`.** For every
instance $(n, E, K)$, the score returned by `solve` is at most $K$ if and only if the instance
is feasible (`MinimumFillInFeasible`); well-formedness is not assumed.

Source: unchanged `CSLibExt/Complexity/NPComplete/MinimumFillInDefs.lean`. -/
theorem budget_iff (i : MinimumFillInInstance) : (solve i).1 ≤ i.2.2 ↔ MinimumFillInFeasible i := by
  obtain ⟨perm,nd,len,law,ok,_,lower⟩ := solve_spec i; constructor
  · intro le; refine ⟨_,perm,_,nd,len.le.trans le,?_,?_⟩
    · intro e m; obtain ⟨a,b,c,d,p,q⟩ := law _ m; exact ⟨a,b,c,d,q,p⟩
    · intro v a b diff va vb; have mem (x : Fin i.1) := perm.mem_iff.mpr (List.mem_finRange x)
      exact (perfect_iff _ _ (lists_univ.mpr perm).1).mp ok v (mem v) a (mem a) b (mem b) diff va vb
  · rintro ⟨q,qp,D,_,bound,_,pe⟩; apply (lower D q qp _).trans bound
    apply (perfect_iff _ _ (lists_univ.mpr qp).1).mpr
    exact fun v _ a _ b _ => pe v a b

end Cslib.Algorithms.Lean.MinimumFill
