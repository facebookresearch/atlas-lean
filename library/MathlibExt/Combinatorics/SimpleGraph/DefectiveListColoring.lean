/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice

/-!
# Defective list colorings with local defect allowances

Minimize the number of monochromatic edges minus the sum of the allowances selected by the
vertices. This is integer-valued and the space of list assignments is finite, even if the
ambient palette is infinite. Recoloring changes only edges incident to the recolored vertex.
-/

namespace SimpleGraph

open Finset

variable {V C : Type*}

/-- **Defective list coloring.** Each vertex selects a color from its own finite list. If $v$
selects color $a$, at most $d(v,a)$ of its neighbors may also select $a$. Allowances outside
the vertex's list do not enter the condition. The graph and palette need not be finite.

Source: M. Fuchs and F. Kuhn, *List Defective Colorings: Distributed Algorithms and Applications*,
[Definition 1, p. 22:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol281-disc2023/LIPIcs.DISC.2023.22/LIPIcs.DISC.2023.22.pdf#page=4),
undirected case. -/
@[expose] public def IsDefectiveListColoring (G : SimpleGraph V) (L : V → Finset C)
    (d : V → C → ℕ) (c : V → C) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ v, Set.encard {w | G.Adj v w ∧ c w = c v} ≤ d v (c v)

private def monoGraph (G : SimpleGraph V) (c : V → C) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c w = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private noncomputable def load (G : SimpleGraph V) (c : V → C) (v : V) (a : C) : ℕ :=
  Set.ncard {w | G.Adj v w ∧ c w = a}

private lemma erase_count [Finite V] (H : SimpleGraph V) (v : V) :
    (H.deleteIncidenceSet v).edgeSet.ncard + (H.neighborSet v).ncard = H.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  rw [edgeSet_deleteIncidenceSet, H.ncard_neighborSet, ← H.ncard_incidenceSet]
  exact Set.ncard_sdiff_add_ncard_of_subset (H.incidenceSet_subset v)

private lemma recolor [Finite V] (G : SimpleGraph V) {c c' : V → C} {v : V}
    (same : ∀ w ≠ v, c' w = c w) :
    (monoGraph G c').edgeSet.ncard + load G c v (c v) =
      (monoGraph G c).edgeSet.ncard + load G c v (c' v) := by
  have del : (monoGraph G c').deleteIncidenceSet v = (monoGraph G c).deleteIncidenceSet v := by
    ext x y
    simp only [deleteIncidenceSet_adj, monoGraph]
    grind only
  have neighbors : (monoGraph G c').neighborSet v = {w | G.Adj v w ∧ c w = c' v} := by
    ext w; change (G.Adj v w ∧ c' w = c' v) ↔ _
    by_cases hw : w = v
    · subst w; simp
    · simp [same w hw]
  have old := erase_count (monoGraph G c) v
  have new := erase_count (monoGraph G c') v
  rw [del, neighbors] at new
  change _ + load G c v (c v) = _ at old
  change _ + load G c v (c' v) = _ at new
  omega

private noncomputable def potential [Fintype V] (G : SimpleGraph V) (d : V → C → ℕ)
    (c : V → C) : ℤ := ((monoGraph G c).edgeSet.ncard : ℤ) - ∑ v, (d v (c v) : ℤ)

private lemma potential_change [Fintype V] (G : SimpleGraph V) (d : V → C → ℕ) {c c' : V → C}
    {v : V} (same : ∀ w ≠ v, c' w = c w) :
    potential G d c' - potential G d c = ((load G c v (c' v) : ℤ) - d v (c' v)) -
      ((load G c v (c v) : ℤ) - d v (c v)) := by
  classical
  have h := recolor G same
  have hsum : ∑ w, ((d w (c' w) : ℤ) - d w (c w)) = (d v (c' v) : ℤ) - d v (c v) := by
    exact sum_eq_single v (fun w _ hw => by rw [same w hw, sub_self]) (by simp)
  rw [sum_sub_distrib] at hsum
  unfold potential
  omega

private lemma load_sum_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → C) (v : V) (s : Finset C) :
    ∑ a ∈ s, load G c v a ≤ G.degree v := by
  classical
  have eq (a) : load G c v a = ((G.neighborFinset v).filter fun w => c w = a).card := by
    rw [load, Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter (G.neighborFinset v) s c]
  exact (card_filter_le ..).trans_eq (G.card_neighborFinset_eq_degree v)

/-- **Existence of a defective list coloring with local allowances.** In a finite simple graph,
if $\sum_{a\in L(v)}(d(v,a)+1)>\deg(v)$ at every vertex, there is an assignment $c(v)\in L(v)$
with at most $d(v,c(v))$ same-colored neighbors at each $v$. The palette need not be finite.

Source: M. Fuchs and F. Kuhn, *List Defective Colorings: Distributed Algorithms and Applications*,
[Lemma A.1, p. 33 of the full version](https://arxiv.org/pdf/2304.09666v3#page=33),
which credits the potential argument for common lists and uniform defect to L. Lovász (1966). -/
public theorem exists_defectiveListColoring [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (d : V → C → ℕ) (h : ∀ v, G.degree v < ∑ a ∈ L v, (d v a + 1)) :
    ∃ c, G.IsDefectiveListColoring L d c := by
  classical
  have hn (v) : (L v).Nonempty := by
    by_contra! he; have hv := h v; simp [he] at hv
  let A := (v : V) → ↥(L v)
  let : Nonempty A := ⟨fun v => ⟨(hn v).choose, (hn v).choose_spec⟩⟩
  let colors (f : A) (v : V) := (f v).val
  obtain ⟨f, low⟩ := Finite.exists_min (fun f : A => potential G d (colors f))
  let c := colors f
  refine ⟨c, fun v => (f v).property, fun v => ?_⟩
  rw [← Set.coe_ncard_eq_encard, Nat.cast_le]
  change load G c v (c v) ≤ d v (c v)
  obtain ⟨a, ha, ok⟩ : ∃ a ∈ L v, load G c v a ≤ d v a := by
    by_contra! bad
    have all := sum_le_sum (s := L v) (fun a ha => Nat.succ_le_iff.mpr (bad a ha))
    exact (h v).not_ge (all.trans (load_sum_le c v (L v)))
  let g : A := Function.update f v ⟨a, ha⟩
  have same (w) (hw : w ≠ v) : colors g w = c w := by simp [g, colors, c, hw]
  have eq : colors g v = a := by simp [colors, g]
  have step := potential_change G d same
  rw [eq] at step
  have min : potential G d c ≤ potential G d (colors g) := low g
  omega

/-- **Sharp defective list coloring threshold for a clique.** For a complete graph on $n$
vertices with the same list $L$ and defect allowances $d(a)$ at every vertex, a defective list
coloring exists if and only if $n\le\sum_{a\in L}(d(a)+1)$.

Source: M. Fuchs and F. Kuhn, *List Defective Colorings: Distributed Algorithms and Applications*,
[Lemma A.1 and the following sharpness example, p. 33](https://arxiv.org/pdf/2304.09666v3#page=33).
The example treats total capacity $n-1$; the equivalence here includes every smaller capacity. -/
public theorem exists_defectiveListColoring_top_iff (V : Type*) [Fintype V] (L : Finset C)
    (d : C → ℕ) : (∃ c, (⊤ : SimpleGraph V).IsDefectiveListColoring (fun _ => L) (fun _ => d) c) ↔
      Fintype.card V ≤ ∑ a ∈ L, (d a + 1) := by
  classical
  constructor
  · rintro ⟨c, hL, hc⟩
    rw [← card_univ, card_eq_sum_card_fiberwise (f := c) (t := L) (fun v _ => hL v)]
    apply sum_le_sum; intro a _
    let T := univ.filter fun v => c v = a
    rcases T.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · change T.card ≤ _; simp [he]
    have hva : c v = a := (mem_filter.mp hv).2
    have eq : {w | (⊤ : SimpleGraph V).Adj v w ∧ c w = c v} = (T.erase v : Finset V) := by
      ext w; simp [T, hva, ne_comm, and_comm]
    have bound := hc v
    rw [eq, ← Set.coe_ncard_eq_encard, Set.ncard_coe_finset, Nat.cast_le, hva] at bound
    change T.card ≤ _
    exact (card_erase_add_one hv) ▸ Nat.succ_le_succ bound
  · intro h; apply exists_defectiveListColoring
    intro v
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [complete_graph_degree]; exact (Nat.sub_lt hn Nat.zero_lt_one).trans_le h

end SimpleGraph
