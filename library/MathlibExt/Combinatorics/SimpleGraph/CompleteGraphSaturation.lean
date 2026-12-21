/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Saturation
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.Combinatorics.SetFamily.BollobasSetPairs
import Mathlib.Data.Nat.Choose.Basic

/-!
# The saturation number of a complete graph

For each missing edge choose a clique created by adding it. Its endpoints form a two-set, and
the vertices outside the chosen clique form the second set of a Bollobás pair. Every *other*
missing edge has an endpoint outside this clique. The uniform set-pairs inequality bounds the
number of missing edges. A clique joined to an independent set realizes the resulting bound.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma count_congr {G H : SimpleGraph V} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : G = H) : G.edgeFinset.card = H.edgeFinset.card := by
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
    congrArg (fun F : SimpleGraph V => Nat.card F.edgeSet) h

private lemma edge_partition (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  rw [← card_union_of_disjoint (G.disjoint_edgeFinset.mpr disjoint_compl_right),
    ← edgeFinset_sup]
  exact (count_congr (sup_compl_eq_top : G ⊔ Gᶜ = ⊤)).trans card_edgeFinset_top_eq_card_choose_two

-- The missing edges with both endpoints in T form a singleton.
private lemma witness (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hs : (completeGraph (Fin r)).IsSaturated G) (e : Sym2 V) (he : e ∈ Gᶜ.edgeFinset) :
    ∃ T : Finset V, T.card = r ∧ e.toFinset ⊆ T ∧
      ∀ f ∈ Gᶜ.edgeFinset, f.toFinset ⊆ T → f = e := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hne, hxy⟩ := (G.compl_adj x y).mp (mem_edgeFinset.mp he)
    have h := ((completeGraph (Fin r)).isSaturated_iff_missing_edge G).mp hs
    have hc := (cliqueFree_iff_free_top_fin (G := G)).mpr h.1
    have hnot := mt (cliqueFree_iff_free_top_fin (G := G ⊔ edge x y)).mp (h.2 x y hne hxy)
    obtain ⟨T, hT⟩ := not_forall_not.mp hnot
    have hx := hc.mem_of_sup_edge_isNClique hT
    have hy := hc.mem_of_sup_edge_isNClique (edge_comm x y ▸ hT)
    refine ⟨T, hT.card_eq, ?_, ?_⟩
    · simpa [Sym2.toFinset_mk_eq, insert_subset_iff] using And.intro hx hy
    · intro f
      induction f using Sym2.ind with
      | _ a b =>
        intro hf hab
        obtain ⟨hn, hm⟩ := (G.compl_adj a b).mp (mem_edgeFinset.mp hf)
        have both : a ∈ T ∧ b ∈ T := by simpa [Sym2.toFinset_mk_eq, insert_subset_iff] using hab
        have hadj := hT.isClique both.1 both.2 hn
        exact ((adj_edge ..).mp (hadj.resolve_left hm)).1.symm

private lemma missing_bound (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hs : (completeGraph (Fin r)).IsSaturated G) :
    Gᶜ.edgeFinset.card ≤ (2 + (Fintype.card V - r)).choose 2 := by
  classical
  let I := ↥Gᶜ.edgeFinset
  choose T hcard hsub hunique using fun i : I => witness G hs i.val i.property
  have bound := MathlibExt.Combinatorics.SetFamily.BollobasSetPairs.card_le_choose
    (univ : Finset I) (fun i => i.val.toFinset) (fun i => (T i)ᶜ) 2 (Fintype.card V - r)
    (fun i _ => Gᶜ.card_toFinset_mem_edgeFinset i)
    (fun i _ => by simp [card_compl, hcard])
    (fun i _ => disjoint_compl_right.mono_left (hsub i)) (by
      intro i _ j _ hne hd
      apply hne
      apply Subtype.ext
      apply hunique j i.val i.property
      intro v hv
      by_contra hn
      exact Finset.disjoint_left.mp hd hv (mem_compl.mpr hn))
  simpa [I] using bound

-- The complement of the extremizer is a complete graph supported on Sᶜ.
private def splitHost (S : Finset V) : SimpleGraph V :=
  ((⊤ : SimpleGraph ↥(Sᶜ : Finset V)).map (Function.Embedding.subtype _))ᶜ

private lemma split_adj (S : Finset V) (x y : V) :
    (splitHost S).Adj x y ↔ x ≠ y ∧ (x ∈ S ∨ y ∈ S) := by
  classical
  rw [splitHost, compl_adj, map_adj]
  simp only [top_adj, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    by_contra! hn
    exact h ⟨⟨x, mem_compl.mpr hn.1⟩, ⟨y, mem_compl.mpr hn.2⟩,
      fun e => hne (congrArg Subtype.val e), rfl, rfl⟩
  · rintro ⟨hne, hx | hy⟩ <;> refine ⟨hne, ?_⟩ <;> rintro ⟨a, b, _, rfl, rfl⟩
    · exact (mem_compl.mp a.property) hx
    · exact (mem_compl.mp b.property) hy

private lemma split_saturated (S : Finset V) :
    (completeGraph (Fin (S.card + 2))).IsSaturated (splitHost S) := by
  classical
  apply (isSaturated_iff_missing_edge ..).mpr
  constructor
  · apply CliqueFree.free_top_fin
    intro T hT
    have hdiff : (T \ S).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have h := ((split_adj S a b).mp (hT.isClique (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hne)).2
      exact h.elim (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
    have hcount := card_sdiff_add_card_inter T S
    have hinter := card_le_card (inter_subset_right (s₁ := T) (s₂ := S))
    have := hT.card_eq
    omega
  · intro x y hne hmiss
    have hxy : x ∉ S ∧ y ∉ S := by simpa [split_adj, hne] using hmiss
    apply mt (cliqueFree_iff_free_top_fin.mpr)
    apply IsNClique.not_cliqueFree (s := insert x (insert y S))
    let H := splitHost S ⊔ edge x y
    have base : H.IsClique (S : Set V) := fun _ hu _ _ hn =>
      Or.inl ((split_adj ..).2 ⟨hn, Or.inl hu⟩)
    have cy : H.IsClique (insert y (S : Set V)) := base.insert fun v hv hn =>
      Or.inl ((split_adj ..).2 ⟨hn, Or.inr hv⟩)
    refine ⟨?_, by simp [card_insert_of_notMem, hxy.1, hxy.2, hne]⟩
    rw [coe_insert, coe_insert]
    apply cy.insert
    rintro v (rfl | hv) hn
    · exact Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hn⟩)
    · exact Or.inl ((split_adj ..).2 ⟨hn, Or.inr hv⟩)

private lemma split_count (S : Finset V) [DecidableRel (splitHost S).Adj] :
    (splitHost S).edgeFinset.card =
      (Fintype.card V).choose 2 - (Fintype.card V - S.card).choose 2 := by
  classical
  have h := edge_partition (splitHost S)
  have hcomp : (splitHost S)ᶜ = (⊤ : SimpleGraph ↥(Sᶜ : Finset V)).map
      (Function.Embedding.subtype _) := compl_compl _
  have hc : (splitHost S)ᶜ.edgeFinset.card = (Fintype.card V - S.card).choose 2 := by
    rw [count_congr hcomp, card_edgeFinset_map, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_coe, card_compl]
  omega

private lemma sat_count {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    (completeGraph (Fin r)).sat n = n.choose 2 - (n - r + 2).choose 2 := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show r - 2 ≤ univ.card by simpa using (by omega : r - 2 ≤ n))
  have hr' : S.card + 2 = r := by omega
  have hs := split_saturated S
  rw [hr'] at hs
  have hc := split_count S
  simp only [Fintype.card_fin, hS, show n - (r - 2) = n - r + 2 by omega] at hc
  apply le_antisymm ((sat_le_card_of_isSaturated _ n _ hs).trans hc.le)
  obtain ⟨F, dec, hf, he⟩ := (completeGraph (Fin r)).exists_isSaturated_card_eq_sat n
    ⟨_, splitHost S, inferInstance, hs, rfl⟩
  let := dec
  have hm := missing_bound F hf
  have htotal := edge_partition F
  simp only [Fintype.card_fin] at hm htotal
  rw [Nat.add_comm 2] at hm
  omega

private lemma count_identity (m k : ℕ) :
    (m + k).choose 2 + (k + 1).choose 2 = (m + k) * k + m.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ' (m+k) 1, Nat.choose_succ_succ' (k+1) 1]
    simp only [Nat.choose_one_right, Nat.reduceAdd] at *
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- **Saturation number of a clique.** For $2\le r\le n$, the fewest edges in an $n$-vertex
$K_r$-free simple graph in which adding any missing edge creates a copy of $K_r$ is
$n(r-2)-\binom{r-1}{2}$, equivalently $\binom n2-\binom{n-r+2}{2}$.

Source: P. Erdős, A. Hajnal and J. W. Moon, *A problem in graph theory*,
[Theorem 1 and equation (2), pp. 1108–1109](https://users.renyi.hu/~p_erdos/1964-02.pdf#page=2).
This is the edge-count conclusion for clique-free saturated hosts; the paper also characterizes
minimizers up to isomorphism. -/
public theorem sat_completeGraph {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    (completeGraph (Fin r)).sat n = n * (r - 2) - (r - 1).choose 2 ∧
      (completeGraph (Fin r)).sat n = n.choose 2 - (n - r + 2).choose 2 := by
  have h := count_identity (n - r + 2) (r - 2)
  rw [show n - r + 2 + (r - 2) = n by omega, show r - 2 + 1 = r - 1 by omega] at h
  have hs := sat_count hr hn
  constructor
  · omega
  · exact hs

/-- **A split graph attaining the clique saturation number.** Let $2\le r\le n$, and select
$r-2$ of the $n$ labelled vertices. Join distinct vertices exactly when at least one is selected.
The resulting graph is $K_r$-saturated and has the minimum possible number of edges.

Source: P. Erdős, A. Hajnal and J. W. Moon, *A problem in graph theory*,
[construction, p. 1107; Theorem 1 and (2), pp. 1108–1109](https://users.renyi.hu/~p_erdos/1964-02.pdf#page=1).
This gives the extremizing construction, not the uniqueness assertion. -/
public theorem isSaturated_split_of_adj {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (S : Finset (Fin n)) (hS : S.card = r - 2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x ∈ S ∨ y ∈ S)) :
    (completeGraph (Fin r)).IsSaturated G ∧ G.edgeFinset.card = (completeGraph (Fin r)).sat n := by
  classical
  have he : G = splitHost S := by ext x y; rw [hG, split_adj]
  have hs := split_saturated S
  rw [show S.card + 2 = r by omega, ← he] at hs
  refine ⟨hs, (count_congr he).trans ?_⟩
  rw [split_count, Fintype.card_fin, hS, show n - (r - 2) = n - r + 2 by omega, sat_count hr hn]

end SimpleGraph
