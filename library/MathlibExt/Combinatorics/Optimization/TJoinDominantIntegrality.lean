/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.TJoinDominant
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Hull
import MathlibExt.Combinatorics.Graph.TJoinCutParity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Edmonds–Johnson theorem on the `T`-join dominant

In a finite loopless edge-indexed multigraph, the `T`-join dominant is the convex hull of the
indicator vectors of the edge sets that are `T`-joins, plus the nonnegative orthant. For
nonnegative edge costs and a vertex set `T` that has a `T`-join, the minimum cost of a `T`-join is
therefore the minimum over the dominant, and it is also the maximum total weight of a fractional
packing of `T`-odd cuts.

The proof is derived here and uses no matching algorithm. Suppose that the costs are nonnegative
and that the minimum cost of a `T`-join is positive. Take a cheapest edge set `K` whose odd-degree
vertices are `T ∆ ({x} ∆ {v})` for some vertices `x` and `v`, and let `S` be the set of vertices
that edges of cost zero join to `v`. Exchanging edges between `K` and a cheapest `T`-join shows
that `S` is `T`-odd, that every edge leaving `S` has positive cost, and that every cheapest
`T`-join leaves `S` exactly once. Hence the weight of `S` can be raised in any packing that is not
yet optimal, and a compactness argument yields an optimal packing. The description of the dominant
follows by strictly separating a point from a closed convex set.
-/

public section

namespace MathlibExt.Combinatorics.Optimization.TJoin

open Finset
open SimpleGraph (EdgeIndexedMultigraph)
open ConstrainedForest (cutEdges)
open scoped symmDiff Pointwise Topology

/-- **Fractional packings of `T`-odd cuts.** In a loopless multigraph with finitely many vertices,
let `c` assign a real number to each edge. A packing assigns a nonnegative real weight to each
`T`-odd vertex set so that, for each edge `e`, the weights of the `T`-odd sets whose cut contains
`e` sum to at most `c e`. -/
@[expose] noncomputable def tCutPackings {V E : Type*} [Fintype V] [DecidableEq V]
    (M : EdgeIndexedMultigraph V E) (T : Finset V) (c : E → ℝ) :
    Set ({S : Finset V // IsTOdd T S} → ℝ) := by
  classical
  exact {z | (∀ S, 0 ≤ z S) ∧
    ∀ e, ∑ S, (if M.ends e ∈ cutEdges M.underlying S.1 then z S else 0) ≤ c e}

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (M : EdgeIndexedMultigraph V E)

/-- The vertices incident with an odd number of edges of an edge set `J`. -/
private noncomputable abbrev oddVerts (J : Finset E) : Finset V :=
  oddDegreeVertices (multisetGraph M J.val)

private theorem mem_oddDegreeVertices_iff (J : Multiset E) (v : V) :
    v ∈ oddDegreeVertices (multisetGraph M J) ↔ Odd (J.filter fun e ↦ v ∈ M.ends e).card := by
  let _ : DecidablePred fun e : ↥J ↦ (multisetGraph M J).Inc v e :=
    fun e ↦ inferInstanceAs (Decidable (v ∈ M.ends (e : E)))
  have h : (J.filter fun e ↦ v ∈ M.ends e).card = (multisetGraph M J).degree v := by
    rw [← (multisetGraph M J).filter_inc_card v]
    conv_lhs => rw [← Multiset.map_univ_coe J]
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  simp [oddDegreeVertices, h]

private theorem odd_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Odd (A ∆ B).card ↔ (Odd A.card ↔ ¬Odd B.card) := by
  have h := card_union_of_disjoint (disjoint_sdiff_sdiff (x := A) (y := B))
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm] at hB
  rw [← Finset.symmDiff_def] at h
  simp only [Nat.odd_iff]
  omega

private theorem oddVerts_symmDiff (A B : Finset E) :
    oddVerts M (A ∆ B) = oddVerts M A ∆ oddVerts M B := by
  ext v
  have h : (A ∆ B).filter (fun e ↦ v ∈ M.ends e) =
      A.filter (fun e ↦ v ∈ M.ends e) ∆ B.filter (fun e ↦ v ∈ M.ends e) := by
    ext e
    simp only [mem_filter, mem_symmDiff]
    tauto
  rw [mem_symmDiff, mem_oddDegreeVertices_iff, mem_oddDegreeVertices_iff, mem_oddDegreeVertices_iff]
  change Odd ((A ∆ B).filter fun e ↦ v ∈ M.ends e).card ↔
    Odd (A.filter fun e ↦ v ∈ M.ends e).card ∧ ¬Odd (B.filter fun e ↦ v ∈ M.ends e).card ∨
    Odd (B.filter fun e ↦ v ∈ M.ends e).card ∧ ¬Odd (A.filter fun e ↦ v ∈ M.ends e).card
  rw [h, odd_card_symmDiff]
  tauto

omit [DecidableEq V] in
private theorem oddVerts_empty : oddVerts M ∅ = ∅ := by
  classical
  have h := oddVerts_symmDiff M ∅ ∅
  simpa using h

private theorem oddVerts_singleton {e : E} {a b : V} (he : M.ends e = s(a, b)) :
    oddVerts M {e} = {a} ∆ {b} := by
  have hab : a ≠ b := by rintro rfl; exact M.loopless e a he
  ext v
  rw [mem_oddDegreeVertices_iff]
  change Odd (({e} : Finset E).filter fun e ↦ v ∈ M.ends e).card ↔ _
  rw [filter_singleton, he]
  by_cases ha : v = a <;> by_cases hb : v = b <;> simp_all [mem_symmDiff]

omit [DecidableEq E] in
private theorem crosses_iff (S : Finset V) (e : E) :
    M.ends e ∈ cutEdges M.underlying S ↔ ∃ a ∈ S, ∃ b ∉ S, M.ends e = s(a, b) := by
  classical
  rw [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset]
  refine and_iff_right_of_imp ?_
  rintro ⟨a, -, b, -, he⟩
  rw [he, SimpleGraph.mem_edgeSet]
  exact M.underlying_adj.mpr ⟨e, he⟩

/-- With finitely many vertices and edges, if no edge of `F` leaves the vertex set `S`, then `S`
does not contain an odd number of the vertices of odd degree in `F`. -/
private theorem not_odd_of_not_crosses [Finite E] {F : Finset E} {S : Finset V}
    (h : ∀ e ∈ F, M.ends e ∉ cutEdges M.underlying S) : ¬Odd (S ∩ oddVerts M F).card := by
  classical
  let _ := Fintype.ofFinite E
  intro hodd
  have hc := (tJoin_mem_dominant M (oddVerts M F) F.val rfl).1 S hodd
  rw [Multiset.filter_eq_nil.mpr h] at hc
  simp at hc

/-- With finitely many vertices and edges, let `F` be an edge set whose odd-degree vertices are
`x ∉ S` and `v ∈ S`. Then the odd-degree vertices of some part of `F` are `x` and a vertex of `S`,
and exactly one edge of that part leaves `S`. -/
private theorem exists_join_crossing_once [Finite E] {F : Finset E} {S : Finset V} {x v : V}
    (hx : x ∉ S) (hv : v ∈ S) (hF : oddVerts M F = {x} ∆ {v}) :
    ∃ a ∈ S, ∃ P ⊆ F, oddVerts M P = {x} ∆ {a} ∧
      (P.filter fun e ↦ M.ends e ∈ cutEdges M.underlying S).card = 1 := by
  classical
  -- The vertices joined to `x` by a part of `F` with no edge at `S`.
  let R : Finset V := univ.filter fun r ↦ ∃ P ⊆ F, (∀ e ∈ P, ∀ s ∈ S, s ∉ M.ends e) ∧
    oddVerts M P = {x} ∆ {r}
  have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, ∅, empty_subset _, by simp, by
    rw [oddVerts_empty, symmDiff_self]; rfl⟩
  have hdisj {s : V} (hs : s ∈ S) : s ∉ R := by
    intro hr
    obtain ⟨P, -, hav, hP⟩ := (mem_filter.mp hr).2
    have hs' : s ∈ oddVerts M P := by
      rw [hP, mem_symmDiff]
      exact Or.inr ⟨mem_singleton_self s, fun h ↦ hx (mem_singleton.mp h ▸ hs)⟩
    rw [mem_oddDegreeVertices_iff, Multiset.filter_eq_nil.mpr fun e he ↦ hav e he s hs] at hs'
    simp at hs'
  by_contra! hno
  refine not_odd_of_not_crosses M (F := F) (S := R) (fun e he hc ↦ ?_) ?_
  · obtain ⟨r, hr, b, hb, hends⟩ := (crosses_iff M R e).mp hc
    obtain ⟨P, hPF, hav, hP⟩ := (mem_filter.mp hr).2
    have hrS : r ∉ S := fun h ↦ hdisj h hr
    have hsub : P ∆ {e} ⊆ F := symmDiff_subset_union.trans
      (union_subset hPF (singleton_subset_iff.mpr he))
    have hbd : oddVerts M (P ∆ {e}) = {x} ∆ {b} := by
      rw [oddVerts_symmDiff, hP, oddVerts_singleton M hends, symmDiff_assoc,
        symmDiff_symmDiff_cancel_left]
    by_cases hbS : b ∈ S
    · refine hno b hbS (P ∆ {e}) hsub hbd ?_
      rw [card_eq_one]
      refine ⟨e, ?_⟩
      have heP : e ∉ P := fun h ↦ hav e h b hbS (by simp [hends])
      ext f
      simp only [mem_filter, mem_symmDiff, mem_singleton]
      constructor
      · rintro ⟨⟨hf, -⟩ | ⟨hf, -⟩, hcf⟩
        · obtain ⟨s, hs, t, -, hst⟩ := (crosses_iff M S f).mp hcf
          exact (hav f hf s hs (by simp [hst])).elim
        · exact hf
      · rintro rfl
        exact ⟨Or.inr ⟨rfl, heP⟩, (crosses_iff M S f).mpr ⟨b, hbS, r, hrS, by
          rw [hends, Sym2.eq_swap]⟩⟩
    · refine hb (mem_filter.mpr ⟨mem_univ _, P ∆ {e}, hsub, fun f hf s hs hsf ↦ ?_, hbd⟩)
      rcases mem_symmDiff.mp hf with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact hav f hf s hs hsf
      · rw [mem_singleton.mp hf, hends, Sym2.mem_iff] at hsf
        rcases hsf with rfl | rfl
        · exact hrS hs
        · exact hbS hs
  · have h : R ∩ oddVerts M F = {x} := by
      rw [hF]
      ext r
      simp only [mem_inter, mem_symmDiff, mem_singleton]
      constructor
      · rintro ⟨hr, ⟨h, -⟩ | ⟨rfl, -⟩⟩
        · exact h
        · exact (hdisj hv hr).elim
      · rintro rfl
        exact ⟨hxR, Or.inl ⟨rfl, fun h ↦ hx (h ▸ hv)⟩⟩
    rw [h, card_singleton]
    exact odd_one

private theorem cost_symmDiff_add {c : E → ℝ} {J K P : Finset E} (hP : P ⊆ J ∆ K) :
    ∑ e ∈ J ∆ P, c e + ∑ e ∈ K ∆ P, c e = ∑ e ∈ J, c e + ∑ e ∈ K, c e := by
  have h1 (A B : Finset E) : ∑ e ∈ A ∆ B, c e = ∑ e ∈ A \ B, c e + ∑ e ∈ B \ A, c e := by
    rw [Finset.symmDiff_def, sum_union disjoint_sdiff_sdiff]
  have h2 (A B : Finset E) : ∑ e ∈ A, c e = ∑ e ∈ A \ B, c e + ∑ e ∈ A ∩ B, c e := by
    rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have h3 : P \ J = P ∩ K := by
    ext e
    have := @hP e
    simp only [mem_sdiff, mem_inter, mem_symmDiff] at this ⊢
    tauto
  have h4 : P \ K = P ∩ J := by
    ext e
    have := @hP e
    simp only [mem_sdiff, mem_inter, mem_symmDiff] at this ⊢
    tauto
  rw [h1, h1, h3, h4, h2 J P, h2 K P, inter_comm P K, inter_comm P J]
  ring

private theorem cost_symmDiff_le {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {K Q : Finset E}
    (hQ : ∀ e ∈ Q, c e = 0) : ∑ e ∈ K ∆ Q, c e ≤ ∑ e ∈ K, c e := by
  rw [Finset.symmDiff_def, sum_union disjoint_sdiff_sdiff,
    sum_eq_zero (s := Q \ K) fun e he ↦ hQ e (mem_sdiff.mp he).1, add_zero]
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ ↦ hc e

omit [DecidableEq V] [Fintype V] in
private theorem symmDiff_singleton_of_mem {J : Finset E} {e : E} (he : e ∈ J) :
    J ∆ {e} = J.erase e := by
  rw [Finset.symmDiff_def, sdiff_singleton_eq_erase,
    sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr he), union_empty]

/-- With finitely many vertices and edges and nonnegative costs, let `J₀` be an edge-set `T`-join
of minimum cost among the edge-set `T`-joins, and suppose that this cost is positive. Then every
edge leaving some `T`-odd vertex set has positive cost, and each edge-set `T`-join that costs at
most as much as `J₀` contains exactly one edge leaving that set. -/
private theorem exists_tight_cut [Finite E] {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V}
    {J₀ : Finset E} (hJ₀ : oddVerts M J₀ = T) (hpos : 0 < ∑ e ∈ J₀, c e)
    (hmin : ∀ J : Finset E, oddVerts M J = T → ∑ e ∈ J₀, c e ≤ ∑ e ∈ J, c e) :
    ∃ S, IsTOdd T S ∧ (∀ e, M.ends e ∈ cutEdges M.underlying S → 0 < c e) ∧
      ∀ J : Finset E, oddVerts M J = T → ∑ e ∈ J, c e ≤ ∑ e ∈ J₀, c e →
        (J.filter fun e ↦ M.ends e ∈ cutEdges M.underlying S).card = 1 := by
  classical
  let _ := Fintype.ofFinite E
  -- `K` is cheapest among the edge sets whose odd-degree vertices are `T ∆ ({x} ∆ {v})`.
  let near : Finset (Finset E) := univ.filter fun K ↦ ∃ x v, oddVerts M K = T ∆ ({x} ∆ {v})
  obtain ⟨e₀, he₀, hce₀⟩ : ∃ e ∈ J₀, 0 < c e := by
    by_contra! h
    exact hpos.not_ge (sum_nonpos h)
  obtain ⟨K, hK, hKmin⟩ : ∃ K ∈ near, ∀ L ∈ near, ∑ e ∈ K, c e ≤ ∑ e ∈ L, c e := by
    refine exists_min_image near _ ⟨J₀, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    obtain ⟨a, -⟩ : ∃ a, a ∈ M.ends e₀ := by
      induction M.ends e₀ using Sym2.inductionOn with | _ a b => exact ⟨a, by simp⟩
    exact ⟨a, a, by rw [hJ₀, symmDiff_self]; exact (symmDiff_bot T).symm⟩
  have hKlt : ∑ e ∈ K, c e < ∑ e ∈ J₀, c e := by
    refine (hKmin (J₀ ∆ {e₀}) (mem_filter.mpr ⟨mem_univ _, ?_⟩)).trans_lt ?_
    · induction h : M.ends e₀ using Sym2.inductionOn with
      | _ a b => exact ⟨a, b, by rw [oddVerts_symmDiff, hJ₀, oddVerts_singleton M h]⟩
    · rw [symmDiff_singleton_of_mem he₀, ← add_sum_erase J₀ c he₀]
      exact lt_add_of_pos_left _ hce₀
  obtain ⟨x, v, hKbd⟩ := (mem_filter.mp hK).2
  -- `S` is the set of vertices that edges of cost zero join to `v`.
  let S : Finset V := univ.filter fun a ↦
    ∃ Q : Finset E, (∀ e ∈ Q, c e = 0) ∧ oddVerts M Q = {v} ∆ {a}
  have hvS : v ∈ S := mem_filter.mpr ⟨mem_univ _, ∅, by simp, by
    rw [oddVerts_empty, symmDiff_self]; rfl⟩
  have hcross (e : E) (he : M.ends e ∈ cutEdges M.underlying S) : 0 < c e := by
    refine (hc e).lt_of_ne' fun h0 ↦ ?_
    obtain ⟨a, ha, b, hb, hends⟩ := (crosses_iff M S e).mp he
    obtain ⟨Q, hQ, hQbd⟩ := (mem_filter.mp ha).2
    refine hb (mem_filter.mpr ⟨mem_univ _, Q ∆ {e}, fun f hf ↦ ?_, ?_⟩)
    · exact (mem_union.mp (symmDiff_subset_union hf)).elim (hQ f)
        fun h ↦ by rw [mem_singleton.mp h, h0]
    · rw [oddVerts_symmDiff, hQbd, oddVerts_singleton M hends, symmDiff_assoc,
        symmDiff_symmDiff_cancel_left]
  -- No edge of `K` leaves `S`, even if another vertex of `S` replaces `v`.
  have hfree {L : Finset E} {a : V} (ha : a ∈ S) (hL : oddVerts M L = T ∆ ({x} ∆ {a}))
      (hle : ∑ e ∈ L, c e ≤ ∑ e ∈ K, c e) (e : E) (he : e ∈ L) :
      M.ends e ∉ cutEdges M.underlying S := by
    intro hce
    obtain ⟨a', ha', b, hb, hends⟩ := (crosses_iff M S e).mp hce
    obtain ⟨Q, hQ, hQbd⟩ := (mem_filter.mp ha).2
    obtain ⟨Q', hQ', hQbd'⟩ := (mem_filter.mp ha').2
    have hzero (f : E) (hf : f ∈ Q ∆ Q') : c f = 0 :=
      (mem_union.mp (symmDiff_subset_union hf)).elim (hQ f) (hQ' f)
    have h := hKmin (L.erase e ∆ (Q ∆ Q')) (mem_filter.mpr ⟨mem_univ _, x, b, ?_⟩)
    · have h1 := cost_symmDiff_le hc (K := L.erase e) hzero
      have h2 := add_sum_erase L c he
      have h3 := hcross e hce
      linarith
    · rw [← symmDiff_singleton_of_mem he, oddVerts_symmDiff, oddVerts_symmDiff,
        oddVerts_symmDiff, hL, hQbd, hQbd', oddVerts_singleton M hends]
      ext w
      simp only [mem_symmDiff, mem_singleton]
      grind
  have hxS : x ∉ S := by
    intro hx
    obtain ⟨Q, hQ, hQbd⟩ := (mem_filter.mp hx).2
    refine (hmin (K ∆ Q) ?_).not_gt ((cost_symmDiff_le hc hQ).trans_lt hKlt)
    rw [oddVerts_symmDiff, hKbd, hQbd, symmDiff_comm ({v} : Finset V),
      symmDiff_symmDiff_cancel_right]
  refine ⟨S, ?_, hcross, fun J hJ hJle ↦ ?_⟩
  · have h := not_odd_of_not_crosses M (hfree hvS hKbd le_rfl)
    have h' : S ∩ oddVerts M K = (S ∩ T) ∆ {v} := by
      rw [hKbd]
      ext w
      simp only [mem_inter, mem_symmDiff, mem_singleton]
      by_cases hwx : w = x
      · subst hwx
        have : w ≠ v := fun h ↦ hxS (h ▸ hvS)
        tauto
      · by_cases hwv : w = v
        · subst hwv
          tauto
        · tauto
    rw [h', odd_card_symmDiff, card_singleton] at h
    unfold IsTOdd
    simpa using h
  · have hF : oddVerts M (J ∆ K) = {x} ∆ {v} := by
      rw [oddVerts_symmDiff, hJ, hKbd, symmDiff_symmDiff_cancel_left]
    obtain ⟨a, ha, P, hPF, hP, hone⟩ := exists_join_crossing_once M hxS hvS hF
    obtain ⟨Q, hQ, hQbd⟩ := (mem_filter.mp ha).2
    have hadd := cost_symmDiff_add (c := c) hPF
    have h1 := hmin (K ∆ P ∆ Q) (by
      rw [oddVerts_symmDiff, oddVerts_symmDiff, hKbd, hP, hQbd]
      ext w
      simp only [mem_symmDiff, mem_singleton]
      grind)
    have h2 := cost_symmDiff_le hc (K := K ∆ P) hQ
    have h3 := hfree ha (L := J ∆ P) (by rw [oddVerts_symmDiff, hJ, hP]) (by linarith)
    rw [← hone]
    congr 1
    ext e
    simp only [mem_filter]
    refine and_congr_left fun he ↦ ?_
    have := fun h ↦ h3 e h he
    rw [mem_symmDiff] at this
    tauto

open Classical in
omit [DecidableEq E] in
/-- Weak duality. With finitely many vertices and edges, the total weight of a fractional packing of
`T`-odd cuts for the costs `c` is at most `∑ e, c e * y e` for each point `y` of the dominant. -/
private theorem packing_le [Fintype E] {c : E → ℝ} {T : Finset V} {y : E → ℝ}
    (hy : y ∈ dominant M T) {z : {S : Finset V // IsTOdd T S} → ℝ} (hz : z ∈ tCutPackings M T c) :
    ∑ S, z S ≤ ∑ e, c e * y e := by
  calc
    ∑ S, z S ≤ ∑ S, z S * ∑ e, if M.ends e ∈ cutEdges M.underlying S.1 then y e else 0 :=
      sum_le_sum fun S _ ↦ le_mul_of_one_le_right (hz.1 S) (hy.2 S.1 S.2)
    _ = ∑ e, (∑ S, if M.ends e ∈ cutEdges M.underlying S.1 then z S else 0) * y e := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> simp
    _ ≤ ∑ e, c e * y e := sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hz.2 e) (hy.1 e)

open Classical in
/-- Strong duality. With finitely many vertices and edges and nonnegative costs, if some edge set is
a `T`-join, then the cost of some edge-set `T`-join is at most the total weight of some fractional
packing of `T`-odd cuts. -/
private theorem exists_join_le_packing [Finite E] {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V}
    (hT : ∃ J : Finset E, oddVerts M J = T) :
    ∃ J : Finset E, oddVerts M J = T ∧ ∃ z ∈ tCutPackings M T c, ∑ e ∈ J, c e ≤ ∑ S, z S := by
  let _ := Fintype.ofFinite E
  let joins : Finset (Finset E) := univ.filter fun J ↦ oddVerts M J = T
  have hne : joins.Nonempty := hT.imp fun J hJ ↦ mem_filter.mpr ⟨mem_univ _, hJ⟩
  obtain ⟨J₀, hJ₀, hmin⟩ := exists_min_image joins (fun J ↦ ∑ e ∈ J, c e) hne
  let load (z : {S : Finset V // IsTOdd T S} → ℝ) (e : E) : ℝ :=
    ∑ S, if M.ends e ∈ cutEdges M.underlying S.1 then z S else 0
  have hload (e : E) : Continuous fun z ↦ load z e := by
    refine continuous_finsetSum _ fun S _ ↦ ?_
    split_ifs
    · exact continuous_apply S
    · exact continuous_const
  -- The packings that lower the minimum cost of a `T`-join by no more than their total weight.
  let A : Set ({S : Finset V // IsTOdd T S} → ℝ) := {z | (∀ S, 0 ≤ z S) ∧ (∀ e, load z e ≤ c e) ∧
    ∀ J ∈ joins, ∑ e ∈ J₀, c e - ∑ S, z S ≤ ∑ e ∈ J, (c e - load z e)}
  have hclosed : IsClosed A := by
    simp only [A, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun S ↦ isClosed_le continuous_const (continuous_apply S)).inter
      ((isClosed_iInter fun e ↦ isClosed_le (hload e) continuous_const).inter
      (isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ ?_))
    · fun_prop
    · exact continuous_finsetSum _ fun e _ ↦ continuous_const.sub (hload e)
  have hbound : A ⊆ Set.Icc 0 fun _ ↦ ∑ e, c e := by
    rintro z ⟨hz0, hzc, -⟩
    refine ⟨hz0, fun S ↦ ?_⟩
    obtain ⟨e, he⟩ : ∃ e, M.ends e ∈ cutEdges M.underlying S.1 := by
      by_contra! h
      refine not_odd_of_not_crosses M (F := J₀) (fun e _ ↦ h e) ?_
      rw [(mem_filter.mp hJ₀).2]
      exact S.2
    calc
      z S = if M.ends e ∈ cutEdges M.underlying S.1 then z S else 0 := by simp [he]
      _ ≤ load z e := single_le_sum (f := fun S : {S : Finset V // IsTOdd T S} ↦
          if M.ends e ∈ cutEdges M.underlying S.1 then z S else 0)
          (fun S _ ↦ by split_ifs; exacts [hz0 S, le_rfl]) (mem_univ S)
      _ ≤ c e := hzc e
      _ ≤ ∑ e, c e := single_le_sum (fun e _ ↦ hc e) (mem_univ e)
  have hzero : (0 : {S : Finset V // IsTOdd T S} → ℝ) ∈ A := by
    refine ⟨fun _ ↦ le_rfl, fun e ↦ by simpa [load] using hc e, fun J hJ ↦ ?_⟩
    simpa [load] using hmin J hJ
  obtain ⟨z, ⟨hz0, hzc, hzJ⟩, hzmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed
    hbound).exists_isMaxOn ⟨0, hzero⟩ (f := fun z ↦ ∑ S, z S) (by fun_prop)
  refine ⟨J₀, (mem_filter.mp hJ₀).2, z, ⟨hz0, hzc⟩, ?_⟩
  by_contra! hlt
  -- Otherwise the reduced costs have a tight cut, whose weight can be increased.
  obtain ⟨J₁, hJ₁, hmin₁⟩ := exists_min_image joins (fun J ↦ ∑ e ∈ J, (c e - load z e)) hne
  have hred (e : E) : 0 ≤ c e - load z e := sub_nonneg.mpr (hzc e)
  obtain ⟨S, hS, hcr, hone⟩ := exists_tight_cut M hred (mem_filter.mp hJ₁).2
    (by linarith [hzJ J₁ hJ₁]) fun J hJ ↦ hmin₁ J (mem_filter.mpr ⟨mem_univ _, hJ⟩)
  let n (J : Finset E) : ℝ := (J.filter fun e ↦ M.ends e ∈ cutEdges M.underlying S).card
  let d (J : Finset E) : ℝ := ∑ e ∈ J, (c e - load z e) - ∑ e ∈ J₁, (c e - load z e)
  obtain ⟨ε, hε, hεe, hεJ⟩ : ∃ ε : ℝ, 0 < ε ∧
      (∀ e, M.ends e ∈ cutEdges M.underlying S → ε ≤ c e - load z e) ∧
      ∀ J, 0 < d J → ε * n J ≤ d J := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ e, M.ends e ∈ cutEdges M.underlying S → ε ≤ c e - load z e := by
      refine Filter.eventually_all.mpr fun e ↦ ?_
      by_cases he : M.ends e ∈ cutEdges M.underlying S
      · filter_upwards [Ioo_mem_nhdsGT (hcr e he)] with ε hε _ using hε.2.le
      · exact Filter.Eventually.of_forall fun _ h ↦ (he h).elim
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ J, 0 < d J → ε * n J ≤ d J := by
      refine Filter.eventually_all.mpr fun J ↦ ?_
      by_cases hd : 0 < d J
      · have ht : Filter.Tendsto (fun ε : ℝ ↦ ε * n J) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Filter.tendsto_id.mul_const (n J)).mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
        exact (ht.eventually_le_const hd).mono fun _ h _ ↦ h
      · exact Filter.Eventually.of_forall fun _ h ↦ (hd h).elim
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h1, h2⟩
  let z' := z + Pi.single ⟨S, hS⟩ ε
  have hsum : ∑ S, z' S = ∑ S, z S + ε := by
    simp [z', sum_add_distrib]
  have hload' (e : E) :
      load z' e = load z e + if M.ends e ∈ cutEdges M.underlying S then ε else 0 := by
    have h : ∀ R : {S : Finset V // IsTOdd T S},
        (if M.ends e ∈ cutEdges M.underlying R.1 then z' R else 0) =
          (if M.ends e ∈ cutEdges M.underlying R.1 then z R else 0) +
          if R = ⟨S, hS⟩ then (if M.ends e ∈ cutEdges M.underlying S then ε else 0) else 0 := by
      intro R
      by_cases hR : R = ⟨S, hS⟩
      · subst hR
        by_cases he : M.ends e ∈ cutEdges M.underlying S <;> simp [z', he]
      · simp [z', hR]
    simp only [load, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hz' : z' ∈ A := by
    refine ⟨fun R ↦ ?_, fun e ↦ ?_, fun J hJ ↦ ?_⟩
    · exact add_nonneg (hz0 R)
        ((show (0 : {S : Finset V // IsTOdd T S} → ℝ) ≤ Pi.single ⟨S, hS⟩ ε from
          Pi.single_nonneg.mpr hε.le) R)
    · rw [hload']
      split_ifs with he
      · linarith [hεe e he]
      · linarith [hzc e]
    · have h : ∑ e ∈ J, (c e - load z' e) = ∑ e ∈ J, (c e - load z e) - ε * n J := by
        simp only [hload', ← sub_sub, sum_sub_distrib, sum_ite, sum_const_zero, add_zero,
          sum_const, nsmul_eq_mul, n]
        ring
      rw [h, hsum]
      have h0 := hzJ J₁ hJ₁
      rcases (sub_nonneg.mpr (hmin₁ J hJ) : 0 ≤ d J).eq_or_lt with hd | hd
      · have h1 : n J = 1 := by
          simp only [n]
          exact_mod_cast hone J (mem_filter.mp hJ).2 (sub_nonpos.mp hd.symm.le)
        have h2 : d J = 0 := hd.symm
        simp only [d] at h2
        rw [h1]
        linarith
      · have h1 := hεJ J hd
        simp only [d] at h1
        linarith
  have := hzmax hz'
  simp only [Set.mem_ofPred_eq, hsum] at this
  linarith

omit [DecidableEq V] in
/-- With finitely many vertices, every multiset of edges has the same odd-degree vertices as some
edge set. -/
private theorem exists_edge_set (J : Multiset E) :
    ∃ F : Finset E, oddVerts M F = oddDegreeVertices (multisetGraph M J) := by
  classical
  induction J using Multiset.induction_on with
  | empty => exact ⟨∅, rfl⟩
  | cons e J ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F ∆ {e}, ?_⟩
    rw [oddVerts_symmDiff, hF]
    ext v
    have he : v ∈ oddVerts M {e} ↔ v ∈ M.ends e := by
      rw [mem_oddDegreeVertices_iff]
      change Odd (({e} : Finset E).filter fun e ↦ v ∈ M.ends e).card ↔ _
      rw [filter_singleton]
      by_cases h : v ∈ M.ends e <;> simp [h]
    rw [mem_symmDiff, he, mem_oddDegreeVertices_iff, mem_oddDegreeVertices_iff]
    by_cases h : v ∈ M.ends e
    · rw [Multiset.filter_cons_of_pos (p := fun e ↦ v ∈ M.ends e) _ h, Multiset.card_cons,
        Nat.odd_add_one]
      tauto
    · rw [Multiset.filter_cons_of_neg (p := fun e ↦ v ∈ M.ends e) _ h]
      tauto

omit [Fintype V] [DecidableEq V] in
private theorem cost_multiplicityVector [Fintype E] (c : E → ℝ) (K : Multiset E) :
    ∑ e, c e * multiplicityVector K e = (K.map c).sum := by
  rw [Finset.sum_multiset_map_count, ← sum_subset (subset_univ K.toFinset) fun e _ he ↦ by
    simp [multiplicityVector, Multiset.count_eq_zero.mpr fun h ↦ he (Multiset.mem_toFinset.mpr h)]]
  exact sum_congr rfl fun e _ ↦ by rw [nsmul_eq_mul, mul_comm]; rfl

omit [DecidableEq E] in
private theorem dominant_convex [Fintype E] (T : Finset V) : Convex ℝ (dominant M T) := by
  classical
  intro y hy z hz a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hy.1 e)) (mul_nonneg hb (hz.1 e)), fun S hS ↦ ?_⟩
  have h : (∑ e, if M.ends e ∈ cutEdges M.underlying S then (a • y + b • z) e else 0) =
      a * (∑ e, if M.ends e ∈ cutEdges M.underlying S then y e else 0) +
      b * ∑ e, if M.ends e ∈ cutEdges M.underlying S then z e else 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  have h1 := mul_le_mul_of_nonneg_left (hy.2 S hS) ha
  have h2 := mul_le_mul_of_nonneg_left (hz.2 S hS) hb
  rw [h]
  linarith

/-- With finitely many vertices and edges, if some edge set is a `T`-join, then every point of the
`T`-join dominant is a convex combination of indicator vectors of edge-set `T`-joins plus a vector
with nonnegative entries. -/
private theorem dominant_subset [Fintype E] (T : Finset V) (hT : ∃ J : Finset E, oddVerts M J = T) :
    dominant M T ⊆ convexHull ℝ {x | ∃ J : Finset E, IsTJoin M T J.val ∧
      x = multiplicityVector J.val} + Set.Ici 0 := by
  classical
  set P : Set (E → ℝ) := {x | ∃ J : Finset E, IsTJoin M T J.val ∧ x = multiplicityVector J.val}
  have hfin : P.Finite := (Set.finite_range fun J : Finset E ↦ multiplicityVector J.val).subset
    fun x ⟨J, _, hx⟩ ↦ ⟨J, hx.symm⟩
  have hclosed : IsClosed (convexHull ℝ P + Set.Ici 0) :=
    isClosed_Ici.add_left_of_isCompact (hfin.isCompact_convexHull ℝ)
  intro y hy
  by_contra hyP
  obtain ⟨f, u, hfy, hfu⟩ := geometric_hahn_banach_point_closed
    ((convex_convexHull ℝ P).add (convex_Ici 0)) hclosed hyP
  let c (e : E) : ℝ := f (Pi.single e 1)
  have hf (x : E → ℝ) : f x = ∑ e, c e * x e := by
    conv_lhs => rw [← univ_sum_single x]
    rw [map_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    have h : (Pi.single e (x e) : E → ℝ) = x e • Pi.single e 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul, mul_comm]
  have hmem {J : Finset E} (hJ : oddVerts M J = T) {t : E → ℝ} (ht : 0 ≤ t) :
      multiplicityVector J.val + t ∈ convexHull ℝ P + Set.Ici 0 :=
    Set.add_mem_add (subset_convexHull ℝ P ⟨J, hJ, rfl⟩) ht
  have hc (e : E) : 0 ≤ c e := by
    by_contra! hce
    obtain ⟨J, hJ⟩ := hT
    have h0 := hfu _ (hmem hJ le_rfl)
    rw [add_zero] at h0
    have ht : 0 < (u - f (multiplicityVector J.val)) / c e :=
      div_pos_of_neg_of_neg (by linarith) hce
    have h := hfu _ (hmem hJ (t := Pi.single e ((u - f (multiplicityVector J.val)) / c e))
      (Pi.single_nonneg.mpr ht.le))
    rw [map_add, hf (Pi.single e _), sum_eq_single e (fun e' _ he' ↦ by simp [he'])
      (fun h ↦ (h (mem_univ e)).elim), Pi.single_eq_same, mul_div_cancel₀ _ hce.ne] at h
    linarith
  obtain ⟨J, hJ, z, hz, hle⟩ := exists_join_le_packing M hc hT
  have h := hfu _ (hmem hJ le_rfl)
  rw [add_zero, hf, cost_multiplicityVector] at h
  have h' := packing_le M hy hz
  rw [← hf] at h'
  change u < ∑ e ∈ J, c e at h
  linarith

open Classical in
/-- **Edmonds–Johnson theorem on the `T`-join dominant.** Let `M` be a loopless undirected
multigraph with finitely many vertices and edges, and let `T` be a set of vertices of even size. A
`T`-join is a multiset of edges whose odd-degree vertices are exactly the members of `T`. A vertex
set is `T`-odd if it contains an odd number of vertices of `T`. The `T`-join dominant consists of
the nonnegative real vectors on the edges whose entries sum to at least one over the cut of each
`T`-odd set.

1. The dominant is the Minkowski sum of the convex hull of the indicator vectors of the edge sets
   that are `T`-joins and the set of real vectors with nonnegative entries.
2. There is no `T`-join exactly when some connected component contains an odd number of vertices
   of `T`, and the dominant is empty in exactly the same case.
3. Suppose that each edge `e` has a cost `c e ≥ 0` and that every connected component contains an
   even number of vertices of `T`. Then some edge set `J` is a `T`-join whose cost is all of the
   following: the minimum cost of a `T`-join, where repeated edges are paid for each time; the
   minimum of `∑ e, c e * y e` over the points `y` of the dominant; and the maximum total weight
   of a fractional packing of `T`-odd cuts. Such a packing gives the `T`-odd sets nonnegative
   weights such that, for each edge `e`, the sets whose cut contains `e` weigh at most `c e` in
   total.
4. Suppose that each edge has a nonnegative cost and that some connected component contains an odd
   number of vertices of `T`. Then the total weights of the fractional packings of `T`-odd cuts are
   unbounded above.

If the minimum of an empty set is read as `+∞`, then 2 and 3 say that, for nonnegative costs, the
minimum cost of a `T`-join equals the minimum over the dominant. That `T` has even size is part of
the usual convention for `T`-joins; the proof does not use it.

Sources:
- Jack Edmonds and Ellis L. Johnson, "Matching, Euler Tours and the Chinese Postman",
  Mathematical Programming 5 (1973), 88–124 (not read; unverified).
- Anna R. Karlin, Nathan Klein and Shayan Oveis Gharan, "A (Slightly) Improved Approximation
  Algorithm for Metric TSP", STOC (2021), arXiv:2007.01409, Proposition 2.3
  (not read; unverified). -/
theorem edmonds_johnson_tJoin_dominant [Fintype E] (T : Finset V) (_hT : Even T.card) :
    dominant M T = convexHull ℝ {x | ∃ J : Finset E, IsTJoin M T J.val ∧
      x = multiplicityVector J.val} + Set.Ici 0 ∧
    ((¬∃ J, IsTJoin M T J) ↔
      ∃ C : M.underlying.ConnectedComponent, Odd (T ∩ C.supp.toFinset).card) ∧
    (dominant M T = ∅ ↔
      ∃ C : M.underlying.ConnectedComponent, Odd (T ∩ C.supp.toFinset).card) ∧
    ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ((∀ C : M.underlying.ConnectedComponent, Even (T ∩ C.supp.toFinset).card) →
        ∃ J : Finset E, IsTJoin M T J.val ∧
          IsLeast ((fun K : Multiset E ↦ (K.map c).sum) '' {K | IsTJoin M T K}) (∑ e ∈ J, c e) ∧
          IsLeast ((fun y ↦ ∑ e, c e * y e) '' dominant M T) (∑ e ∈ J, c e) ∧
          IsGreatest ((fun z ↦ ∑ S, z S) '' tCutPackings M T c) (∑ e ∈ J, c e)) ∧
      ((∃ C : M.underlying.ConnectedComponent, Odd (T ∩ C.supp.toFinset).card) →
        ¬BddAbove ((fun z ↦ ∑ S, z S) '' tCutPackings M T c)) := by
  have hex := (tJoin_cut_parity_and_existence M T).2
  have hodd : (∃ C : M.underlying.ConnectedComponent, Odd (T ∩ C.supp.toFinset).card) ↔
      ¬∃ J, IsTJoin M T J := by
    simp only [hex, not_forall, Nat.not_even_iff_odd]
  have hfin : (∃ J, IsTJoin M T J) → ∃ J : Finset E, oddVerts M J = T := fun ⟨J, hJ⟩ ↦
    (exists_edge_set M J).imp fun F hF ↦ hF.trans hJ
  -- No edge crosses a connected component.
  have hfree (C : M.underlying.ConnectedComponent) (e : E) :
      M.ends e ∉ cutEdges M.underlying C.supp.toFinset := by
    intro h
    obtain ⟨a, ha, b, hb, he⟩ := (crosses_iff M _ e).mp h
    exact hb (Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp ha)
      (M.underlying_adj.mpr ⟨e, he⟩)))
  have hempty : (∃ C : M.underlying.ConnectedComponent, Odd (T ∩ C.supp.toFinset).card) →
      dominant M T = ∅ := by
    rintro ⟨C, hC⟩
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
    have h := hy.2 C.supp.toFinset (by rwa [IsTOdd, inter_comm])
    simp only [hfree C, ite_false, sum_const_zero] at h
    exact h.not_gt one_pos
  have hsub : convexHull ℝ {x | ∃ J : Finset E, IsTJoin M T J.val ∧
      x = multiplicityVector J.val} + Set.Ici 0 ⊆ dominant M T := by
    rintro _ ⟨x, hx, t, ht, rfl⟩
    have hx' : x ∈ dominant M T := by
      refine convexHull_min ?_ (dominant_convex M T) hx
      rintro _ ⟨J, hJ, rfl⟩
      exact (tJoin_mem_dominant M T J.val hJ).2
    refine ⟨fun e ↦ add_nonneg (hx'.1 e) (ht e), fun S hS ↦ (hx'.2 S hS).trans ?_⟩
    refine sum_le_sum fun e _ ↦ ?_
    split_ifs
    · exact le_add_of_nonneg_right (ht e)
    · exact le_rfl
  refine ⟨?_, hodd.symm, ⟨fun h ↦ hodd.mpr ?_, hempty⟩, fun c hc ↦ ⟨fun heven ↦ ?_, ?_⟩⟩
  · refine Set.Subset.antisymm ?_ hsub
    by_cases hJ : ∃ J, IsTJoin M T J
    · exact dominant_subset M T (hfin hJ)
    · rw [hempty (hodd.mpr hJ)]
      exact Set.empty_subset _
  · rintro ⟨J, hJ⟩
    exact (h ▸ (tJoin_mem_dominant M T J hJ).2 : multiplicityVector J ∈ (∅ : Set (E → ℝ)))
  · obtain ⟨J, hJ, z, hz, hle⟩ := exists_join_le_packing M hc (hfin (hex.mpr heven))
    have hcost : ∑ e, c e * multiplicityVector J.val e = ∑ e ∈ J, c e :=
      cost_multiplicityVector c J.val
    have hdom := (tJoin_mem_dominant M T J.val hJ).2
    refine ⟨J, hJ, ⟨⟨J.val, hJ, rfl⟩, ?_⟩, ⟨⟨_, hdom, hcost⟩, ?_⟩, ⟨⟨z, hz, ?_⟩, ?_⟩⟩
    · rintro _ ⟨K, hK, rfl⟩
      exact hle.trans ((packing_le M (tJoin_mem_dominant M T K hK).2 hz).trans_eq
        (cost_multiplicityVector c K))
    · rintro _ ⟨y, hy, rfl⟩
      exact hle.trans (packing_le M hy hz)
    · exact ((packing_le M hdom hz).trans_eq hcost).antisymm hle
    · rintro _ ⟨w, hw, rfl⟩
      exact (packing_le M hdom hw).trans_eq hcost
  · rintro ⟨C, hC⟩ ⟨b, hb⟩
    let S : {S : Finset V // IsTOdd T S} := ⟨C.supp.toFinset, by rwa [IsTOdd, inter_comm]⟩
    have ht : (0 : ℝ) ≤ |b| + 1 := by positivity
    have h : Pi.single S (|b| + 1) ∈ tCutPackings M T c := by
      refine ⟨(show (0 : {S : Finset V // IsTOdd T S} → ℝ) ≤ Pi.single S (|b| + 1) from
        Pi.single_nonneg.mpr ht), fun e ↦ ?_⟩
      refine (sum_eq_zero fun R _ ↦ ?_).trans_le (hc e)
      by_cases hR : R = S
      · subst hR
        exact ite_eq_right (hfree C e)
      · simp [hR]
    have h' : ∑ R, Pi.single S (|b| + 1) R ≤ b := hb ⟨_, h, rfl⟩
    rw [sum_pi_single' S] at h'
    simp only [mem_univ, ite_true] at h'
    linarith [le_abs_self b]

end MathlibExt.Combinatorics.Optimization.TJoin
