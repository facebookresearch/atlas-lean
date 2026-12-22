/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import MathlibExt.Combinatorics.SimpleGraph.MatchingCutGirth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Mader's theorem on highly connected subgraphs

We minimize the number of vertices subject to a lower bound on the edge count. Deleting a vertex
gives a degree bound in the minimizer. Both sides of a small separation would then be large
enough to apply minimality, but their combined edge budget would not cover the entire graph.
-/

namespace SimpleGraph

open Finset
open MathlibExt.Combinatorics.MatchingCutGirthWanted (avgDegree)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma twice_edges_le (hn : 0 < Fintype.card V) :
    (2 : ℚ) * G.edgeFinset.card ≤ (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at h
  have h' : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hn]
  exact_mod_cast h'

private lemma edges_le_sum_of_cover (A B : Finset V)
    (h : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    G.edgeFinset.card ≤ (G.induce (A : Set V)).edgeFinset.card +
      (G.induce (B : Set V)).edgeFinset.card := by
  classical
  rw [← G.card_filter_edgeFinset_toFinset_subset A, ← G.card_filter_edgeFinset_toFinset_subset B,
    G.filter_edgeFinset_toFinset_subset, G.filter_edgeFinset_toFinset_subset]
  apply le_trans (card_le_card ?_) (card_union_le ..)
  intro e he
  induction e using Sym2.ind with | _ x y =>
    rcases h x y (G.mem_edgeFinset.mp he) with ha | hb
    · exact mem_union_left _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr ha⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr hb⟩)

-- A cut gives two smaller sides. Each contains the entire neighbourhood of one vertex,
-- and every edge has both ends on at least one side.
private lemma separation_of_not_reachable (D : Finset V) (a b : ↥((D : Set V)ᶜ))
    (hab : ¬ (G.induce (D : Set V)ᶜ).Reachable a b) :
    ∃ A B : Finset V, A.card < Fintype.card V ∧ B.card < Fintype.card V ∧
      G.degree a.val ≤ A.card ∧ G.degree b.val ≤ B.card ∧
      A.card + B.card = Fintype.card V + D.card ∧
      G.edgeFinset.card ≤ (G.induce (A : Set V)).edgeFinset.card +
        (G.induce (B : Set V)).edgeFinset.card := by
  classical
  let P (x : V) : Prop := ∃ hx : x ∉ D, (G.induce (D : Set V)ᶜ).Reachable a ⟨x, hx⟩
  let A := univ.filter (fun x => x ∈ D ∨ P x)
  let B := univ.filter (fun x => ¬ P x)
  have memA (x : V) : x ∈ A ↔ x ∈ D ∨ P x := by simp [A]
  have memB (x : V) : x ∈ B ↔ ¬ P x := by simp [B]
  have ha : P a.val := ⟨a.property, .refl a⟩
  have hb : ¬ P b.val := fun ⟨_, hr⟩ => hab hr
  have next {x y : V} (hx : P x) (hxy : G.Adj x y) (hy : y ∉ D) : P y := by
    obtain ⟨hx, hr⟩ := hx
    refine ⟨hy, hr.trans ?_⟩
    exact (show (G.induce (D : Set V)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable
  refine ⟨A, B, card_lt_univ_of_notMem (x := b.val) (fun h => ((memA _).mp h).elim b.property hb),
    card_lt_univ_of_notMem (x := a.val) (fun h => (memB _).mp h ha), ?_, ?_, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    refine card_le_card fun y hy => (memA _).mpr ?_
    exact or_iff_not_imp_left.mpr fun hyn => next ha ((G.mem_neighborFinset _ _).mp hy) hyn
  · rw [← card_neighborFinset_eq_degree]
    exact card_le_card fun y hy => (memB _).mpr fun hyp =>
      hb (next hyp ((G.mem_neighborFinset _ _).mp hy).symm b.property)
  · have hU : A ∪ B = univ := by ext x; simp [A, B]; tauto
    have hI : A ∩ B = D := by
      ext x
      rw [mem_inter, memA, memB]
      have h := fun (hp : P x) => hp.choose
      tauto
    simpa only [hU, hI, card_univ] using (card_union_add_card_inter A B).symm
  · apply edges_le_sum_of_cover
    intro x y hxy
    by_cases hx : P x
    · exact Or.inl ⟨(memA _).mpr (Or.inr hx), (memA _).mpr
        (or_iff_not_imp_left.mpr (next hx hxy))⟩
    · by_cases hy : P y
      · exact Or.inl ⟨(memA _).mpr (or_iff_not_imp_left.mpr (next hy hxy.symm)),
          (memA _).mpr (Or.inr hy)⟩
      · exact Or.inr ⟨(memB _).mpr hx, (memB _).mpr hy⟩

-- Minimality is used only for proper induced subgraphs with at least twice the cut bound
-- in vertices. At this scale a graph meeting the strict edge threshold has more vertices.
private theorem connected_of_minimal_dense {k : ℕ} (hk : 0 < k) {γ : ℚ}
    (hγ : 2 * (k : ℚ) ≤ γ) (hsize : 2 * k ≤ Fintype.card V)
    (hdense : γ * ((Fintype.card V : ℚ) - k) < G.edgeFinset.card)
    (hmin : ∀ U : Finset V, 2 * k ≤ U.card → U.card < Fintype.card V →
      ((G.induce (U : Set V)).edgeFinset.card : ℚ) ≤ γ * ((U.card : ℚ) - k)) :
    G.IsVertexConnected (k + 1) ∧ 2 * γ - 2 * k < avgDegree G := by
  classical
  have hn : 0 < Fintype.card V := by omega
  have hcap := twice_edges_le G hn
  have hlarge : 2 * k < Fintype.card V := by
    by_contra! h
    have hn' : (Fintype.card V : ℚ) = 2 * k := by
      exact_mod_cast (show Fintype.card V = 2 * k by omega)
    rw [hn'] at hcap hdense
    nlinarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℚ) k)]
  have hdeg (x : V) : γ < G.degree x := by
    let U : Finset V := univ.erase x
    have hUc : U.card = Fintype.card V - 1 := by simp [U]
    have hU : (U : Set V) = {x}ᶜ := by ext; simp [U]
    have h := hmin U (by omega) (by omega)
    have hcount : (G.induce (U : Set V)).edgeFinset.card = (G.induce {x}ᶜ).edgeFinset.card := by
      simpa only [Nat.card_eq_fintype_card, card_edgeSet] using
        congrArg (fun s : Set V => Nat.card (G.induce s).edgeSet) hU
    rw [hcount, G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
      Nat.cast_sub (G.degree_le_card_edgeFinset x), hUc,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h
    linarith
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  constructor
  · refine ⟨by omega, fun D hD => ?_⟩
    have hD' : D.card < Fintype.card V := by omega
    have hrem : Dᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
    obtain ⟨v, hv⟩ := hrem
    let a : ↥((D : Set V)ᶜ) := ⟨v, mem_compl.mp hv⟩
    apply ((G.induce (D : Set V)ᶜ).connected_iff_exists_forall_reachable).mpr
    refine ⟨a, fun b => ?_⟩
    by_contra hab
    obtain ⟨A, B, hAs, hBs, ha, hb, hcards, he⟩ := separation_of_not_reachable G D a b hab
    have side {x : V} {U : Finset V} (hu : G.degree x ≤ U.card) : 2 * k ≤ U.card := by
      have h : (2 : ℚ) * k < U.card := hγ.trans_lt ((hdeg x).trans_le (by exact_mod_cast hu))
      exact_mod_cast h.le
    have eA := hmin A (side ha) hAs
    have eB := hmin B (side hb) hBs
    have hsum : (A.card : ℚ) + B.card ≤ Fintype.card V + (k : ℚ) := by
      exact_mod_cast (show A.card + B.card ≤ Fintype.card V + k by omega)
    have hedge : (G.edgeFinset.card : ℚ) ≤ (G.induce (A : Set V)).edgeFinset.card +
        ((G.induce (B : Set V)).edgeFinset.card : ℚ) := by exact_mod_cast he
    have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
    linarith [mul_le_mul_of_nonneg_left hsum hγ0]
  · obtain ⟨x⟩ := ‹Nonempty V›
    have horder : γ < Fintype.card V := (hdeg x).trans (by exact_mod_cast G.degree_lt_card_verts x)
    rw [avgDegree, lt_div_iff₀ (by exact_mod_cast hn)]
    nlinarith [mul_lt_mul_of_pos_right horder (by exact_mod_cast hk : (0 : ℚ) < k)]

-- View a set of vertices in an induced graph as a set of vertices in the original graph.
omit [Fintype V] in
private lemma edges_induce_map (S : Finset V) (U : Finset S) :
    ((G.induce (S : Set V)).induce (U : Set S)).edgeFinset.card =
      (G.induce ((U.map (.subtype (· ∈ S))) : Set V)).edgeFinset.card := by
  classical
  let e : ((G.induce (S : Set V)).induce (U : Set S)) ≃g
      G.induce ((U.map (.subtype (· ∈ S))) : Set V) :=
    ⟨Finset.equivMap (.subtype (· ∈ S)) U, Iff.rfl⟩
  exact e.card_edgeFinset_eq

open scoped Classical in
/-- **Mader's degree bound for a highly connected subgraph.** Write $d(G)$ for the average degree
of a finite simple graph $G$. If $k$ is a positive integer and $d(G)\ge 4k$, there is a subgraph
$H$ of $G$ with vertex connectivity at least $k+1$ and $d(H)>d(G)-2k$.

Source: F. Bonchi, D. García-Soriano, A. Miyauchi and C. E. Tsourakakis, *Finding densest
$k$-connected subgraphs*, [§3.1, proof of Theorem 2, equation (1), pp. 38–39](https://www.cs.upc.edu/~dgarcia/pubs/finding-densest-k-connected-subgraphs.pdf#page=5).
For unit weights and density threshold $2k$, their proof gives a $(k+1)$-connected $H$ with
$|E(H)|>d(G)(|V(H)|-k)/2$ and minimum degree greater than $d(G)/2$. The conclusion in the
form $d(H)>d(G)-2k$ is not stated in the source and is proved here.
-/
public theorem exists_vertexConnected_subgraph_of_avgDegree_ge {k : ℕ} (hk : 0 < k)
    (hd : 4 * (k : ℚ) ≤ avgDegree G) :
    ∃ H : G.Subgraph, H.coe.IsVertexConnected (k + 1) ∧ avgDegree G - 2 * k < avgDegree H.coe := by
  classical
  let γ := avgDegree G / 2
  have hγ : 2 * (k : ℚ) ≤ γ := by dsimp [γ]; linarith
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hγpos : 0 < γ := by linarith
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have hz : Fintype.card V = 0 := by omega
    simp [avgDegree, hz] at hd
    linarith
  have hnq : (0 : ℚ) < Fintype.card V := by exact_mod_cast hn
  have hE : γ * Fintype.card V = G.edgeFinset.card := by
    dsimp [γ, avgDegree]
    field_simp [hnq.ne']
  have hcap := twice_edges_le G hn
  have hN : 2 * k ≤ Fintype.card V := by
    have h : (2 * γ) * Fintype.card V ≤ (Fintype.card V - 1 : ℚ) * Fintype.card V := by
      linarith
    have := (mul_le_mul_iff_of_pos_right hnq).mp h
    exact_mod_cast (by linarith : 2 * (k : ℚ) ≤ Fintype.card V)
  let good (S : Finset V) := 2 * k ≤ S.card ∧
    γ * ((S.card : ℚ) - k) < (G.induce (S : Set V)).edgeFinset.card
  have hu : good univ := by
    refine ⟨by simpa using hN, ?_⟩
    have hcount : (G.induce ((univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
      rw [← G.card_filter_edgeFinset_toFinset_subset univ]
      simp
    rw [hcount, card_univ]
    nlinarith [mul_pos hγpos hkq]
  obtain ⟨S, hSm, hmin⟩ := exists_min_image (univ.filter good) card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  have hS := (mem_filter.mp hSm).2
  let J := G.induce (S : Set V)
  have minimal (U : Finset S) (hbig : 2 * k ≤ U.card) (hsmall : U.card < Fintype.card S) :
      ((J.induce (U : Set S)).edgeFinset.card : ℚ) ≤ γ * ((U.card : ℚ) - k) := by
    by_contra! he
    let T := U.map (.subtype (· ∈ S))
    have hT : good T := by
      refine ⟨by simpa [T] using hbig, ?_⟩
      rw [show T.card = U.card from card_map .., ← edges_induce_map G S U]
      exact he
    have hle := hmin T (mem_filter.mpr ⟨mem_univ _, hT⟩)
    simp only [T, card_map] at hle
    exact (not_lt_of_ge hle) (by simpa using hsmall)
  have hverts : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  obtain ⟨hc, ha⟩ := connected_of_minimal_dense J hk hγ (by simpa only [hverts] using hS.1)
    (by simpa only [hverts] using hS.2) minimal
  refine ⟨(⊤ : G.Subgraph).induce (S : Set V), ?_⟩
  constructor
  · rw [← induce_eq_coe_induce_top]
    rcases hc with ⟨hc, hs⟩
    exact ⟨by simpa only [← Nat.card_eq_fintype_card, Subgraph.induce_verts] using hc, hs⟩
  · have havg : avgDegree G - 2 * k < avgDegree J := by dsimp [γ] at ha; linarith
    simp only [avgDegree, edgeFinset_card, ← Nat.card_eq_fintype_card] at havg ⊢
    rw [← induce_eq_coe_induce_top]
    exact havg

end SimpleGraph
