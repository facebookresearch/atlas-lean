/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Longuet-Higgins nonbonding-orbital bound and the nullity of forests

For a bipartite graph, the nullity (the number of nonbonding orbitals in the Hückel model) is at
least the number of vertices left uncovered by a maximum matching, with equality for forests.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

section NullityRankHelpers

private theorem nullity_add_rank_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    nullity G + (G.adjMatrix ℝ).rank = Fintype.card V := by
  have hr := (G.isHermitian_adjMatrix ℝ).rank_eq_card_non_zero_eigs
  rw [hr, Fintype.card_subtype, nullity]
  exact Finset.card_filter_add_card_filter_not _

private theorem det_adjMatrix_ne_zero_iff_nullity_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).det ≠ 0 ↔ nullity G = 0 := by
  rw [(G.isHermitian_adjMatrix ℝ).det_eq_prod_eigenvalues, ne_eq, Finset.prod_eq_zero_iff,
    nullity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h v _ hv
    exact h ⟨v, Finset.mem_univ v, hv⟩
  · rintro h ⟨v, hv, heq⟩
    exact h hv heq

private theorem rank_fromBlocks_zero_zero_right_le {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) B 0 (0 : Matrix β β ℝ)).rank ≤ B.rank := by
  let f : (α → ℝ) →ₗ[ℝ] (α ⊕ β → ℝ) :=
    { toFun := fun x ↦ Sum.elim x 0
      map_add' := fun x y ↦ by ext i; cases i <;> simp
      map_smul' := fun c x ↦ by ext i; cases i <;> simp }
  have hle : LinearMap.range
      (Matrix.fromBlocks (0 : Matrix α α ℝ) B 0 (0 : Matrix β β ℝ)).mulVecLin ≤
      Submodule.map f (LinearMap.range B.mulVecLin) := by
    rintro _ ⟨z, rfl⟩
    refine ⟨B *ᵥ (z ∘ Sum.inr), ⟨z ∘ Sum.inr, rfl⟩, ?_⟩
    ext i
    cases i with
    | inl a =>
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rfl
    | inr b =>
      simp [f, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  calc
    (Matrix.fromBlocks (0 : Matrix α α ℝ) B 0 (0 : Matrix β β ℝ)).rank
      ≤ Module.finrank ℝ (Submodule.map f (LinearMap.range B.mulVecLin)) :=
        Submodule.finrank_mono hle
    _ ≤ B.rank := Submodule.finrank_map_le f (LinearMap.range B.mulVecLin)

private theorem rank_fromBlocks_zero_zero_left_le {α β : Type*} [Fintype α] [Fintype β]
    (C : Matrix β α ℝ) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) 0 C (0 : Matrix β β ℝ)).rank ≤ C.rank := by
  rw [← Matrix.rank_transpose, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  simpa [Matrix.rank_transpose] using rank_fromBlocks_zero_zero_right_le Cᵀ

private theorem rank_add_le {m n : Type*} [Finite m] [Fintype n]
    (A B : Matrix m n ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have _ := Fintype.ofFinite m
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) +
    Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) =
      A.rank + B.rank at hsup
  have hmono := Submodule.finrank_mono hle
  change (A + B).rank ≤ _ at hmono
  omega

private theorem rank_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (B₁ : Matrix α α ℝ) (B₂ : Matrix β β ℝ) :
    (Matrix.fromBlocks B₁ 0 0 B₂).rank = B₁.rank + B₂.rank := by
  let Φ : (α ⊕ β → ℝ) ≃ₗ[ℝ] (α → ℝ) × (β → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow α β ℝ ℝ
  let M := Matrix.fromBlocks B₁ (0 : Matrix α β ℝ) 0 B₂
  have hmap : Submodule.map Φ.toLinearMap (LinearMap.range M.mulVecLin) =
      Submodule.prod (LinearMap.range B₁.mulVecLin) (LinearMap.range B₂.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod,
      LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hw⟩
      rw [Prod.ext_iff] at hw
      refine ⟨⟨w ∘ Sum.inl, ?_⟩, ⟨w ∘ Sum.inr, ?_⟩⟩
      · ext a
        simpa [Φ, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hw.1 a
      · ext b
        simpa [Φ, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hw.2 b
    · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      refine ⟨M *ᵥ Sum.elim x y, ⟨Sum.elim x y, rfl⟩, ?_⟩
      ext a
      · simp [Φ, M, Matrix.mulVec, dotProduct]
      · simp [Φ, M, Matrix.mulVec, dotProduct]
  let P := Submodule.prod (LinearMap.range B₁.mulVecLin) (LinearMap.range B₂.mulVecLin)
  let e : ↥P ≃ₗ[ℝ]
      ↥(LinearMap.range B₁.mulVecLin) × ↥(LinearMap.range B₂.mulVecLin) :=
    { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ ↦ (⟨x, hx⟩, ⟨y, hy⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), hx, hy⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h1 : Module.finrank ℝ ↥(LinearMap.range M.mulVecLin) =
      Module.finrank ℝ ↥(Submodule.map Φ.toLinearMap (LinearMap.range M.mulVecLin)) :=
    (Φ.submoduleMap (LinearMap.range M.mulVecLin)).finrank_eq
  change M.rank = _
  rw [Matrix.rank, h1, hmap]
  change Module.finrank ℝ ↥P = _
  rw [e.finrank_eq, Module.finrank_prod]
  rfl

private theorem rank_fromBlocks_zero_diag_right {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix β β ℝ) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 B).rank = B.rank := by
  rw [rank_fromBlocks_diag, Matrix.rank_zero, zero_add]

private theorem exists_submatrix_row_rank_eq {m n : Type*} [Finite m] [Fintype n]
    (B : Matrix m n ℝ) :
    ∃ f : Fin B.rank → m, Function.Injective f ∧ (B.submatrix f id).rank = B.rank := by
  classical
  obtain ⟨κ, a, ha_inj, hsp, hli⟩ := exists_linearIndependent' ℝ B.row
  have : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = B.rank := by
    rw [B.rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli]
  let e : Fin B.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin B.rank → m := a ∘ e
  have hf_inj : Function.Injective f := ha_inj.comp e.injective
  have hli_f : LinearIndependent ℝ (B.submatrix f id).row := by
    have hrow : (B.submatrix f id).row = (B.row ∘ a) ∘ e := rfl
    rw [hrow]
    exact hli.comp e e.injective
  refine ⟨f, hf_inj, ?_⟩
  rw [hli_f.rank_matrix, Fintype.card_fin]

end NullityRankHelpers

section MatchingHelpers

private theorem bddAbove_matchingCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  refine ⟨Nat.card (Sym2 V), ?_⟩
  rintro k ⟨M, -, rfl⟩
  have hle := Set.ncard_le_ncard (Set.subset_univ M.edgeSet) (Set.toFinite Set.univ)
  rwa [Set.ncard_univ] at hle

private theorem ncard_edgeSet_le_matchingNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) : M.edgeSet.ncard ≤ matchingNumber G :=
  le_csSup (bddAbove_matchingCard G) ⟨M, hM, rfl⟩

private theorem exists_isMatching_card_eq_matchingNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchingNumber G := by
  have hne : {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}.Nonempty := by
    refine ⟨0, ⊥, fun v hv ↦ by simp at hv, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_matchingCard G)

private theorem two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : V → Sym2 V := fun v ↦
    if hv : v ∈ M.verts then (hM.toEdge ⟨v, hv⟩ : Sym2 V) else s(v, v)
  have hcard_eq : M.verts.toFinset.card =
      ∑ e ∈ M.edgeSet.toFinset, (M.verts.toFinset.filter fun v ↦ f v = e).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro v hv
    simp only [Finset.mem_coe, Set.mem_toFinset] at hv ⊢
    simp only [f, hv, ↓reduceDIte]
    exact (hM.toEdge ⟨v, hv⟩).2
  have hfib : ∀ e ∈ M.edgeSet.toFinset,
      (M.verts.toFinset.filter fun v ↦ f v = e).card = 2 := by
    intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with | _ a b
    have hab : M.Adj a b := he
    have hne : a ≠ b := G.ne_of_adj (M.adj_sub hab)
    have hfilter : M.verts.toFinset.filter (fun v ↦ f v = s(a, b)) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hfv⟩
        have hmem : v ∈ s(a, b) := by
          rw [← hfv]
          simpa [f, hv] using hM.mem_coe_toEdge hv
        simpa [Sym2.mem_iff] using hmem
      · rintro (rfl | rfl)
        · refine ⟨M.edge_vert hab, ?_⟩
          simp only [f, M.edge_vert hab, ↓reduceDIte]
          exact congrArg Subtype.val (hM.toEdge_eq_of_adj hab)
        · refine ⟨M.edge_vert hab.symm, ?_⟩
          simp only [f, M.edge_vert hab.symm, ↓reduceDIte]
          exact (congrArg Subtype.val (hM.toEdge_eq_of_adj hab.symm)).trans Sym2.eq_swap
    rw [hfilter, Finset.card_pair hne]
  have hvc : M.verts.ncard = M.verts.toFinset.card := by
    have h := Set.ncard_coe_finset M.verts.toFinset
    rwa [Set.coe_toFinset] at h
  have hec : M.edgeSet.ncard = M.edgeSet.toFinset.card := by
    have h := Set.ncard_coe_finset M.edgeSet.toFinset
    rwa [Set.coe_toFinset] at h
  rw [hvc, hec, hcard_eq, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem two_mul_matchingNumber_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) : 2 * matchingNumber G ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber G
  rw [← hcard, two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching hM]
  have hle := Set.ncard_le_ncard (Set.subset_univ M.verts) (Set.toFinite Set.univ)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at hle

private theorem exists_isPerfectMatching_iff_two_mul_matchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ 2 * matchingNumber G = Fintype.card V := by
  classical
  constructor
  · rintro ⟨M, hM, hsp⟩
    have h1 : 2 * M.edgeSet.ncard = Fintype.card V := by
      rw [two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching hM, hsp.verts_eq_univ,
        Set.ncard_univ, Nat.card_eq_fintype_card]
    have h2 : M.edgeSet.ncard ≤ matchingNumber G := ncard_edgeSet_le_matchingNumber hM
    have h3 : 2 * matchingNumber G ≤ Fintype.card V := two_mul_matchingNumber_le_card G
    omega
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber G
    have hverts : M.verts.ncard = Fintype.card V := by
      rw [← two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching hM, hcard, h]
    have huniv : M.verts = Set.univ := by
      rw [← Set.toFinset_inj, Set.toFinset_univ]
      apply Finset.eq_univ_of_card
      rwa [← Set.ncard_coe_finset M.verts.toFinset, Set.coe_toFinset]
    exact ⟨M, hM, fun v ↦ huniv ▸ Set.mem_univ v⟩

private theorem ncard_matching_le_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ)
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ S.card ∧ M.edgeSet.ncard ≤ Sᶜ.card := by
  classical
  have aux : ∀ (T : Finset V), G.IsBipartiteWith (T : Set V) (T : Set V)ᶜ →
      M.edgeSet.ncard ≤ T.card := by
    intro T hT
    let U : Finset V := M.verts.toFinset ∩ T
    have hsub : M.edgeSet.toFinset ⊆ U.image (fun v ↦
        if hv : v ∈ M.verts then (hM.toEdge ⟨v, hv⟩ : Sym2 V) else s(v, v)) := by
      intro e he
      rw [Set.mem_toFinset] at he
      induction e using Sym2.ind with | _ a b
      have hab : M.Adj a b := he
      rcases hT.mem_of_adj (M.adj_sub hab) with ⟨ha, -⟩ | ⟨-, hb⟩
      · refine Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr
            ⟨Set.mem_toFinset.mpr (M.edge_vert hab), ha⟩, ?_⟩
        simp only [M.edge_vert hab, ↓reduceDIte]
        exact congrArg Subtype.val (hM.toEdge_eq_of_adj hab)
      · refine Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr
            ⟨Set.mem_toFinset.mpr (M.edge_vert hab.symm), hb⟩, ?_⟩
        simp only [M.edge_vert hab.symm, ↓reduceDIte]
        exact (congrArg Subtype.val (hM.toEdge_eq_of_adj hab.symm)).trans Sym2.eq_swap
    rw [← Set.coe_toFinset M.edgeSet, Set.ncard_coe_finset]
    calc
      M.edgeSet.toFinset.card
        ≤ (U.image _).card := Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
      _ ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  refine ⟨aux S hS, aux Sᶜ ?_⟩
  simpa [Finset.coe_compl] using hS.symm

end MatchingHelpers

/-- **Longuet-Higgins nonbonding-orbital bound.** Let $G$ be a finite simple graph with $n$
vertices that is bipartite with parts $S$ and its complement (either part may be empty), with
nullity $\eta(G)$ (the multiplicity of the adjacency eigenvalue $0$) and matching number
$\nu(G)$. Then $\eta(G) \ge n - 2\nu(G) \ge \big| |S| - |V \setminus S| \big|$. The graph with no
vertices is included.

Source: [I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§3, Theorem 3 and Corollary 5, p. 143)](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=143),
crediting H. C. Longuet-Higgins (J. Chem. Phys. 18, 1950) and D. M. Cvetković and I. Gutman
(Mat. Vesnik 9, 1972), where a bipartite graph with parts $X$ and $Y$ and biadjacency matrix
$B$ has $\eta = n - 2 \operatorname{rank} B \ge \big| |X| - |Y| \big|$; the cited source does
not prove the matching-number bound in this form. -/
public theorem longuetHiggins_nullity_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ) ≤ (nullity G : ℤ) ∧
      |(S.card : ℤ) - (Sᶜ.card : ℤ)| ≤ (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)
  := by
  intro hS
  have hsum_card : S.card + Sᶜ.card = Fintype.card V := by
    rw [Finset.card_add_card_compl]
  have hbound2 : |(S.card : ℤ) - (Sᶜ.card : ℤ)| ≤
      (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ) := by
    obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber G
    obtain ⟨hmS, hmSc⟩ := ncard_matching_le_part hS hM
    rw [hcard] at hmS hmSc
    rw [abs_le]
    omega
  refine ⟨?_, hbound2⟩
  let e : ↥(S : Set V) ⊕ ↥(S : Set V)ᶜ ≃ V := Equiv.sumCompl (· ∈ (S : Set V))
  have he_inl : ∀ x : ↥(S : Set V), e (Sum.inl x) = x.1 := fun _ ↦ rfl
  have he_inr : ∀ y : ↥(S : Set V)ᶜ, e (Sum.inr y) = y.1 := fun _ ↦ rfl
  let B : Matrix ↥(S : Set V) ↥(S : Set V)ᶜ ℝ :=
    (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val
  have hblock : (G.adjMatrix ℝ).submatrix e e = Matrix.fromBlocks 0 B Bᵀ 0 := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · have hnot : ¬G.Adj x.1 y.1 := fun hadj ↦ by
        rcases hS.mem_of_adj hadj with ⟨-, hy⟩ | ⟨hx, -⟩
        · exact hy y.2
        · exact hx x.2
      simp [he_inl, hnot]
    · simp [B, he_inl, he_inr]
    · simp [B, he_inl, he_inr]
    · have hnot : ¬G.Adj x.1 y.1 := fun hadj ↦ by
        rcases hS.mem_of_adj hadj with ⟨hx, -⟩ | ⟨-, hy⟩
        · exact x.2 hx
        · exact y.2 hy
      simp [he_inr, hnot]
  have hrank_le : (G.adjMatrix ℝ).rank ≤ 2 * B.rank := by
    have hsplit : Matrix.fromBlocks (0 : Matrix ↥(S : Set V) ↥(S : Set V) ℝ) B Bᵀ 0 =
        Matrix.fromBlocks 0 B 0 0 + Matrix.fromBlocks 0 0 Bᵀ 0 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
    have h0 := Matrix.rank_submatrix (G.adjMatrix ℝ) e e
    rw [← h0, hblock, hsplit]
    have h1 := rank_add_le
      (Matrix.fromBlocks (0 : Matrix ↥(S : Set V) ↥(S : Set V) ℝ) B 0 0)
      (Matrix.fromBlocks 0 0 Bᵀ 0)
    have h2 := rank_fromBlocks_zero_zero_right_le B
    have h3 := rank_fromBlocks_zero_zero_left_le Bᵀ
    rw [Matrix.rank_transpose] at h3
    omega
  have hB_le : B.rank ≤ matchingNumber G := by
    let r := B.rank
    obtain ⟨f, hf_inj, hf_rank⟩ := exists_submatrix_row_rank_eq B
    let B1 : Matrix (Fin r) ↥(S : Set V)ᶜ ℝ := B.submatrix f id
    have hB1T_rank : B1ᵀ.rank = r := by
      rw [Matrix.rank_transpose]
      exact hf_rank
    obtain ⟨g0, hg0_inj, hg0_rank⟩ := exists_submatrix_row_rank_eq B1ᵀ
    let ec : Fin r ≃ Fin B1ᵀ.rank := finCongr hB1T_rank.symm
    let g : Fin r → ↥(S : Set V)ᶜ := g0 ∘ ec
    have hg_inj : Function.Injective g := hg0_inj.comp ec.injective
    let C : Matrix (Fin r) (Fin r) ℝ := B.submatrix f g
    have hC_rank : C.rank = r := by
      have hC_eq : C = (B1ᵀ.submatrix g0 id)ᵀ.submatrix (Equiv.refl _) ec := by
        ext i j; rfl
      rw [hC_eq, Matrix.rank_submatrix _ (Equiv.refl _) ec, Matrix.rank_transpose]
      exact hg0_rank.trans hB1T_rank
    have hC_det : C.det ≠ 0 := by
      intro hdet
      obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hrk := C.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
      change C.rank + Module.finrank ℝ (LinearMap.ker C.mulVecLin) = r at hrk
      rw [hC_rank] at hrk
      have hker : LinearMap.ker C.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      have hv_mem : v ∈ LinearMap.ker C.mulVecLin := hv_zero
      rw [hker, Submodule.mem_bot] at hv_mem
      exact hv_ne hv_mem
    have hperm : ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r, C (σ i) i ≠ 0 := by
      rw [Matrix.det_apply] at hC_det
      by_contra hnone
      push Not at hnone
      apply hC_det
      apply Finset.sum_eq_zero
      intro σ _
      obtain ⟨i, hi⟩ := hnone σ
      have hprod : ∏ j : Fin r, C (σ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod, smul_zero]
    obtain ⟨σ, hσ⟩ := hperm
    let s : Set V := Set.range (fun i : Fin r ↦ (f (σ i)).1)
    let t : Set V := Set.range (fun i : Fin r ↦ (g i).1)
    have hfs_inj : Function.Injective (fun i : Fin r ↦ (f (σ i)).1) :=
      Subtype.val_injective.comp (hf_inj.comp σ.injective)
    have hgt_inj : Function.Injective (fun i : Fin r ↦ (g i).1) :=
      Subtype.val_injective.comp hg_inj
    have hdisj : Disjoint s t := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      dsimp only at hj
      have hi_mem : (f (σ i)).1 ∈ (S : Set V) := (f (σ i)).2
      have hj_mem : (g j).1 ∈ (S : Set V)ᶜ := (g j).2
      rw [← hj] at hi_mem
      exact hj_mem hi_mem
    let es : Fin r ≃ s := Equiv.ofInjective _ hfs_inj
    let et : Fin r ≃ t := Equiv.ofInjective _ hgt_inj
    let φ : s ≃ t := es.symm.trans et
    have hadj : ∀ v : s, G.Adj v.1 (φ v).1 := by
      intro v
      obtain ⟨i, hi⟩ := es.surjective v
      subst hi
      have hφ : φ (es i) = et i := by simp [φ]
      rw [hφ]
      change G.Adj (f (σ i)).1 (g i).1
      have hne := hσ i
      dsimp only [C, B, Matrix.submatrix_apply] at hne
      simpa [SimpleGraph.adjMatrix_apply] using hne
    obtain ⟨M, hm_verts, hm_match⟩ :=
      SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj φ hadj
    have hs_card : s.ncard = r := by
      dsimp only [s]
      rw [← Set.image_univ (f := fun i : Fin r ↦ (f (σ i)).1), Set.ncard_image_of_injective _
        hfs_inj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have ht_card : t.ncard = r := by
      dsimp only [t]
      rw [← Set.image_univ (f := fun i : Fin r ↦ (g i).1), Set.ncard_image_of_injective _
        hgt_inj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hm_edge : M.edgeSet.ncard = r := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching hm_match
      rw [hm_verts, Set.ncard_union_eq hdisj (Set.toFinite s) (Set.toFinite t),
        hs_card, ht_card] at h2
      omega
    calc
      B.rank = M.edgeSet.ncard := hm_edge.symm
      _ ≤ matchingNumber G := ncard_edgeSet_le_matchingNumber hm_match
  have hnull := nullity_add_rank_adjMatrix G
  omega

section ForestHelpers

private theorem exists_degree_le_one_of_isAcyclic {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∃ v : V, G.degree v ≤ 1 := by
  have hcard : G.edgeSet.ncard + 1 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.ncard_edgeSet_add_one_le_card
  have hec : (G.edgeFinset : Set (Sym2 V)) = G.edgeSet := by
    ext e; simp
  have hcard_fin : G.edgeFinset.card + 1 ≤ Fintype.card V := by
    rwa [← Set.ncard_coe_finset G.edgeFinset, hec]
  have hsum : ∑ v : V, G.degree v < ∑ _v : V, 2 := by
    rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  by_contra hnone
  push Not at hnone
  have hge : ∑ _v : V, 2 ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ hnone v
  omega

open scoped Classical in
private theorem rank_induce_isolated {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0) :
    (G.adjMatrix ℝ).rank = ((G.induce ({v}ᶜ : Set V)).adjMatrix ℝ).rank := by
  let e : Unit ⊕ ↥({v}ᶜ : Set V) ≃ V :=
    { toFun := Sum.elim (fun _ ↦ v) Subtype.val
      invFun := fun x ↦ if hx : x = v then Sum.inl () else Sum.inr ⟨x, hx⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨x, hx⟩
        · simp
        · have hx' : x ≠ v := hx
          simp [hx']
      right_inv := fun x ↦ by
        by_cases hx : x = v
        · simp [hx]
        · simp [hx] }
  have hno : ∀ w : V, ¬G.Adj v w := by
    intro w hadj
    have hmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hv
    simp [hv] at hmem
  have hblock : (G.adjMatrix ℝ).submatrix e e =
      Matrix.fromBlocks 0 0 0 ((G.induce ({v}ᶜ : Set V)).adjMatrix ℝ) := by
    ext x y
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · simp [e]
    · simp [e, hno y.1]
    · simp [e, SimpleGraph.adj_comm, hno x.1]
    · simp [e, SimpleGraph.adjMatrix_apply]
  rw [← Matrix.rank_submatrix (G.adjMatrix ℝ) e e, hblock, rank_fromBlocks_zero_diag_right]

private theorem matchingNumber_induce_isolated {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0) :
    matchingNumber G = matchingNumber (G.induce ({v}ᶜ : Set V)) := by
  classical
  have hno : ∀ w : V, ¬G.Adj v w := by
    intro w hadj
    have hmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hv
    simp [hv] at hmem
  let G' := G.induce ({v}ᶜ : Set V)
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber G
    have hv_not : ∀ a b : V, M.Adj a b → a ≠ v ∧ b ≠ v := fun a b hab ↦ by
      constructor <;> rintro rfl
      · exact hno b (M.adj_sub hab)
      · exact hno a (M.adj_sub hab).symm
    let M' : G'.Subgraph :=
      { verts := { x : ↥({v}ᶜ : Set V) | ∃ y : ↥({v}ᶜ : Set V), M.Adj x.1 y.1 }
        Adj := fun x y ↦ M.Adj x.1 y.1
        adj_sub := fun h ↦ M.adj_sub h
        edge_vert := fun {x y} h ↦ ⟨y, h⟩
        symm := { symm := fun _ _ h ↦ h.symm } }
    have hM' : M'.IsMatching := by
      rintro x ⟨y, hy⟩
      refine ⟨y, hy, fun z hz ↦ ?_⟩
      obtain ⟨w, -, hw_uniq⟩ := hM (M.edge_vert hy)
      exact Subtype.ext ((hw_uniq z.1 hz).trans (hw_uniq y.1 hy).symm)
    let emb : M.edgeSet → M'.edgeSet := fun ⟨e, he⟩ ↦
      e.fromRelNdrec he (sym := M.symm)
        (fun a b hab ↦ ⟨s(⟨a, (hv_not a b hab).1⟩, ⟨b, (hv_not a b hab).2⟩), hab⟩)
        (fun a b hab ↦ by simp [Sym2.eq_swap])
    have hemb_inj : Function.Injective emb := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      induction e₁ using Sym2.ind with | _ a₁ b₁
      induction e₂ using Sym2.ind with | _ a₂ b₂
      have h1 : (emb ⟨s(a₁, b₁), he₁⟩).1 =
          s(⟨a₁, (hv_not a₁ b₁ he₁).1⟩, ⟨b₁, (hv_not a₁ b₁ he₁).2⟩) := rfl
      have h2 : (emb ⟨s(a₂, b₂), he₂⟩).1 =
          s(⟨a₂, (hv_not a₂ b₂ he₂).1⟩, ⟨b₂, (hv_not a₂ b₂ he₂).2⟩) := rfl
      have hv := congrArg Subtype.val h
      rw [h1, h2] at hv
      simp only [Sym2.eq_iff, Subtype.ext_iff] at hv
      rcases hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · subst hA hB; rfl
      · subst hA hB; exact Subtype.ext Sym2.eq_swap
    have hcard_le : M.edgeSet.ncard ≤ M'.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective emb hemb_inj
    exact hcard ▸ hcard_le.trans (ncard_edgeSet_le_matchingNumber hM')
  · obtain ⟨M', hM', hcard⟩ := exists_isMatching_card_eq_matchingNumber G'
    let emb : G' ↪g G := SimpleGraph.Embedding.induce _
    let M : G.Subgraph := M'.map emb.toHom
    have hM : M.IsMatching := hM'.map emb.toHom emb.injective
    have heq : M.edgeSet.ncard = M'.edgeSet.ncard := by
      let f : M'.edgeSet → M.edgeSet := fun ⟨e, he⟩ ↦
        ⟨Sym2.map emb e, by
          induction e using Sym2.ind with | _ x y
          exact ⟨x, y, he, rfl, rfl⟩⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
        have h' := congrArg Subtype.val h
        exact Subtype.ext ((Sym2.map.injective emb.injective) h')
      have hf_surj : Function.Surjective f := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ a b
        obtain ⟨x, y, hxy, hxe, hye⟩ := he
        refine ⟨⟨s(x, y), hxy⟩, Subtype.ext ?_⟩
        change s(emb x, emb y) = s(a, b)
        exact Sym2.eq_iff.mpr (Or.inl ⟨hxe, hye⟩)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
    exact hcard ▸ heq ▸ ncard_edgeSet_le_matchingNumber hM

open scoped Classical in
private theorem rank_induce_leaf {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hv_nbr : G.neighborFinset v = {u}) :
    (G.adjMatrix ℝ).rank = 2 + ((G.induce ({v, u} : Set V)ᶜ).adjMatrix ℝ).rank := by
  have huv_adj : G.Adj v u :=
    (G.mem_neighborFinset v u).mp (hv_nbr ▸ Finset.mem_singleton_self u)
  have hvu_ne : v ≠ u := huv_adj.ne
  let S_rem : Set V := ({v, u} : Set V)ᶜ
  let G'' := G.induce S_rem
  let e : Bool ⊕ ↥S_rem ≃ V :=
    { toFun := Sum.elim (fun b ↦ if b then u else v) Subtype.val
      invFun := fun x ↦ if hvx : x = v then Sum.inl false
        else if hux : x = u then Sum.inl true
        else Sum.inr ⟨x, by simp [S_rem, hvx, hux]⟩
      left_inv := fun x ↦ by
        rcases x with b | ⟨x, hx⟩
        · cases b <;> simp [hvu_ne.symm]
        · have hx' : x ≠ v ∧ x ≠ u := by simpa [S_rem] using hx
          simp [hx'.1, hx'.2]
      right_inv := fun x ↦ by
        by_cases hvx : x = v
        · simp [hvx]
        · by_cases hux : x = u
          · simp [hux, hvu_ne.symm]
          · simp [hvx, hux] }
  have hvnbr : ∀ x : ↥S_rem, ¬G.Adj v x.1 := by
    intro x hadj
    have hmem : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v x.1).mpr hadj
    rw [hv_nbr, Finset.mem_singleton] at hmem
    exact x.2 (by simp [hmem])
  have hvnbr' : ∀ x : ↥S_rem, ¬G.Adj x.1 v := fun x h ↦ hvnbr x h.symm
  let r : ↥S_rem → ℝ := fun x ↦ if G.Adj u x.1 then 1 else 0
  let E : Matrix (Bool ⊕ ↥S_rem) (Bool ⊕ ↥S_rem) ℝ := Matrix.of fun i j ↦
    match i, j with
    | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr x, Sum.inl false => -r x
    | Sum.inr _, Sum.inl true => 0
    | Sum.inr x, Sum.inr y => if x = y then 1 else 0
  let E_inv : Matrix (Bool ⊕ ↥S_rem) (Bool ⊕ ↥S_rem) ℝ := Matrix.of fun i j ↦
    match i, j with
    | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr x, Sum.inl false => r x
    | Sum.inr _, Sum.inl true => 0
    | Sum.inr x, Sum.inr y => if x = y then 1 else 0
  have hE11 : ∀ b₁ b₂ : Bool,
      E (Sum.inl b₁) (Sum.inl b₂) = if b₁ = b₂ then 1 else 0 := fun _ _ ↦ rfl
  have hE12 : ∀ (b : Bool) (y : ↥S_rem), E (Sum.inl b) (Sum.inr y) = 0 := fun _ _ ↦ rfl
  have hE21f : ∀ x : ↥S_rem, E (Sum.inr x) (Sum.inl false) = -r x := fun _ ↦ rfl
  have hE21t : ∀ x : ↥S_rem, E (Sum.inr x) (Sum.inl true) = 0 := fun _ ↦ rfl
  have hE22 : ∀ x y : ↥S_rem, E (Sum.inr x) (Sum.inr y) = if x = y then 1 else 0 :=
    fun _ _ ↦ rfl
  have hE_mul : E * E_inv = 1 := by
    ext i j
    rcases i with b₁ | x <;> rcases j with b₂ | y
    · cases b₁ <;> cases b₂ <;> simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    · cases b₁ <;> simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    · cases b₂ <;> simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hE_inv_mul : E_inv * E = 1 := by
    ext i j
    rcases i with b₁ | x <;> rcases j with b₂ | y
    · cases b₁ <;> cases b₂ <;> simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    · cases b₁ <;> simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    · cases b₂ <;> simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [E, E_inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hE_unit : IsUnit E := ⟨⟨E, E_inv, hE_mul, hE_inv_mul⟩, rfl⟩
  have hET_unit : IsUnit Eᵀ := by
    refine ⟨⟨Eᵀ, E_invᵀ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.transpose_mul, hE_inv_mul, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, hE_mul, Matrix.transpose_one]
  let A' := (G.adjMatrix ℝ).submatrix e e
  let J2 : Matrix Bool Bool ℝ := Matrix.of fun b₁ b₂ ↦ if b₁ = b₂ then 0 else 1
  have hdirac_l : ∀ (P : ↥S_rem → Prop) [DecidablePred P] (z : ↥S_rem),
      (∑ k : ↥S_rem, if P k then (if z = k then (1 : ℝ) else 0) else 0) =
        if P z then 1 else 0 := by
    intro P _ z
    rw [Finset.sum_eq_single z (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp
  have hconj : E * A' * Eᵀ = Matrix.fromBlocks J2 0 0 (G''.adjMatrix ℝ) := by
    ext i j
    rcases i with b₁ | x <;> rcases j with b₂ | y
    · cases b₁ <;> cases b₂ <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type,
          hE11, hE12, A', J2, e, SimpleGraph.adjMatrix_apply, huv_adj, huv_adj.symm]
    · cases b₁
      · simp [Matrix.mul_apply, Fintype.sum_sum_type,
          hE11, hE12, hE21t, A', e, SimpleGraph.adjMatrix_apply, hvnbr]
      · by_cases hu : G.Adj u y.1 <;>
          simp [Matrix.mul_apply, Fintype.sum_sum_type,
            hE11, hE12, hE21f, hE22, A', r, e, SimpleGraph.adjMatrix_apply,
            hdirac_l, hu, huv_adj.symm]
    · cases b₂
      · simp [Matrix.mul_apply, Fintype.sum_sum_type,
          hE11, hE12, hE21t, A', e, SimpleGraph.adjMatrix_apply, hvnbr']
      · by_cases hu : G.Adj u x.1 <;>
          simp [Matrix.mul_apply, Fintype.sum_sum_type,
            hE11, hE12, hE21f, hE22, A', r, e, SimpleGraph.adjMatrix_apply,
            hdirac_l, hu, G.adj_comm, huv_adj]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type,
        hE21f, hE21t, hE22, A', r, G'', e, SimpleGraph.adjMatrix_apply,
        hdirac_l, hvnbr, hvnbr']
      by_cases hadj : G.Adj x.1 y.1 <;> simp [hadj]
  have hJ2_det : J2.det ≠ 0 := by
    intro hd
    obtain ⟨v0, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hv_ne
    ext b
    have hbf := congrFun hv0 (!b)
    cases b <;> simpa [J2, Matrix.mulVec, dotProduct, Fintype.sum_bool] using hbf
  have hJ2_rank : J2.rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hJ2_det, Fintype.card_bool]
  have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE_unit
  have hET_det : IsUnit Eᵀ.det := (Matrix.isUnit_iff_isUnit_det Eᵀ).mp hET_unit
  calc
    (G.adjMatrix ℝ).rank = A'.rank := (Matrix.rank_submatrix (G.adjMatrix ℝ) e e).symm
    _ = (E * A').rank := (Matrix.rank_mul_eq_right_of_isUnit_det E A' hE_det).symm
    _ = (E * A' * Eᵀ).rank := (Matrix.rank_mul_eq_left_of_isUnit_det Eᵀ (E * A') hET_det).symm
    _ = (Matrix.fromBlocks J2 0 0 (G''.adjMatrix ℝ)).rank := by rw [hconj]
    _ = J2.rank + (G''.adjMatrix ℝ).rank := rank_fromBlocks_diag J2 (G''.adjMatrix ℝ)
    _ = 2 + (G''.adjMatrix ℝ).rank := by rw [hJ2_rank]

private theorem matchingNumber_induce_leaf {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hv_nbr : G.neighborFinset v = {u}) :
    matchingNumber G = 1 + matchingNumber (G.induce ({v, u} : Set V)ᶜ) := by
  classical
  have huv : G.Adj v u :=
    (G.mem_neighborFinset v u).mp (hv_nbr ▸ Finset.mem_singleton_self u)
  let S_rem : Set V := ({v, u} : Set V)ᶜ
  let G'' := G.induce S_rem
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber G
    let M'' : G''.Subgraph :=
      { verts := { x : ↥S_rem | ∃ y : ↥S_rem, M.Adj x.1 y.1 }
        Adj := fun x y ↦ M.Adj x.1 y.1
        adj_sub := fun h ↦ M.adj_sub h
        edge_vert := fun {x y} h ↦ ⟨y, h⟩
        symm := { symm := fun _ _ h ↦ h.symm } }
    have hM'' : M''.IsMatching := by
      rintro x ⟨y, hy⟩
      refine ⟨y, hy, fun z hz ↦ ?_⟩
      obtain ⟨w, -, hw_uniq⟩ := hM (M.edge_vert hy)
      exact Subtype.ext ((hw_uniq z.1 hz).trans (hw_uniq y.1 hy).symm)
    let E_in : Finset (Sym2 V) := M.edgeSet.toFinset.filter fun e ↦ v ∉ e ∧ u ∉ e
    let E_hit : Finset (Sym2 V) := M.edgeSet.toFinset.filter fun e ↦ v ∈ e ∨ u ∈ e
    have hE_split : M.edgeSet.toFinset.card = E_in.card + E_hit.card := by
      have hp : ∀ e : Sym2 V, (¬(v ∉ e ∧ u ∉ e)) ↔ (v ∈ e ∨ u ∈ e) := by
        intro e; tauto
      rw [← Finset.card_filter_add_card_filter_not (s := M.edgeSet.toFinset)
        (fun e ↦ v ∉ e ∧ u ∉ e)]
      exact congrArg (fun s : Finset (Sym2 V) ↦ E_in.card + s.card) (by ext e; simp [E_hit, hp])
    have hhit_le : E_hit.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      have hu_in : ∀ e ∈ E_hit, u ∈ e := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨hm, hve | hue⟩
        · have hm' : e ∈ M.edgeSet := Set.mem_toFinset.mp hm
          induction e using Sym2.ind with | _ a b
          rcases Sym2.mem_iff.mp hve with h | h
          · have hadj : G.Adj v b := h ▸ M.adj_sub hm'
            have hnb : b = u := by
              simpa [hv_nbr] using (G.mem_neighborFinset v b).mpr hadj
            exact hnb ▸ Sym2.mem_mk_right a b
          · have hadj : G.Adj v a := h ▸ (M.adj_sub hm').symm
            have hnb : a = u := by
              simpa [hv_nbr] using (G.mem_neighborFinset v a).mpr hadj
            exact hnb ▸ Sym2.mem_mk_left a b
        · exact hue
      have hu1 := hu_in e₁ he₁
      have hu2 := hu_in e₂ he₂
      have hm1 : e₁ ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
      have hm2 : e₂ ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
      induction e₁ using Sym2.ind with | _ a₁ b₁
      induction e₂ using Sym2.ind with | _ a₂ b₂
      obtain ⟨w, -, hw⟩ := hM (show u ∈ M.verts from by
        rcases Sym2.mem_iff.mp hu1 with h | h
        · exact h ▸ M.edge_vert hm1
        · exact h ▸ M.edge_vert hm1.symm)
      have heq_e : ∀ a b : V, s(a, b) ∈ M.edgeSet → u ∈ s(a, b) → s(a, b) = s(u, w) := by
        intro a b hm hu
        rcases Sym2.mem_iff.mp hu with ha | hb
        · rw [← ha] at hm ⊢
          exact congrArg (s(u, ·)) (hw b hm)
        · rw [← hb] at hm ⊢
          rw [Sym2.eq_swap]
          exact congrArg (s(u, ·)) (hw a hm.symm)
      exact (heq_e a₁ b₁ hm1 hu1).trans (heq_e a₂ b₂ hm2 hu2).symm
    have hin_le : E_in.card ≤ M''.edgeSet.ncard := by
      let emb : ↥M''.edgeSet → Sym2 V := fun ⟨e, _⟩ ↦ Sym2.map Subtype.val e
      have hemb_inj : Function.Injective emb := by
        rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
      have hin_sub : ∀ e ∈ E_in, e ∈ Set.range emb := by
        intro e he
        simp only [E_in, Finset.mem_filter, Set.mem_toFinset] at he
        induction e using Sym2.ind with | _ a b
        have ha : a ∈ S_rem := by
          simp only [S_rem, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ he.2.1 (h ▸ Sym2.mem_mk_left _ _),
            fun h ↦ he.2.2 (h ▸ Sym2.mem_mk_left _ _)⟩
        have hb : b ∈ S_rem := by
          simp only [S_rem, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ he.2.1 (h ▸ Sym2.mem_mk_right _ _),
            fun h ↦ he.2.2 (h ▸ Sym2.mem_mk_right _ _)⟩
        exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), he.1⟩, rfl⟩
      rw [← Nat.card_coe_set_eq]
      have hcard_in : E_in.card ≤ Nat.card M''.edgeSet := by
        let g : E_in → M''.edgeSet := fun ⟨e, he⟩ ↦ (hin_sub e he).choose
        have hg_inj : Function.Injective g := by
          rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
          have h1 := (hin_sub e₁ he₁).choose_spec
          have h2 := (hin_sub e₂ he₂).choose_spec
          have hval : e₁ = e₂ := h1.symm.trans ((congrArg emb h).trans h2)
          exact Subtype.ext hval
        simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective g hg_inj
      exact hcard_in
    rw [← hcard, ← Set.coe_toFinset M.edgeSet, Set.ncard_coe_finset, hE_split]
    have hM''_le : M''.edgeSet.ncard ≤ matchingNumber (G.induce ({v, u} : Set V)ᶜ) :=
      ncard_edgeSet_le_matchingNumber hM''
    omega
  · obtain ⟨M'', hM'', hcard⟩ := exists_isMatching_card_eq_matchingNumber G''
    let emb : G'' ↪g G := SimpleGraph.Embedding.induce _
    let M1 : G.Subgraph := M''.map emb.toHom
    have hM1 : M1.IsMatching := hM''.map emb.toHom emb.injective
    let M2 : G.Subgraph := G.subgraphOfAdj huv
    have hM2 : M2.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv
    have hdisj : Disjoint M1.support M2.support := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      have hw1' : w ∈ M1.verts := M1.support_subset_verts hw1
      obtain ⟨x, -, rfl⟩ := hw1'
      have hw2' : x.1 ∈ M2.verts := M2.support_subset_verts hw2
      rw [SimpleGraph.subgraphOfAdj_verts G huv] at hw2'
      exact x.2 hw2'
    have hM_sup : (M1 ⊔ M2).IsMatching := hM1.sup hM2 hdisj
    have hcard_sup : (M1 ⊔ M2).edgeSet.ncard = 1 + M''.edgeSet.ncard := by
      have hdisj_e : Disjoint M1.edgeSet M2.edgeSet := by
        rw [Set.disjoint_left]
        intro e he1 he2
        induction e using Sym2.ind with | _ a b
        have ha1 : a ∈ M1.support := ⟨b, he1⟩
        have ha2 : a ∈ M2.support := ⟨b, he2⟩
        exact Set.disjoint_left.mp hdisj ha1 ha2
      have hM2_card : M2.edgeSet.ncard = 1 := by
        have h2 := two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching hM2
        have hv2 : M2.verts = {v, u} := SimpleGraph.subgraphOfAdj_verts G huv
        have hne : v ≠ u := huv.ne
        rw [hv2, Set.ncard_pair hne] at h2
        omega
      have hM1_card : M1.edgeSet.ncard = M''.edgeSet.ncard := by
        let f : M''.edgeSet → M1.edgeSet := fun ⟨e, he⟩ ↦
          ⟨Sym2.map emb e, by
            induction e using Sym2.ind with | _ x y
            exact ⟨x, y, he, rfl, rfl⟩⟩
        have hf_inj : Function.Injective f := by
          rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
          exact Subtype.ext ((Sym2.map.injective emb.injective) (congrArg Subtype.val h))
        have hf_surj : Function.Surjective f := by
          rintro ⟨e, he⟩
          induction e using Sym2.ind with | _ a b
          obtain ⟨x, y, hxy, hxe, hye⟩ := he
          refine ⟨⟨s(x, y), hxy⟩, Subtype.ext ?_⟩
          change s(emb x, emb y) = s(a, b)
          exact Sym2.eq_iff.mpr (Or.inl ⟨hxe, hye⟩)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
      rw [SimpleGraph.Subgraph.edgeSet_sup,
        Set.ncard_union_eq hdisj_e (Set.toFinite _) (Set.toFinite _), hM1_card, hM2_card,
        add_comm]
    have hle := ncard_edgeSet_le_matchingNumber hM_sup
    rw [hcard_sup, hcard] at hle
    exact hle

open scoped Classical in
private theorem rank_adjMatrix_eq_two_mul_matchingNumber_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsAcyclic → (G.adjMatrix ℝ).rank = 2 * matchingNumber G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hcard hG
    cases n with
    | zero =>
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have hr : (G.adjMatrix ℝ).rank ≤ 0 :=
        hcard ▸ Matrix.rank_le_card_height (G.adjMatrix ℝ)
      have hm := two_mul_matchingNumber_le_card G
      omega
    | succ m =>
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv_deg⟩ := exists_degree_le_one_of_isAcyclic G hG
      by_cases hv0 : G.degree v = 0
      · let G' := G.induce ({v}ᶜ : Set V)
        have hcard' : Fintype.card ↥({v}ᶜ : Set V) = m := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
          rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hcard] at hsum
          omega
        have hrec := ih m (by omega) G' hcard' (hG.induce _)
        rw [rank_induce_isolated G hv0, matchingNumber_induce_isolated G hv0, hrec]
      · have hv1 : G.degree v = 1 := by omega
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hv1
        obtain ⟨u, hv_nbr⟩ := hv1
        have huv : G.Adj v u :=
          (G.mem_neighborFinset v u).mp (hv_nbr ▸ Finset.mem_singleton_self u)
        let S_rem : Set V := ({v, u} : Set V)ᶜ
        let G'' := G.induce S_rem
        have hcard'' : Fintype.card ↥S_rem < m + 1 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hsum := Set.ncard_add_ncard_compl ({v, u} : Set V)
          rw [Set.ncard_pair huv.ne, Nat.card_eq_fintype_card, hcard] at hsum
          dsimp only [S_rem]
          omega
        have hrec := ih (Fintype.card ↥S_rem) hcard'' G'' rfl (hG.induce _)
        dsimp only [G'', S_rem] at hrec
        rw [rank_induce_leaf G hv_nbr, matchingNumber_induce_leaf G hv_nbr, hrec]
        omega

end ForestHelpers

/-- **Nullity of forests.** If $G$ is a finite forest with $n$ vertices, nullity $\eta(G)$ and
matching number $\nu(G)$, then $\eta(G) = n - 2\nu(G)$. If $G$ is a tree with adjacency matrix
$A$, then $\det A \ne 0$ if and only if $G$ has a perfect matching (a Kekulé structure), and
$\det A \ne 0$ implies that $n$ is even.

Sources: H. Sachs, [*Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§II.4, p. 124)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=6):
for a tree, the number of matchings with $q$ edges is $(-1)^q a_{2q}$, where $a_k$ is the
coefficient of $x^{n-k}$ in its characteristic polynomial, and the tree has a perfect matching
exactly when $a_n \ne 0$, which forces $n$ to be even; and
[I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§2, Lemma 3(ii), p. 140; §3, Theorem 1, p. 142)](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=140),
crediting D. M. Cvetković and I. Gutman (Mat. Vesnik 9, 1972), for $\eta(T) = n - 2\nu(T)$
on trees and the additivity of the nullity over components, which give the formula for forests. -/
public theorem forest_nullity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsAcyclic →
      (nullity G : ℤ) = (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)) ∧
    (G.IsTree →
      ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      ((G.adjMatrix ℝ).det ≠ 0 → Even (Fintype.card V))) := by
  have hmain : G.IsAcyclic →
      (nullity G : ℤ) = (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ) := by
    intro hG
    have hr := rank_adjMatrix_eq_two_mul_matchingNumber_aux (Fintype.card V) G rfl hG
    have hnull := nullity_add_rank_adjMatrix G
    omega
  refine ⟨hmain, fun hT ↦ ?_⟩
  have hfor := hmain hT.isAcyclic
  have hperf : (G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [det_adjMatrix_ne_zero_iff_nullity_eq_zero,
      exists_isPerfectMatching_iff_two_mul_matchingNumber]
    omega
  refine ⟨hperf, fun hdet ↦ ?_⟩
  obtain ⟨M, hM⟩ := hperf.mp hdet
  exact hM.even_card

/-- **The hypotheses of the nullity theorems are needed.** The cycle $C_4$ on four vertices is
bipartite and not a forest, with matching number $2$ and nullity $2$, so the forest formula
$\eta = n - 2\nu$ fails for it. The triangle $K_3$ has matching number $1$ and nullity $0$, so the
bound $\eta \ge n - 2\nu$ fails without bipartiteness.

Source: no cited source states these examples. -/
public theorem nullity_hypotheses_needed :
    (∃ S : Set (Fin 4), (SimpleGraph.cycleGraph 4).IsBipartiteWith S Sᶜ) ∧
      ¬ (SimpleGraph.cycleGraph 4).IsAcyclic ∧
      matchingNumber (SimpleGraph.cycleGraph 4) = 2 ∧ nullity (SimpleGraph.cycleGraph 4) = 2 ∧
      matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 ∧ nullity (⊤ : SimpleGraph (Fin 3)) = 0
  := by
  have hc4_adj : ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) := by
    decide
  have hc4_bip : ∃ S : Set (Fin 4), (SimpleGraph.cycleGraph 4).IsBipartiteWith S Sᶜ := by
    refine ⟨({0, 2} : Set (Fin 4)), disjoint_compl_right, fun {u v} huv ↦ ?_⟩
    rw [hc4_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hc4_not_acyc : ¬ (SimpleGraph.cycleGraph 4).IsAcyclic := by
    intro ha
    exact ha (SimpleGraph.cycleGraph.cycle 1) SimpleGraph.cycleGraph.isCycle_cycle
  have hc4_nu : matchingNumber (SimpleGraph.cycleGraph 4) = 2 := by
    let M4 : (SimpleGraph.cycleGraph 4).Subgraph :=
      { verts := Set.univ
        Adj := fun a b ↦
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
        adj_sub := fun {a b} h ↦ by
          rw [hc4_adj]; tauto
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := { symm := fun {a b} h ↦ by tauto } }
    have hM4 : M4.IsPerfectMatching := by
      refine ⟨fun v _ ↦ ?_, fun _ ↦ Set.mem_univ _⟩
      fin_cases v
      · exact ⟨1, by simp [M4], fun y hy ↦ by fin_cases y <;> simp_all [M4]⟩
      · exact ⟨0, by simp [M4], fun y hy ↦ by fin_cases y <;> simp_all [M4]⟩
      · exact ⟨3, by simp [M4], fun y hy ↦ by fin_cases y <;> simp_all [M4]⟩
      · exact ⟨2, by simp [M4], fun y hy ↦ by fin_cases y <;> simp_all [M4]⟩
    have h4 : 2 * matchingNumber (SimpleGraph.cycleGraph 4) = 4 :=
      (exists_isPerfectMatching_iff_two_mul_matchingNumber _).mp ⟨M4, hM4⟩
    omega
  have hc4_null : nullity (SimpleGraph.cycleGraph 4) = 2 := by
    let M4_mat : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]
    have hA4 : (SimpleGraph.cycleGraph 4).adjMatrix ℝ = M4_mat := by
      ext i j
      simp only [SimpleGraph.adjMatrix_apply, hc4_adj]
      fin_cases i <;> fin_cases j <;> simp [M4_mat]
    have hr_le : M4_mat.rank ≤ 2 := by
      let L2 : Matrix (Fin 2) (Fin 4) ℝ := !![0, 1, 0, 1; 1, 0, 1, 0]
      let R4 : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 0; 0, 1]
      have hfac : M4_mat = R4 * L2 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M4_mat, R4, L2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfac]
      exact (Matrix.rank_mul_le_right R4 L2).trans
        ((Matrix.rank_le_card_height L2).trans_eq (Fintype.card_fin 2))
    have hr_ge : 2 ≤ M4_mat.rank := by
      let idx : Fin 2 → Fin 4 := ![0, 1]
      let B2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
      have hB2_eq : M4_mat.submatrix idx idx = B2 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M4_mat, B2, idx]
      have hB2_det : B2.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp [B2]
      have hB2_rk : B2.rank = 2 := by
        rw [Matrix.rank_of_det_ne_zero hB2_det, Fintype.card_fin]
      exact hB2_rk ▸ hB2_eq ▸ Matrix.rank_submatrix_le M4_mat idx idx
    have hr4 := nullity_add_rank_adjMatrix (SimpleGraph.cycleGraph 4)
    rw [hA4, Fintype.card_fin] at hr4
    omega
  have hk3_nu : matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 := by
    have hle : 2 * matchingNumber (⊤ : SimpleGraph (Fin 3)) ≤ 3 :=
      two_mul_matchingNumber_le_card _
    have hadj01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    let M3 := (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj hadj01
    have hM3 : M3.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj01
    have h2 := two_mul_ncard_edgeSet_eq_ncard_verts_of_isMatching hM3
    have hv3 : M3.verts = {0, 1} := SimpleGraph.subgraphOfAdj_verts _ hadj01
    rw [hv3, Set.ncard_pair (by decide)] at h2
    have hge : 1 ≤ matchingNumber (⊤ : SimpleGraph (Fin 3)) := by
      have := ncard_edgeSet_le_matchingNumber hM3
      omega
    omega
  have hk3_null : nullity (⊤ : SimpleGraph (Fin 3)) = 0 := by
    rw [← det_adjMatrix_ne_zero_iff_nullity_eq_zero, Matrix.det_fin_three]
    have hA3 : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply]
    rw [hA3]
    norm_num
  exact ⟨hc4_bip, hc4_not_acyc, hc4_nu, hc4_null, hk3_nu, hk3_null⟩

end WantedExt.Chemistry.SpectralMolecularGraphTheory
