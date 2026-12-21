/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.EndpointDeletion
public import MathlibExt.GraphTheory.TutteDeficiency
import MathlibExt.Combinatorics.Matching.GallaiEdmonds
import MathlibExt.Combinatorics.SimpleGraph.CycleGames
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.Sum

/-!
# The Tutte–Berge matching formula

Add as many universal vertices as the graph deficiency. Tutte's criterion gives a perfect
matching of this enlarged graph; restricting it leaves at most one original vertex unmatched
per added vertex. The reverse inequality is the odd-component bound.
-/

public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph MathlibExt.GraphTheory.TutteDeficiencyWanted GallaiEdmonds

variable {V : Type*} (G : SimpleGraph V)

private abbrev rest (X : Set V) := ((⊤ : G.Subgraph).deleteVerts X).coe

private theorem max_def [Finite V] :
    (∀ X, vertexSetDeficiency G X ≤ tutteDeficiency G) ∧
      ∃ X, vertexSetDeficiency G X = tutteDeficiency G := by
  classical
  let _ := Fintype.ofFinite V
  let s := Finset.univ.image (vertexSetDeficiency G)
  have h : s.Nonempty := by simp [s]
  change (∀ X, vertexSetDeficiency G X ≤ s.max' h) ∧ ∃ X, vertexSetDeficiency G X = s.max' h
  exact ⟨fun X ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ X)),
    (Finset.mem_image.mp (Finset.max'_mem s h)).imp fun _ hX ↦ hX.2⟩

private abbrev padded (d : ℕ) : SimpleGraph (V ⊕ Fin d) :=
  MetaMathlibExt.graphJoin G (⊤ : SimpleGraph (Fin d))

-- If the deletion removed every added vertex, the two residual graphs are isomorphic.
private noncomputable def restIso {d : ℕ} (U : Set (V ⊕ Fin d)) (hall : ∀ i, Sum.inr i ∈ U) :
    rest G (Sum.inl ⁻¹' U) ≃g rest (padded G d) U := by
  let f (x : ((⊤ : G.Subgraph).deleteVerts (Sum.inl ⁻¹' U)).verts) :
      ((⊤ : (padded G d).Subgraph).deleteVerts U).verts := ⟨.inl x.val, trivial, x.prop.2⟩
  have hsur : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rcases v with x | i
    · exact ⟨⟨x, trivial, hv.2⟩, rfl⟩
    · exact (hv.2 (hall i)).elim
  let e := Equiv.ofBijective f
    ⟨fun x y h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), hsur⟩
  refine ⟨e, ?_⟩
  intro x y
  change ((⊤ : (padded G d).Subgraph).deleteVerts U).Adj (.inl x.val) (.inl y.val) ↔ _
  have hx : Sum.inl x.val ∉ U := x.prop.2
  have hy : Sum.inl y.val ∉ U := y.prop.2
  simp [padded, hx, hy]

private theorem odd_eq_of_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  apply Set.ncard_congr' (e.connectedComponentEquiv.subtypeEquiv ?_)
  intro c
  change Odd c.supp.ncard ↔ Odd (e.connectedComponentEquiv c).supp.ncard
  rw [Set.ncard_congr' (ConnectedComponent.isoEquivSupp e c)]

private theorem padded_perfect [Finite V] {d : ℕ} (hd : (d : ℤ) = tutteDeficiency G) :
    ∃ P : (padded G d).Subgraph, P.IsPerfectMatching := by
  classical
  let _ := Fintype.ofFinite V
  apply tutte.mpr
  intro U
  change ¬U.ncard < (rest (padded G d) U).oddComponents.ncard
  apply not_lt.mpr
  by_cases hall : ∀ i, Sum.inr i ∈ U
  · let X : Set V := Sum.inl ⁻¹' U
    have eqU : U = Sum.inl '' X ∪ Sum.inr '' (Set.univ : Set (Fin d)) := by
      ext z; cases z with
      | inl x => simp [X]
      | inr i => simp [hall]
    have hn : U.ncard = X.ncard + d := by
      rw [eqU, Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_fin]
    rw [← odd_eq_of_iso _ (restIso G U hall)]
    have h := (max_def G).1 X
    change ((rest G X).oddComponents.ncard : ℤ) - X.ncard ≤ _ at h
    change (rest G X).oddComponents.ncard ≤ U.ncard
    omega
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    let z : ((⊤ : (padded G d).Subgraph).deleteVerts U).verts := ⟨.inr i, trivial, hi⟩
    have hu : (rest (padded G d) U).IsUniversal z := by
      rintro ⟨v, hv⟩ hne
      apply Subgraph.deleteVerts_adj.mpr ⟨trivial, hi, trivial, hv.2, ?_⟩
      rcases v with x | j
      · exact (MetaMathlibExt.graphJoin_adj_inl_inr G _ x i).symm
      · exact (MetaMathlibExt.graphJoin_adj_inr_inr G _ i j).2
          (fun h ↦ hne (Subtype.ext (congrArg Sum.inr h)))
    have : Subsingleton (rest (padded G d) U).ConnectedComponent :=
      (Connected.of_isUniversal hu).preconnected.subsingleton_connectedComponent
    have h1 : (rest (padded G d) U).oddComponents.ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _ ↦ Subsingleton.elim ..)
    rcases U.eq_empty_or_nonempty with rfl | hU
    · have hp := (tutte_deficiency_properties (padded G d)).2.2 ∅
      change ((rest (padded G d) ∅).oddComponents.ncard : ℤ) - _ ≡ _ [ZMOD 2] at hp
      obtain ⟨X, hX⟩ := (max_def G).2
      have hpG := (tutte_deficiency_properties G).2.2 X
      rw [hX, ← hd] at hpG
      rw [Int.modEq_iff_dvd] at hpG hp
      simp only [Set.ncard_empty, Nat.cast_zero, sub_zero, Nat.card_sum, Nat.card_fin,
        Nat.cast_add] at hp ⊢
      omega
    · exact h1.trans ((Set.ncard_pos (s := U)).mpr hU)

-- Retain precisely the edges of the perfect matching between original vertices.
private theorem restrict_perfect {d : ℕ} {P : (padded G d).Subgraph}
    (hP : P.IsPerfectMatching) : ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ d := by
  let M : G.Subgraph := {
    verts := {x | ∃ y : V, P.Adj (.inl x) (.inl y)}
    Adj x y := P.Adj (.inl x) (.inl y)
    adj_sub := fun h ↦ (MetaMathlibExt.graphJoin_adj_inl_inl G _ _ _).mp (P.adj_sub h)
    edge_vert := fun h ↦ ⟨_, h⟩
    symm := ⟨fun _ _ h ↦ P.adj_symm h⟩ }
  have hm : M.IsMatching := by
    rintro x ⟨y, hy⟩
    exact ⟨y, hy, fun z hz ↦ Sum.inl.inj (hP.1.eq_of_adj_left hz hy)⟩
  have ex (x : ↥(M.vertsᶜ)) : ∃ i, P.Adj (.inl x.val) (.inr i) := by
    obtain ⟨y, hy, _⟩ := hP.1 (hP.2 (.inl x.val))
    rcases y with y | i
    · exact (x.prop ⟨y, hy⟩).elim
    · exact ⟨i, hy⟩
  choose f hf using ex
  have inj : Function.Injective f := fun x y he ↦
    Subtype.ext (Sum.inl.inj (hP.1.eq_of_adj_right (hf x) (he.symm ▸ hf y)))
  exact ⟨M, hm, by simpa only [Nat.card_coe_set_eq, Nat.card_fin] using
    (Nat.card_le_card_of_injective f inj)⟩

/-- **The Tutte–Berge formula.** For a finite simple graph $G$ of order $n$, write $o(G-X)$
for the number of odd components after deleting $X$ and $d$ for the maximum of $o(G-X)-|X|$.
The matching number $\nu(G)$ is the minimum of $(n+|X|-o(G-X))/2$ over all $X$, and equals
$(n-d)/2$. Every maximum matching leaves exactly $d$ vertices uncovered. A matching leaving
exactly one vertex uncovered exists if and only if $d=1$.

Source: D. B. West, “A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem,” [author's version, Theorem 4, p. 3](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3).
The near-perfect matching criterion is not stated separately there. -/
theorem tutte_berge_formula [Finite V] :
    IsLeast (Set.range (fun X : Set V ↦ (Nat.card V + X.ncard -
      ((⊤ : G.Subgraph).deleteVerts X).coe.oddComponents.ncard) / 2)) (matchingNum G) ∧
    (matchingNum G : ℤ) = ((Nat.card V : ℤ) - tutteDeficiency G) / 2 ∧
    (∀ M : G.Subgraph, IsMaximumMatching G M → (M.vertsᶜ.ncard : ℤ) = tutteDeficiency G) ∧
    ((∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard = 1) ↔ tutteDeficiency G = 1) := by
  classical
  let d := (tutteDeficiency G).toNat
  have hdef := tutte_deficiency_properties G
  have hd : (d : ℤ) = tutteDeficiency G := Int.toNat_of_nonneg (hdef.2.1.trans hdef.1)
  obtain ⟨P, hP⟩ := padded_perfect G hd
  obtain ⟨R, hR, hr⟩ := restrict_perfect G hP
  obtain ⟨M, hM⟩ := exists_maximum_matching G
  obtain ⟨X, hX⟩ := (max_def G).2
  have lo (N : G.Subgraph) (hN : N.IsMatching) (U : Set V) :
      vertexSetDeficiency G U ≤ (N.vertsᶜ.ncard : ℤ) := by
    have h := tutteBerge_odd_le G N hN U
    unfold vertexSetDeficiency
    omega
  have hmax := hM.ncard_eq_matchingNum
  have hm := matching_exposed_add G hM.1
  have hr' := matching_exposed_add G hR
  have hrle := ncard_le_matchingNum hR
  have hlo := lo M hM.1 X
  have eq : M.vertsᶜ.ncard = d := by omega
  have same (N : G.Subgraph) (hN : IsMaximumMatching G N) :
      (N.vertsᶜ.ncard : ℤ) = tutteDeficiency G := by
    have := matching_exposed_add G hN.1
    have := hN.ncard_eq_matchingNum
    omega
  refine ⟨⟨⟨X, ?_⟩, ?_⟩, by omega, same, ⟨?_, ?_⟩⟩
  · unfold vertexSetDeficiency at hX
    dsimp only
    omega
  · rintro _ ⟨U, rfl⟩
    dsimp only
    have h := lo M hM.1 U
    unfold vertexSetDeficiency at h
    omega
  · rintro ⟨N, hN, he⟩
    have h := lo N hN X
    have := ncard_le_matchingNum hN
    have := matching_exposed_add G hN
    omega
  · intro he
    exact ⟨M, hM.1, by omega⟩

end MathlibExt.Combinatorics.Matching
