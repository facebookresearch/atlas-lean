/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.EdgeUnique
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.InteriorEulerBound

/-!
# The interior of a simple lattice polygon

The interior cells of a simple closed walk in `ℤ²` form a nonempty region of Euler characteristic
one.

Let `d : Fin n → Fin 4` be the direction sequence of a closed walk in the square lattice that visits
no site twice, with `n ≥ 3`. Its interior cells (the unit squares with odd ray-crossing parity) form
a nonempty set. All interior cells lie in one bounded face of the walk, all exterior cells reach the
unbounded face, and the cell complex of the interior is connected with as many independent cycles as
there are cells, so its Euler characteristic is `1`. This is the discrete Jordan curve theorem in
the form used for the rotation index of lattice polygons.

## Main results

* `interiorCells_nonempty`: a simple lattice polygon has an interior cell
* `odd_cells_reachable`: interior cells form one region
* `outside_cell_component_eq_outer`: exterior cells lie in the unbounded face
* `eulerChar_interiorCells_eq_one`: the interior has Euler characteristic one

## References

* H. Whitney, *On regular closed curves in the plane*, Compositio Math. 4 (1937) 276-284
-/

@[expose] public section

namespace StatMech.Onsager.GeneralInterior

open Finset SimpleGraph Set
open StatMech.Lattice
open StatMech.CellEulerChar
open StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind
  StatMech.Onsager.WalkCrossing StatMech.Onsager.JordanParity
  StatMech.Onsager.RayFlipV StatMech.Onsager.RayFlipH
  StatMech.Onsager.EdgeUnique StatMech.Onsager.InteriorCells
  StatMech.Onsager.WalkCellRegion StatMech.Onsager.CellCount
  StatMech.Onsager.CellEuler StatMech.Onsager.CellEulerFaithful

variable {n : ℕ} [NeZero n]

/-! ### Interior cells exist -/

theorem exists_odd_cell_at_edge (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (k : Fin n) :
    ∃ c : ℤ × ℤ, rayParity d c.1 c.2 = 1 := by
  have hs := pos_succ d hclosed k
  have hflip : ∀ c e : ℤ × ℤ, rayParity d c.1 c.2 = rayParity d e.1 e.2 + 1 →
      ∃ c : ℤ × ℤ, rayParity d c.1 c.2 = 1 := by
    intro c e h
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (rayParity d e.1 e.2) with h0 | h1
    · exact ⟨c, by rw [h, h0, zero_add]⟩
    · exact ⟨e, h1⟩
  have hmid : ∀ a b, k ∈ midSet d a (b + 1) → ∃ c : ℤ × ℤ, rayParity d c.1 c.2 = 1 := fun a b h =>
    hflip (a, b) (a, b + 1)
      (rayParity_vflip d a b (midSet_card_odd_of_mem d hclosed hsimple hn a (b + 1) k h))
  have hstraddle : ∀ a b, k ∈ straddleSet d a b → ∃ c : ℤ × ℤ, rayParity d c.1 c.2 = 1 :=
    fun a b h => hflip (a, b) (a + 1, b)
      (rayParity_hflip d hclosed a b (straddleSet_card_odd_of_mem d hclosed hsimple hn a b k h))
  match hd : d k with
  | 0 => exact hmid (pos d k).1 ((pos d k).2 - 1) (by simp [midSet, isHorizEdge, hs, hd, stepOf])
  | 1 =>
      exact hstraddle ((pos d k).1 - 1) (pos d k).2 (by
        simp [straddleSet, isVertEdge, hs, hd, stepOf])
  | 2 =>
      exact hmid ((pos d k).1 - 1) ((pos d k).2 - 1) (by
        simp [midSet, isHorizEdge, hs, hd, stepOf, sub_eq_add_neg])
  | 3 =>
      exact hstraddle ((pos d k).1 - 1) ((pos d k).2 - 1) (by
        simp [straddleSet, isVertEdge, hs, hd, stepOf, sub_eq_add_neg])

theorem interiorCells_nonempty (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) : (interiorCells d hclosed).Nonempty := by
  obtain ⟨c, hc⟩ := exists_odd_cell_at_edge d hclosed hsimple hn 0
  exact ⟨c, (mem_interiorCells d hclosed c).2 hc⟩

/-- For a closed walk `d` with at least one step, a cell is outside the interior exactly when its
ray parity is `0`. -/
private theorem notMem_interiorCells_iff (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (p : ℤ × ℤ) :
    p ∉ interiorCells d hclosed ↔ rayParity d p.1 p.2 = 0 := by
  rw [InteriorCells.mem_interiorCells]
  generalize rayParity d p.1 p.2 = z
  revert z
  decide

section WalkRegion

variable {m : ℕ}

/-! ### The face structure of the polygon -/

/-- The connected component of the walk's face graph containing an interior cell. -/
noncomputable def oddComponent (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (c : interiorCells d hclosed) :
    (walkRegionGraph d hclosed hsimple).ConnectedComponent :=
  (walkRegionGraph d hclosed hsimple).connectedComponentMk (cellFace c.1)

theorem oddComponent_finite (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (c : interiorCells d hclosed) :
    (oddComponent d hclosed hsimple c).supp.Finite := by
  apply (jfc_whb_bounded_iff_ne_outer (walkP d hclosed hsimple)
    (oddComponent d hclosed hsimple c)).2
  intro heq
  have hreach : (walkRegionGraph d hclosed hsimple).Reachable (cellFace c.1)
      (beacon 2 (outerBoxRadius (walkP d hclosed hsimple) + 1)) :=
    ConnectedComponent.eq.mp heq
  have hpar := rayParity_eq_of_reachable d hclosed hsimple hreach
  have hc : rayParity d c.1.1 c.1.2 = 1 :=
    (mem_interiorCells d hclosed c.1).mp c.2
  simp [hc, outerBeacon_parity d hclosed hsimple] at hpar

/-- For a closed walk `d` with at least three steps that visits no site twice, any two finite
connected components of its face graph are equal. -/
private theorem component_eq_of_finite (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    {C E : (walkRegionGraph d hclosed hsimple).ConnectedComponent}
    (hC : C.supp.Finite) (hE : E.supp.Finite) : C = E :=
  congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp
    (StatMech.Onsager.JedBridge.walk_one_bounded_region d hclosed hsimple)).1.elim ⟨C, hC⟩ ⟨E, hE⟩)

theorem odd_cells_reachable (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (c e : interiorCells d hclosed) :
    (walkRegionGraph d hclosed hsimple).Reachable (cellFace c.1) (cellFace e.1) :=
  ConnectedComponent.eq.mp (component_eq_of_finite d hclosed hsimple
    (oddComponent_finite d hclosed hsimple c) (oddComponent_finite d hclosed hsimple e))

theorem even_cell_reaches_beacon (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (p : ℤ × ℤ) (hp : rayParity d p.1 p.2 = 0) :
    (walkRegionGraph d hclosed hsimple).Reachable (cellFace p)
      (beacon 2 (outerBoxRadius (walkP d hclosed hsimple) + 1)) := by
  by_contra hne
  obtain ⟨c, hc⟩ := interiorCells_nonempty d hclosed hsimple (by omega)
  have hfin := (jfc_whb_bounded_iff_ne_outer (walkP d hclosed hsimple) _).2
    fun h => hne (ConnectedComponent.eq.mp h)
  have hpar := rayParity_eq_of_reachable d hclosed hsimple (ConnectedComponent.eq.mp
    (component_eq_of_finite d hclosed hsimple hfin (oddComponent_finite d hclosed hsimple ⟨c, hc⟩)))
  simp [hp, (mem_interiorCells d hclosed c).mp hc] at hpar

theorem outside_cell_reaches_beacon (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (p : ℤ × ℤ) (hp : p ∉ InteriorCells.interiorCells d hclosed) :
    (walkRegionGraph d hclosed hsimple).Reachable (cellFace p)
      (beacon 2 (outerBoxRadius (walkP d hclosed hsimple) + 1)) :=
  even_cell_reaches_beacon d hclosed hsimple p ((notMem_interiorCells_iff d hclosed p).1 hp)

theorem vertical_sharedEdge_mem_regEdges_iff (S : Finset (ℤ × ℤ)) (x y : ℤ) :
    Sym2.map cellFace.symm
        (sharedPrimalEdge (cellFace (x, y)) (cellFace (x + 1, y))) ∈ StatMech.CellEulerChar.regEdges S ↔
      (x, y) ∈ S ∨ (x + 1, y) ∈ S := by
  change Sym2.map cellFace.symm (sharedPrimalEdge ![x, y] ![x + 1, y]) ∈
      StatMech.CellEulerChar.regEdges S ↔ _
  rw [sharedPrimalEdge_right]
  simp only [faceCorner10, faceCorner11, Sym2.map_mk, cellFace_symm]
  rw [StatMech.CellEulerChar.regEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨u, v⟩, hc, he⟩
    simp only [StatMech.CellEulerChar.cellEdges, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff, Prod.mk.injEq] at he
    rcases he with he | he | he | he <;>
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all <;> omega
  · rintro (hp | hq)
    · exact ⟨_, hp, by simp [StatMech.CellEulerChar.cellEdges]⟩
    · exact ⟨_, hq, by simp [StatMech.CellEulerChar.cellEdges]⟩

theorem horizontal_sharedEdge_mem_regEdges_iff (S : Finset (ℤ × ℤ)) (x y : ℤ) :
    Sym2.map cellFace.symm
        (sharedPrimalEdge (cellFace (x, y)) (cellFace (x, y + 1))) ∈ StatMech.CellEulerChar.regEdges S ↔
      (x, y) ∈ S ∨ (x, y + 1) ∈ S := by
  change Sym2.map cellFace.symm (sharedPrimalEdge ![x, y] ![x, y + 1]) ∈
      StatMech.CellEulerChar.regEdges S ↔ _
  rw [sharedPrimalEdge_top]
  simp only [faceCorner01, faceCorner11, Sym2.map_mk, cellFace_symm]
  rw [StatMech.CellEulerChar.regEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨u, v⟩, hc, he⟩
    simp only [StatMech.CellEulerChar.cellEdges, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff, Prod.mk.injEq] at he
    rcases he with he | he | he | he <;>
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all <;> omega
  · rintro (hp | hq)
    · exact ⟨_, hp, by simp [StatMech.CellEulerChar.cellEdges]⟩
    · exact ⟨_, hq, by simp [StatMech.CellEulerChar.cellEdges]⟩

theorem sharedEdge_mem_regEdges_iff (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ)
    (hlat : (hypercubicLattice 2).Adj (cellFace p) (cellFace q)) :
    Sym2.map cellFace.symm (sharedPrimalEdge (cellFace p) (cellFace q)) ∈
        StatMech.CellEulerChar.regEdges S ↔ p ∈ S ∨ q ∈ S := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  have hdist := hlat
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hdist
  simp only [cellFace_zero, cellFace_one] at hdist
  have hcases : (u = x + 1 ∧ v = y) ∨ (x = u + 1 ∧ v = y) ∨
      (u = x ∧ v = y + 1) ∨ (u = x ∧ y = v + 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vertical_sharedEdge_mem_regEdges_iff S x _
  · rw [sharedPrimalEdge_comm_of_adj hlat, or_comm]
    exact vertical_sharedEdge_mem_regEdges_iff S u _
  · exact horizontal_sharedEdge_mem_regEdges_iff S _ y
  · rw [sharedPrimalEdge_comm_of_adj hlat, or_comm]
    exact horizontal_sharedEdge_mem_regEdges_iff S _ v

theorem regEdge_of_mem_cellSkeleton_image (S : Finset (ℤ × ℤ))
    (e : Sym2 (Site 2))
    (he : e ∈ (imageGraph (cellSkeletonP S)).edgeSet) :
    Sym2.map cellFace.symm e ∈ StatMech.CellEulerChar.regEdges S := by
  induction e with
  | h f g =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := he
      exact hab

theorem outside_faceAdj_cellSkeleton (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ)
    (hp : p ∉ S) (hq : q ∉ S)
    (hlat : (hypercubicLattice 2).Adj (cellFace p) (cellFace q)) :
    (whb_faceRegion (imageGraph (cellSkeletonP S))).Adj (cellFace p) (cellFace q) := by
  rw [whb_faceRegion_adj]
  exact ⟨hlat, fun hedge => ((sharedEdge_mem_regEdges_iff S p q hlat).mp
    (regEdge_of_mem_cellSkeleton_image S _ hedge)).elim hp hq⟩

/-- For a closed walk `d` with at least three steps that visits no site twice, any two cells outside
its interior are joined by a path in the face graph of the 1-skeleton of the interior. -/
private theorem outside_cells_reachable_cellSkeleton (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    {p q : ℤ × ℤ} (hp : p ∉ InteriorCells.interiorCells d hclosed)
    (hq : q ∉ InteriorCells.interiorCells d hclosed) :
    (whb_faceRegion (imageGraph (cellSkeletonP (InteriorCells.interiorCells d hclosed)))).Reachable
      (cellFace p) (cellFace q) := by
  have lift : ∀ {f g : Site 2} (_ : (walkRegionGraph d hclosed hsimple).Walk f g),
      cellFace.symm f ∉ InteriorCells.interiorCells d hclosed →
      (whb_faceRegion (imageGraph
        (cellSkeletonP (InteriorCells.interiorCells d hclosed)))).Reachable f g := by
    intro f g w
    induction w with
    | nil => exact fun _ => Reachable.refl _
    | @cons a b _ hab _ ih =>
        intro ha
        have hb : cellFace.symm b ∉ InteriorCells.interiorCells d hclosed := by
          rw [notMem_interiorCells_iff] at ha ⊢
          exact (rayParity_eq_of_faceAdj d hclosed hsimple hab).symm.trans ha
        have hstep := outside_faceAdj_cellSkeleton _ _ _ ha hb (by simpa using hab.1)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hstep
        exact hstep.reachable.trans (ih hb)
  obtain ⟨w⟩ := (outside_cell_reaches_beacon d hclosed hsimple p hp).trans
    (outside_cell_reaches_beacon d hclosed hsimple q hq).symm
  exact lift w (by simpa only [Equiv.symm_apply_apply] using hp)

theorem outside_cell_reaches_beacon_cellSkeleton (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (p : ℤ × ℤ) (hp : p ∉ InteriorCells.interiorCells d hclosed) :
    (whb_faceRegion (imageGraph
      (cellSkeletonP (InteriorCells.interiorCells d hclosed)))).Reachable (cellFace p)
        (beacon 2 (outerBoxRadius (walkP d hclosed hsimple) + 1)) := by
  have hq : cellFace.symm (beacon 2 (outerBoxRadius (walkP d hclosed hsimple) + 1)) ∉
      InteriorCells.interiorCells d hclosed :=
    (notMem_interiorCells_iff d hclosed _).2 (outerBeacon_parity d hclosed hsimple)
  simpa only [Equiv.apply_symm_apply] using
    outside_cells_reachable_cellSkeleton d hclosed hsimple hp hq

theorem outside_cell_component_eq_outer (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (p : ℤ × ℤ) (hp : p ∉ InteriorCells.interiorCells d hclosed) :
    (whb_faceRegion (imageGraph
      (cellSkeletonP (InteriorCells.interiorCells d hclosed)))).connectedComponentMk (cellFace p) =
        jfc_whb_outerRegion (cellSkeletonP (InteriorCells.interiorCells d hclosed)) := by
  let P := cellSkeletonP (InteriorCells.interiorCells d hclosed)
  let R := outerBoxRadius (walkP d hclosed hsimple)
  let q : ℤ × ℤ := (0, (R : ℤ) + outerBoxRadius P + 2)
  have hq : q ∉ InteriorCells.interiorCells d hclosed := by
    rw [notMem_interiorCells_iff]
    refine rayParity_topOutside d _ _ (R : ℤ) (fun j => ?_) (by dsimp only [q]; omega)
    have hj : (pos d j).2.natAbs ≤ R := outerBoxRadius_spec (walkP d hclosed hsimple) j 1
    omega
  have hfar : cellFace q ∈ exterior 2 (outerBoxRadius P + 1) :=
    ⟨1, by simp only [cellFace_one, q]; omega⟩
  exact (ConnectedComponent.eq.mpr
    (outside_cells_reachable_cellSkeleton d hclosed hsimple hp hq)).trans
      (jfc_whb_exterior_in_outerRegion P hfar)

theorem occupiedBoundedFace_surjective (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) :
    Function.Surjective
      (occupiedBoundedFace (InteriorCells.interiorCells d hclosed)) := by
  rintro ⟨B, hB⟩
  induction B using ConnectedComponent.ind with
  | _ g =>
      by_cases hp : cellFace.symm g ∈ InteriorCells.interiorCells d hclosed
      · exact ⟨⟨_, hp⟩, Subtype.ext (congrArg (whb_faceRegion (imageGraph
          (cellSkeletonP _))).connectedComponentMk (cellFace.apply_symm_apply g))⟩
      · have hout := outside_cell_component_eq_outer d hclosed hsimple _ hp
        rw [Equiv.apply_symm_apply] at hout
        exact absurd (hout ▸ hB) (jfc_whb_outerRegion_infinite _)

theorem cellSkeleton_nullity_eq_card (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) :
    nullity (cellSkeleton (InteriorCells.interiorCells d hclosed)) =
      (InteriorCells.interiorCells d hclosed).card := by
  rw [← Nat.card_eq_finsetCard, Nat.card_eq_of_bijective _
    ⟨occupiedBoundedFace_injective _, occupiedBoundedFace_surjective d hclosed hsimple⟩]
  exact (jcb_boundedRegion_card_eq_nullity (cellSkeletonP _)).symm

theorem interior_cellSkeleton_connected (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) :
    (cellSkeleton (InteriorCells.interiorCells d hclosed)).Connected := by
  let S : Finset (ℤ × ℤ) := InteriorCells.interiorCells d hclosed
  have lift : ∀ {f g : Site 2} (_ : (walkRegionGraph d hclosed hsimple).Walk f g)
      (hf : cellFace.symm f ∈ S) (hg : cellFace.symm g ∈ S),
      (cellSkeleton S).Reachable (skeletonRepresentative S ⟨_, hf⟩)
        (skeletonRepresentative S ⟨_, hg⟩) := by
    intro f g w
    induction w with
    | nil => exact fun _ _ => Reachable.refl _
    | @cons a b _ hab _ ih =>
        intro ha hg
        have hb : cellFace.symm b ∈ S := by
          rw [InteriorCells.mem_interiorCells] at ha ⊢
          exact (rayParity_eq_of_faceAdj d hclosed hsimple hab).symm.trans ha
        exact (cell_representatives_reachable_of_adj S _ _ ha hb (by simpa using hab.1)).trans
          (ih hb hg)
  obtain ⟨c, hc⟩ := interiorCells_nonempty d hclosed hsimple (by omega)
  refine connected_iff_exists_forall_reachable _ |>.2 ⟨skeletonRepresentative S ⟨c, hc⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨w⟩ := odd_cells_reachable d hclosed hsimple ⟨c, hc⟩ ⟨e, he⟩
  exact (lift w hc he).trans (corner_reachable_lowerLeft S e he v hve).symm

theorem eulerChar_interiorCells_le_one (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) :
    eulerChar (InteriorCells.interiorCells d hclosed) ≤ 1 :=
  eulerChar_le_one_of_skeleton_connected _
    (interior_cellSkeleton_connected d hclosed hsimple)

theorem eulerChar_interiorCells_eq_one (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) :
    eulerChar (InteriorCells.interiorCells d hclosed) = 1 := by
  have hconn := interior_cellSkeleton_connected d hclosed hsimple
  have hnull := cellSkeleton_nullity_eq_card d hclosed hsimple
  have htree := hconn.card_vert_le_card_edgeSet_add_one
  rw [card_cellSkeleton_vertices, card_cellSkeleton_edges] at htree
  rw [nullity, card_components_eq_one_of_connected hconn, card_cellSkeleton_vertices,
    ← Nat.card_coe_set_eq, card_cellSkeleton_edges] at hnull
  rw [StatMech.Onsager.CellEulerBound.eulerChar_eq_regChi, regChi]
  omega

end WalkRegion

end StatMech.Onsager.GeneralInterior
