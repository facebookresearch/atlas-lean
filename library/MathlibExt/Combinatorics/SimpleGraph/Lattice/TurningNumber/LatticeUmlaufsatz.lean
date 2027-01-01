/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LatticePolygonInterior
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerE
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerN
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerS
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerW
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.PinchFree
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TurningTelescope
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCornerSum
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellEuler
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellGaussBonnet
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.DirectionWalk
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.JordanParity
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.Orientation
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.RayFlipH
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.RayFlipV
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkVertices

/-!
# Hopf's Umlaufsatz for lattice polygons

The total turning of a simple closed lattice walk is `±2π`, so its Kac-Ward turning product is `-1`.

For a simple closed walk in `ℤ²` without U-turns, with direction sequence `d`, the parity of the
cell to the left of each step is constant along the walk: straight steps and left turns preserve it
directly, right turns by a corner analysis. Comparing corner counts of the interior region (Euler
characteristic one) with the turns of the walk gives `∑ᵢ turn(dᵢ, dᵢ₊₁) = ±4` quarter turns, the
discrete form of Hopf's Umlaufsatz (rotation index `±1`). With `ω ^ 2 = i` the turning product along
the walk is therefore `ω^{±4} = -1`. This sign is the reason the Kac-Ward weight of a simple loop is
`-x^{length}`.

See also `MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz.hopf_umlaufsatz` in
`MathlibExt.Geometry.HopfUmlaufsatz`, the Umlaufsatz of smooth plane curves; the result here is its
lattice-polygon analogue.

## Main results

* `leftParity_const_general`: the left-cell parity is constant along a simple polygon
* `turnSum_eq_four_or_neg_four`: Hopf's Umlaufsatz: total turning `±4` quarter turns
* `turnWeightProduct_eq_neg_one`: the turning product of a simple polygon is `-1`

## References

* H. Whitney, *On regular closed curves in the plane*, Compositio Math. 4 (1937) 276-284
* H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2 (1935)
  50-62
* M. Kac and J. C. Ward, *A combinatorial solution of the two-dimensional Ising model*, Phys. Rev.
  88 (1952) 1332-1337
-/

@[expose] public section

namespace StatMech.Onsager.GeneralUmlaufsatz

open Finset
open Fin.NatCast
open StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind
  StatMech.Onsager.WalkCrossing StatMech.Onsager.JordanParity
  StatMech.Onsager.RayFlipV StatMech.Onsager.RayFlipH
  StatMech.Onsager.EdgeUnique StatMech.Onsager.InteriorCells
  StatMech.Onsager.WalkCellBridge StatMech.Onsager.Orientation
  StatMech.Onsager.CellCount StatMech.Onsager.CellEuler
  StatMech.Onsager.CellPinch StatMech.Onsager.PinchFree
  StatMech.Onsager.StraightCorner StatMech.Onsager.LeftCornerN
  StatMech.Onsager.LeftCornerE StatMech.Onsager.LeftCornerW
  StatMech.Onsager.LeftCornerS StatMech.Onsager.WalkCornerSum
  StatMech.Onsager.CellGaussBonnetGlobal

variable {n : ℕ} [NeZero n]

theorem zmod2_add_one_add_one (z : ZMod 2) : z = (z + 1) + 1 := by
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl <;> decide

/-! ### Right turns -/

/-- Let `d` be a simple closed walk with at least three steps, and `(vx, vy)` a lattice vertex.
Suppose the two cells at one diagonal of `(vx, vy)` (north-west and south-east, or north-east and
south-west) both have ray parity `p`, and one of the four cells at `(vx, vy)` has parity `p + 1`.
Then the corner weight of the interior region at `(vx, vy)` is `-1` if `p = 1` and `1` if
`p = 0`. -/
private theorem cornerWeight_of_diagonal_pair (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (vx vy : ℤ) (p : ZMod 2)
    (hdiag : (rayParity d (vx - 1) vy = p ∧ rayParity d vx (vy - 1) = p) ∨
      (rayParity d vx vy = p ∧ rayParity d (vx - 1) (vy - 1) = p))
    (hodd : rayParity d vx vy = p + 1 ∨ rayParity d (vx - 1) vy = p + 1 ∨
      rayParity d vx (vy - 1) = p + 1 ∨ rayParity d (vx - 1) (vy - 1) = p + 1) :
    cornerWeight (cornerCount (interiorCells d hclosed) (vx, vy)) =
      if p = 1 then (-1 : ℤ) else 1 := by
  have hnp := pinch_free d hclosed hsimple (vx, vy)
  have hcc := cornerCount_interior_eq d hclosed vx vy
  simp only [pinchAt, mem_interiorCells] at hnp
  generalize rayParity d vx vy = ne at *
  generalize rayParity d (vx - 1) vy = nw at *
  generalize rayParity d vx (vy - 1) = se at *
  generalize rayParity d (vx - 1) (vy - 1) = sw at *
  generalize cornerCount (interiorCells d hclosed) (vx, vy) = k at *
  -- pinch-freeness forces the fourth cell to agree with the diagonal: three cells have parity `p`
  have hk : (k : ℤ) = if p = 1 then 3 else 1 := by
    rw [hcc]
    clear hcc
    revert hnp
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) p with rfl | rfl <;>
      revert ne nw se sw <;> decide
  split_ifs at hk ⊢ <;> norm_cast at hk <;> subst hk <;> decide

theorem cornerWeight_rightPattern (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (vx vy : ℤ)
    (hNW : rayParity d (vx - 1) vy = rayParity d (vx - 1) (vy - 1) + 1)
    (hSE : rayParity d vx (vy - 1) = rayParity d (vx - 1) (vy - 1) + 1) :
    cornerWeight (cornerCount (interiorCells d hclosed) (vx, vy)) =
      if rayParity d (vx - 1) vy = 1 then (-1 : ℤ) else 1 :=
  cornerWeight_of_diagonal_pair d hclosed hsimple hn vx vy (rayParity d (vx - 1) vy)
    (Or.inl ⟨rfl, hSE.trans hNW.symm⟩)
    (Or.inr (Or.inr (Or.inr (by rw [hNW]; exact zmod2_add_one_add_one _))))

theorem cornerWeight_rightPattern_NWSE_NE (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (vx vy : ℤ)
    (hNW : rayParity d (vx - 1) vy = rayParity d vx vy + 1)
    (hSE : rayParity d vx (vy - 1) = rayParity d vx vy + 1) :
    cornerWeight (cornerCount (interiorCells d hclosed) (vx, vy)) =
      if rayParity d (vx - 1) vy = 1 then (-1 : ℤ) else 1 :=
  cornerWeight_of_diagonal_pair d hclosed hsimple hn vx vy (rayParity d (vx - 1) vy)
    (Or.inl ⟨rfl, hSE.trans hNW.symm⟩)
    (Or.inl (by rw [hNW]; exact zmod2_add_one_add_one _))

theorem cornerWeight_rightPattern_NESW_NW (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (vx vy : ℤ)
    (hNE : rayParity d vx vy = rayParity d (vx - 1) vy + 1)
    (hSW : rayParity d (vx - 1) (vy - 1) = rayParity d (vx - 1) vy + 1) :
    cornerWeight (cornerCount (interiorCells d hclosed) (vx, vy)) =
      if rayParity d vx vy = 1 then (-1 : ℤ) else 1 :=
  cornerWeight_of_diagonal_pair d hclosed hsimple hn vx vy (rayParity d vx vy)
    (Or.inr ⟨rfl, hSW.trans hNE.symm⟩)
    (Or.inr (Or.inl (by rw [hNE]; exact zmod2_add_one_add_one _)))

theorem cornerWeight_rightPattern_NESW_SE (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (vx vy : ℤ)
    (hNE : rayParity d vx vy = rayParity d vx (vy - 1) + 1)
    (hSW : rayParity d (vx - 1) (vy - 1) = rayParity d vx (vy - 1) + 1) :
    cornerWeight (cornerCount (interiorCells d hclosed) (vx, vy)) =
      if rayParity d vx vy = 1 then (-1 : ℤ) else 1 :=
  cornerWeight_of_diagonal_pair d hclosed hsimple hn vx vy (rayParity d vx vy)
    (Or.inr ⟨rfl, hSW.trans hNE.symm⟩)
    (Or.inr (Or.inr (Or.inl (by rw [hNE]; exact zmod2_add_one_add_one _))))

/-- An edge of a simple closed walk `d` with at least three steps separates two cells of different
ray parity. If step `k` lies in `midSet d a b` (the horizontal edge from `(a, b)` to `(a + 1, b)`),
the cells `(a, b - 1)` and `(a, b)` have different parities. If step `k` lies in
`straddleSet d (a - 1) b` (the vertical edge from `(a, b)` to `(a, b + 1)`), the cells
`(a - 1, b)` and `(a, b)` have different parities. -/
private theorem rayParity_flip_across_walk_edge (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n)
    (a b : ℤ) (k : Fin n) :
    (k ∈ midSet d a b → rayParity d a (b - 1) = rayParity d a b + 1) ∧
      (k ∈ straddleSet d (a - 1) b → rayParity d (a - 1) b = rayParity d a b + 1) := by
  constructor
  · intro hk
    have h := rayParity_vflip d a (b - 1)
      (by
        rw [sub_add_cancel]
        exact midSet_card_odd_of_mem d hclosed hsimple hn a b k hk)
    rwa [sub_add_cancel] at h
  · intro hk
    have h := rayParity_hflip d hclosed (a - 1) b
      (straddleSet_card_odd_of_mem d hclosed hsimple hn (a - 1) b k hk)
    rwa [sub_add_cancel] at h

/-- Let `d` be a simple closed walk with at least three steps whose step `k` goes in direction `w`.
Seen from the start `pos d k`, the cell to the left of step `k` is `leftCell w` and the cell to its
right is `leftCell (w + 3)`; seen from the end `pos d (k + 1)`, they are `leftCell (w + 1)` and
`leftCell (w + 2)`. The left cell has ray parity `leftParity d k`, which is one more than the ray
parity of the right cell. -/
private theorem leftParity_eq_of_direction (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n)
    (k : Fin n) (w : Fin 4) (hk : d k = w) :
    (leftParity d k = rayParity d (leftCell w (pos d k)).1 (leftCell w (pos d k)).2 ∧
      leftParity d k =
        rayParity d (leftCell (w + 3) (pos d k)).1 (leftCell (w + 3) (pos d k)).2 + 1) ∧
    leftParity d k =
        rayParity d (leftCell (w + 1) (pos d (k + 1))).1 (leftCell (w + 1) (pos d (k + 1))).2 ∧
      leftParity d k =
        rayParity d (leftCell (w + 2) (pos d (k + 1))).1 (leftCell (w + 2) (pos d (k + 1))).2 +
          1 := by
  have hs := pos_succ d hclosed k
  rw [hk] at hs
  have hcell : leftCell (w + 1) (pos d (k + 1)) = leftCell w (pos d k) ∧
      leftCell (w + 2) (pos d (k + 1)) = leftCell (w + 3) (pos d k) := by
    rw [hs]
    fin_cases w <;> simp [leftCell, stepOf, Prod.ext_iff, sub_eq_add_neg]
  have hflip := rayParity_flip_across_walk_edge d hclosed hsimple hn
  unfold leftParity
  rw [hcell.1, hcell.2, and_self_iff, hk]
  refine ⟨rfl, ?_⟩
  fin_cases w
  · have h := (hflip (pos d k).1 (pos d k).2 k).1 (mem_filter.2
      ⟨mem_univ k, by simp [isHorizEdge, hk, hs, stepOf]⟩)
    exact (zmod2_add_one_add_one _).trans (congrArg (· + 1) h.symm)
  · exact (hflip (pos d k).1 (pos d k).2 k).2 (mem_filter.2
      ⟨mem_univ k, by simp [isVertEdge, hk, hs, stepOf]⟩)
  · exact (hflip ((pos d k).1 - 1) (pos d k).2 k).1 (mem_filter.2
      ⟨mem_univ k, by simp [isHorizEdge, hk, hs, stepOf, sub_eq_add_neg]⟩)
  · have h := (hflip (pos d k).1 ((pos d k).2 - 1) k).2 (mem_filter.2
      ⟨mem_univ k, by simp [isVertEdge, hk, hs, stepOf, sub_eq_add_neg]⟩)
    exact (zmod2_add_one_add_one _).trans (congrArg (· + 1) h.symm)

theorem rightTurn_ES (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n) (i : Fin n)
    (hei : d i = 0) (he : d (i + 1) = 3) :
    leftParity d i = leftParity d (i + 1) ∧
      cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) =
        -(if leftParity d (i + 1) = 1 then (1 : ℤ) else -1) := by
  obtain ⟨-, hNW, hin⟩ := leftParity_eq_of_direction d hclosed hsimple hn i 0 hei
  obtain ⟨⟨hSE, hout⟩, -⟩ := leftParity_eq_of_direction d hclosed hsimple hn (i + 1) 3 he
  have h : leftParity d i = leftParity d (i + 1) := hin.trans hout.symm
  refine ⟨h, ?_⟩
  rw [neg_ite, neg_neg, ← h, hNW]
  exact cornerWeight_rightPattern d hclosed hsimple hn _ _ (hNW.symm.trans hin)
    (hSE.symm.trans hout)

theorem rightTurn_SW (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n) (i : Fin n)
    (hei : d i = 3) (he : d (i + 1) = 2) :
    leftParity d i = leftParity d (i + 1) ∧
      cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) =
        -(if leftParity d (i + 1) = 1 then (1 : ℤ) else -1) := by
  obtain ⟨-, hNE, hin⟩ := leftParity_eq_of_direction d hclosed hsimple hn i 3 hei
  obtain ⟨⟨hSW, hout⟩, -⟩ := leftParity_eq_of_direction d hclosed hsimple hn (i + 1) 2 he
  have h : leftParity d i = leftParity d (i + 1) := hin.trans hout.symm
  refine ⟨h, ?_⟩
  rw [neg_ite, neg_neg, ← h, hNE]
  exact cornerWeight_rightPattern_NESW_NW d hclosed hsimple hn _ _ (hNE.symm.trans hin)
    (hSW.symm.trans hout)

theorem rightTurn_WN (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n) (i : Fin n)
    (hei : d i = 2) (he : d (i + 1) = 1) :
    leftParity d i = leftParity d (i + 1) ∧
      cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) =
        -(if leftParity d (i + 1) = 1 then (1 : ℤ) else -1) := by
  obtain ⟨-, hSE, hin⟩ := leftParity_eq_of_direction d hclosed hsimple hn i 2 hei
  obtain ⟨⟨hNW, hout⟩, -⟩ := leftParity_eq_of_direction d hclosed hsimple hn (i + 1) 1 he
  have h : leftParity d i = leftParity d (i + 1) := hin.trans hout.symm
  refine ⟨h, ?_⟩
  rw [neg_ite, neg_neg, hNW]
  exact cornerWeight_rightPattern_NWSE_NE d hclosed hsimple hn _ _ (hNW.symm.trans hout)
    (hSE.symm.trans hin)

theorem rightTurn_NE (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n) (i : Fin n)
    (hei : d i = 1) (he : d (i + 1) = 0) :
    leftParity d i = leftParity d (i + 1) ∧
      cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) =
        -(if leftParity d (i + 1) = 1 then (1 : ℤ) else -1) := by
  obtain ⟨-, hSW, hin⟩ := leftParity_eq_of_direction d hclosed hsimple hn i 1 hei
  obtain ⟨⟨hNE, hout⟩, -⟩ := leftParity_eq_of_direction d hclosed hsimple hn (i + 1) 0 he
  have h : leftParity d i = leftParity d (i + 1) := hin.trans hout.symm
  refine ⟨h, ?_⟩
  rw [neg_ite, neg_neg, hNE]
  exact cornerWeight_rightPattern_NESW_SE d hclosed hsimple hn _ _ (hNE.symm.trans hout)
    (hSW.symm.trans hin)

theorem rightTurn (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n) (i : Fin n)
    (hr : d (i + 1) - d i = 3) :
    leftParity d i = leftParity d (i + 1) ∧
      cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) =
        -(if leftParity d (i + 1) = 1 then (1 : ℤ) else -1) := by
  rcases (by decide : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) (d i) with
    hdi | hdi | hdi | hdi
  · have hdn : d (i + 1) = 3 := by
      have h := sub_eq_iff_eq_add.mp hr
      simpa [hdi, add_comm] using h
    exact rightTurn_ES d hclosed hsimple hn i hdi hdn
  · have hdn : d (i + 1) = 0 := by
      have h := sub_eq_iff_eq_add.mp hr
      simpa [hdi, add_comm] using h
    exact rightTurn_NE d hclosed hsimple hn i hdi hdn
  · have hdn : d (i + 1) = 1 := by
      have h := sub_eq_iff_eq_add.mp hr
      simpa [hdi, add_comm] using h
    exact rightTurn_WN d hclosed hsimple hn i hdi hdn
  · have hdn : d (i + 1) = 2 := by
      have h := sub_eq_iff_eq_add.mp hr
      simpa [hdi, add_comm] using h
    exact rightTurn_SW d hclosed hsimple hn i hdi hdn

/-! ### Turn exponents -/

theorem turn_cases (mu nu : Fin 4) (hnu : nu ≠ mu + 2) :
    nu - mu = 0 ∨ nu - mu = 1 ∨ nu - mu = 3 := by
  rcases (by decide : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) (nu - mu) with
    h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exfalso
    apply hnu
    have heq := sub_eq_iff_eq_add.mp h
    simpa [add_comm] using heq
  · exact Or.inr (Or.inr h)

theorem ons_turnPow_eq_of_turn_zero {mu nu : Fin 4} (h : nu - mu = 0) :
    ons_turnPow mu nu = 0 := by
  have heq : nu = mu := sub_eq_zero.mp h
  simp [ons_turnPow, heq]

theorem ons_turnPow_eq_of_turn_one {mu nu : Fin 4} (h : nu - mu = 1) :
    ons_turnPow mu nu = 1 := by
  have heq := sub_eq_iff_eq_add.mp h
  have heq' : nu = mu + 1 := by simpa [add_comm] using heq
  rw [heq']
  fin_cases mu <;> decide

theorem ons_turnPow_eq_of_turn_three {mu nu : Fin 4} (h : nu - mu = 3) :
    ons_turnPow mu nu = -1 := by
  have heq := sub_eq_iff_eq_add.mp h
  have heq' : nu = mu + 3 := by simpa [add_comm] using heq
  rw [heq']
  fin_cases mu <;> decide

/-! ### Constancy of the left parity -/

theorem leftParity_step_general (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (hnu : ∀ i, d (i + 1) ≠ d i + 2) (i : Fin n) :
    leftParity d i = leftParity d (i + 1) := by
  rcases turn_cases (d i) (d (i + 1)) (hnu i) with h0 | h1 | h3
  · exact leftCell_parity_eq_of_straight d hclosed hsimple i (sub_eq_zero.mp h0)
  · unfold leftParity
    rw [leftCell_eq_of_leftTurn d hclosed i h1]
  · exact (rightTurn d hclosed hsimple hn i h3).1

theorem leftParity_const_general (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (hnu : ∀ i, d (i + 1) ≠ d i + 2) (k : Fin n) :
    leftParity d k = leftParity d 0 := by
  have haux : ∀ m : ℕ, leftParity d (Nat.cast m) = leftParity d 0 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
        have hcast : (Nat.cast (j + 1) : Fin n) = Nat.cast j + 1 := by
          apply Fin.ext
          rw [Fin.val_natCast, Fin.val_add, Fin.val_natCast, Fin.val_one',
            Nat.add_mod (j % n) (1 % n) n, Nat.mod_mod_of_dvd _ (dvd_refl n),
            Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod]
        rw [hcast, ← leftParity_step_general d hclosed hsimple hn hnu (Nat.cast j), ih]
  have h := haux k.val
  rwa [Fin.cast_val_eq_self] at h

theorem cornerWeight_master_general (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (hnu : ∀ i, d (i + 1) ≠ d i + 2) (i : Fin n) :
    cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) =
      (if leftParity d 0 = 1 then (1 : ℤ) else -1) *
        ons_turnPow (d i) (d (i + 1)) := by
  rcases turn_cases (d i) (d (i + 1)) (hnu i) with h0 | h1 | h3
  · have hst := sub_eq_zero.mp h0
    rw [cornerWeight_straight d hclosed hsimple i hst,
      ons_turnPow_eq_of_turn_zero h0]
    ring
  · have hlp : rayParity d (leftCell (d (i + 1)) (pos d (i + 1))).1
        (leftCell (d (i + 1)) (pos d (i + 1))).2 = leftParity d 0 :=
      leftParity_const_general d hclosed hsimple hn hnu (i + 1)
    have hei : d i = d (i + 1) - 1 := by
      rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add.mp h1]
      abel
    rw [ons_turnPow_eq_of_turn_one h1, mul_one]
    rcases (by decide : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3)
        (d (i + 1)) with hd | hd | hd | hd
    · rw [cornerWeight_leftTurn_E d hclosed hsimple hn i (by rw [hei, hd]; decide) hd, hlp]
    · rw [cornerWeight_leftTurn_N d hclosed hsimple hn i (by rw [hei, hd]; decide) hd, hlp]
    · rw [cornerWeight_leftTurn_W d hclosed hsimple hn i (by rw [hei, hd]; decide) hd, hlp]
    · rw [cornerWeight_leftTurn_S d hclosed hsimple hn i (by rw [hei, hd]; decide) hd, hlp]
  · have hr := (rightTurn d hclosed hsimple hn i h3).2
    have hlp := leftParity_const_general d hclosed hsimple hn hnu (i + 1)
    rw [hr, hlp, ons_turnPow_eq_of_turn_three h3]
    ring

/-! ### The rotation index -/

theorem cornerDiff_eq_sign_mul_turnSum (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (hnu : ∀ i, d (i + 1) ≠ d i + 2) :
    cornerDiff (interiorCells d hclosed) =
      (if leftParity d 0 = 1 then (1 : ℤ) else -1) *
        ∑ i, ons_turnPow (d i) (d (i + 1)) := by
  rw [cornerDiff_interior_eq_walk_sum d hclosed hsimple,
    ← Equiv.sum_comp (Equiv.addRight (1 : Fin n))
      (fun k => cornerWeight (cornerCount (interiorCells d hclosed) (pos d k)))]
  simp only [Equiv.coe_addRight]
  rw [Finset.sum_congr rfl
    (fun i _ => cornerWeight_master_general d hclosed hsimple hn hnu i),
    ← Finset.mul_sum]

theorem turnSum_eq_four_or_neg_four' {m : ℕ} (d : Fin (m + 3) → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hnu : ∀ i, d (i + 1) ≠ d i + 2) :
    (∑ i, ons_turnPow (d i) (d (i + 1))) = 4 ∨
      (∑ i, ons_turnPow (d i) (d (i + 1))) = -4 := by
  have hn : 3 ≤ m + 3 := by omega
  have hwalk := cornerDiff_eq_sign_mul_turnSum d hclosed hsimple hn hnu
  have hgb := cornerDiff_eq (interiorCells d hclosed)
  have hpinch := pinchCount_eq_zero d hclosed hsimple
  have hchi :=
    StatMech.Onsager.GeneralInterior.eulerChar_interiorCells_eq_one d hclosed hsimple
  rw [hchi, hpinch] at hgb
  norm_num at hgb
  by_cases hleft : leftParity d 0 = 1
  · left
    rw [ite_eq_left hleft, one_mul] at hwalk
    exact hwalk.symm.trans hgb
  · right
    rw [ite_eq_right hleft] at hwalk
    omega

/-- **Hopf's Umlaufsatz** for lattice polygons. A simple closed walk in `ℤ²` with at least three
steps and no U-turns has total turning `±4` quarter turns, that is rotation index `±1` (H. Hopf,
*Über die Drehung der Tangenten und Sehnen ebener Kurven*, 1935). -/
theorem turnSum_eq_four_or_neg_four (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (hnu : ∀ i, d (i + 1) ≠ d i + 2) :
    (∑ i, ons_turnPow (d i) (d (i + 1))) = 4 ∨
      (∑ i, ons_turnPow (d i) (d (i + 1))) = -4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact turnSum_eq_four_or_neg_four' d hclosed hsimple hnu

theorem turnWeightProduct_eq_neg_one (omega : ℂ) (homega : omega ≠ 0)
    (hI : omega ^ 2 = Complex.I) (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0) (hsimple : Function.Injective (pos d))
    (hn : 3 ≤ n) (hnu : ∀ i, d (i + 1) ≠ d i + 2) :
    ∏ i, ons_turnW omega (d i) (d (i + 1)) = -1 := by
  calc
    (∏ i, ons_turnW omega (d i) (d (i + 1))) =
        ∏ i, omega ^ ons_turnPow (d i) (d (i + 1)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact ons_turnW_eq_zpow omega _ _ (hnu i)
    _ = omega ^ (∑ i, ons_turnPow (d i) (d (i + 1))) :=
      ons_prod_zpow omega homega _ _
    _ = -1 := by
      rcases turnSum_eq_four_or_neg_four d hclosed hsimple hn hnu with h | h
      · rw [h]
        simpa [zpow_ofNat] using ons_omega_pow_four omega hI
      · rw [h, show (-4 : ℤ) = -(4 : ℤ) by norm_num, zpow_neg,
          show omega ^ (4 : ℤ) = omega ^ (4 : ℕ) by exact zpow_natCast omega 4,
          ons_omega_pow_four omega hI]
        norm_num

end StatMech.Onsager.GeneralUmlaufsatz
