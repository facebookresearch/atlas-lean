/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Finite computations for grid tilings

A fixed-tiling count can be computed by filtering the finite set of all maps from cells to
labels. For rectangular half-turns, natural-number coordinates give an alternative to
subtraction in the residue rings.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, equation (3) and its proof (pp. 13–14).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

/-- **Fixed tilings by finite enumeration.** For finite sets of cells and tiles with decidable
equality, filtering all assignments by the fixed-tiling condition gives the fixed-tiling count
for any cell map and tile permutation. -/
public theorem fixedTilingCount_eq_card_filter {α T : Type*} [Fintype α] [DecidableEq α]
    [Fintype T] [DecidableEq T] (φ : α → α) (σ : Equiv.Perm T) :
    fixedTilingCount φ σ = (Finset.univ.filter fun F : α → T => ∀ c, F (φ c) = σ (F c)).card := by
  rw [fixedTilingCount, Fintype.card_subtype]

/-- **Half-turn in natural coordinates.** On a positive `n × m` grid, subtracting each cell's
natural coordinate from the last index of that side gives the corresponding half-turn coordinate,
cast back to the residue ring. -/
public theorem cellR2_eq_natCast (n m : ℕ) [NeZero n] [NeZero m] (c : ZMod n × ZMod m) :
    cellR2 n m c = (↑(n - 1 - c.1.val), ↑(m - 1 - c.2.val)) := by
  have coord {k : ℕ} [NeZero k] (x : ZMod k) : (-1 - x : ZMod k) = ↑(k - 1 - x.val) := by
    have hx := ZMod.val_lt x
    rw [Nat.cast_sub (show x.val ≤ k - 1 by omega),
      Nat.cast_sub (show 1 ≤ k by omega), ZMod.natCast_zmod_val,
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  exact Prod.ext (coord c.1) (coord c.2)

end MetaMathlibExt
