/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Finite enumeration of shifted torus half-turn tilings

On a rectangular torus of positive side lengths, with a finite type of tile designs with
decidable equality, the sum of fixed-tiling counts for a half-turn and an arbitrary design
permutation can be computed by enumerating assignments for each shift.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, equations (34) and (35) (p. 23).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Enumerating tilings fixed by shifted torus half-turns.** For positive side lengths and a
finite type of tile designs with decidable equality, the half-turn shift sum for any design
permutation can be computed by filtering all assignments for each pair of shifts and adding
the resulting cardinalities. -/
public theorem torusShiftSum_cellR2_eq_sum_card_filter {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) :
    torusShiftSum n m (cellR2 n m) σ = ∑ a : ZMod n, ∑ b : ZMod m,
      (Finset.univ.filter fun F : ZMod n × ZMod m → T =>
        ∀ c : ZMod n × ZMod m, F (-1 - (c.1 + a), -1 - (c.2 + b)) = σ (F c)).card := by
  simp only [torusShiftSum, cellR2, fixedTilingCount]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Fintype.card_subtype _

end MetaMathlibExt
