/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenOdd

/-!
# Half-turn fixed tilings of odd-by-even rectangular tori

For positive odd width and positive even height, with a finite type of tile designs with
decidable equality and a design permutation `σ` satisfying `σ ^ 2 = 1`, the rectangular
torus half-turn count follows from the even-by-odd case. Swapping coordinates transposes
the shifts and transports the fixed tilings by precomposition.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences **27** (2024), Article 24.6.1, Theorem 35, equation (32c),
  p. 23 (proof continues on p. 24).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf
* `rectangularTorus_r2_even_odd` in
  `MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenOdd`.
-/

namespace MetaMathlibExt

/-- **Half-turn fixed points on the rectangular torus, $n$ odd and $m$ even.** Let $T$ be a
finite set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive
odd integer and $m$ a positive even integer. For a shift
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$2\,\mathrm{fxpt} = nm\left(t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-1}\,t_{r^2}^2\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_odd_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Odd n) (hm : Even m) :
    2 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2) := by
  have hsum : torusShiftSum n m (cellR2 n m) σ = torusShiftSum m n (cellR2 m n) σ := by
    unfold torusShiftSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    unfold fixedTilingCount
    let e := Equiv.prodComm (ZMod n) (ZMod m)
    refine Fintype.card_congr ((e.arrowCongr (Equiv.refl T)).subtypeEquiv ?_)
    intro F
    constructor
    · intro h c
      exact h (e.symm c)
    · intro h c
      exact h (e c)
  rw [hsum]
  simpa only [Nat.mul_comm m n] using rectangularTorus_r2_even_odd m n σ hσ hm hn

end MetaMathlibExt
