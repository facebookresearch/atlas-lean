/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RectangularGridHalfTurnOdd
import Mathlib.Tactic.LinearCombination

/-!
# Half-turn fixed tilings of odd-by-odd cylinders

On a cylinder with positive odd side lengths, a horizontal shift followed by a half-turn is
conjugate to the unshifted half-turn by a translation by half the shift. For a finite type of
tile designs with decidable equality and a design permutation whose square is the identity,
each shift therefore contributes the odd-area rectangular-grid count.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, pp. 1–86, Theorem 29,
  equation (22c) (pp. 18–19). The proof uses the odd case of Lemma 25 (p. 16) to halve the
  shift and the rectangular-grid case of Theorem 22 (pp. 13–14) at zero shift.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The cylinder enumeration `cylinderShiftSum_cellR2_eq_sum_card_filter` in
  `MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings` follows its torus analogue
  `torusShiftSum_cellR2_eq_sum_card_filter` in
  `MathlibExt.Combinatorics.Enumerative.TorusHalfTurnEnumeration`.
-/

namespace MetaMathlibExt

private theorem card_filter_shifted_half_turn {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hn : Odd n) (a : ZMod n) :
    (Finset.univ.filter fun F : ZMod n × ZMod m → T =>
      ∀ c : ZMod n × ZMod m, F (-1 - (c.1 + a), -1 - c.2) = σ (F c)).card =
      fixedTilingCount (cellR2 n m) σ := by
  obtain ⟨b, hb⟩ : ∃ b : ZMod n, b = -1 - b - (-1 - a) := by
    change Set.Nonempty {b : ZMod n | b = -1 - b - (-1 - a)}
    rw [reflection_shift_solutions_odd n (-1 - a) hn]
    exact Set.singleton_nonempty _
  have hab : b + b = a := by linear_combination hb
  let e : ZMod n × ZMod m ≃ ZMod n × ZMod m := (Equiv.addRight b).prodCongr (Equiv.refl _)
  let φ (c : ZMod n × ZMod m) : ZMod n × ZMod m := (-1 - (c.1 + a), -1 - c.2)
  have he (c : ZMod n × ZMod m) : e (φ c) = cellR2 n m (e c) := by
    apply Prod.ext
    · change -1 - (c.1 + a) + b = -1 - (c.1 + b)
      linear_combination hab
    · rfl
  -- Precomposition by the translation takes an unshifted fixed tiling to a shifted one.
  let reindex : {F : ZMod n × ZMod m → T // ∀ c, F (cellR2 n m c) = σ (F c)} ≃
      {F : ZMod n × ZMod m → T // ∀ c, F (φ c) = σ (F c)} :=
    (e.symm.arrowCongr (Equiv.refl T)).subtypeEquiv fun F => by
      change (∀ c, F (cellR2 n m c) = σ (F c)) ↔ ∀ c, F (e (φ c)) = σ (F (e c))
      simp only [he]
      exact e.surjective.forall
  rw [← Fintype.card_subtype, fixedTilingCount]
  exact Fintype.card_congr reindex.symm

/-- **Cylinder fixed-tiling count for the half-turn when $m$ and $n$ are odd.** Let $T$ be a
finite set of tile designs, let $n, m \ge 1$ both be odd, and let $\sigma$ be a permutation of
$T$ with $\sigma^2 = 1$. Let $r^2$ be the cell map $(x, y) \mapsto (-1 - x, -1 - y)$ of
$\mathbb{Z}/n \times \mathbb{Z}/m$, and let $t$ be the number of designs fixed by $\sigma$. Then
the cylinder shift sum of $r^2$ and $\sigma$ equals $n \cdot |T|^{(nm - 1)/2} \cdot t$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 29. -/
public theorem cylinder_r2_odd_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) (hn : Odd n) :
    cylinderShiftSum n m (cellR2 n m) σ =
      n * Fintype.card T ^ ((n * m - 1) / 2) * tileFixedCount σ 1 := by
  have hgrid := rectangularGrid_r2_odd n m σ hσ (hn.mul hm)
  rw [cylinderShiftSum_cellR2_eq_sum_card_filter,
    Finset.sum_const_nat (fun a _ => (card_filter_shifted_half_turn n m σ hn a).trans hgrid),
    Finset.card_univ, ZMod.card, mul_assoc]

end MetaMathlibExt
