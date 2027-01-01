/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import Mathlib.Tactic.Ring

/-!
# Half-turn fixed tilings of even-by-odd rectangular tori

For a positive even width, a positive odd height, and a finite type of tile designs with
an involutive design permutation, a shifted half-turn has zero or two fixed cells according
as the horizontal shift is even or odd. A fixed cell must carry a fixed design; on a pair of
exchanged cells one design can be chosen freely. Translation by one pairs the shifts of
opposite parity.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Lemma 25 (pp. 16–17) and Theorem 35,
  equation (32c) (p. 23). <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The distinct-root argument adapts `card_reflection_shift_solutions_even` in
  `MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenEven`
  (<https://github.com/facebookresearch/atlas-lean/pull/13633>).
-/

open scoped BigOperators

namespace MetaMathlibExt

private theorem card_shiftedHalfTurn_fixed_even_odd (n m : ℕ) [NeZero n] [NeZero m]
    (hn : Even n) (hm : Odd m) (a : ZMod n) (b : ZMod m) :
    Fintype.card {c : ZMod n × ZMod m // cellR2 n m (c.1 + a, c.2 + b) = c} =
      if Odd a.val then 2 else 0 := by
  let e : {c : ZMod n × ZMod m // cellR2 n m (c.1 + a, c.2 + b) = c} ≃
      ({x : ZMod n // x = -1 - x - a} × {y : ZMod m // y = -1 - y - b}) :=
    (Equiv.subtypeEquivRight fun ⟨x, y⟩ => by
      simp only [cellR2, sub_add_eq_sub_sub, Prod.mk.injEq]
      exact and_congr eq_comm eq_comm).trans Equiv.subtypeProdEquivProd
  have hy : (Finset.univ.filter fun y : ZMod m => y = -1 - y - b) =
      {(((m + 1) / 2 : ℕ) : ZMod m) * (-1 - b)} := by
    ext y
    simpa using Set.ext_iff.mp (reflection_shift_solutions_odd m b hm) y
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, hy,
    Finset.card_singleton, mul_one]
  by_cases ha : Odd a.val
  · let u : ℤ := (-1 - a.val) / 2
    let v : ℤ := ((n : ℤ) - 1 - a.val) / 2
    have huv : v - u = ((n / 2 : ℕ) : ℤ) := by
      have hn₂ := Nat.even_iff.mp hn
      have ha₂ := Nat.odd_iff.mp ha
      dsimp [u, v]
      omega
    have hne : (u : ZMod n) ≠ (v : ZMod n) := by
      intro he
      have h : (v : ZMod n) - (u : ZMod n) = (n / 2 : ℕ) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod n)) huv
      rw [← he, sub_self] at h
      have hval := congrArg ZMod.val h
      have hn₀ := NeZero.ne n
      have hn₂ := Nat.even_iff.mp hn
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : n / 2 < n)] at hval
      omega
    have hx : (Finset.univ.filter fun x : ZMod n => x = -1 - x - a) =
        {(u : ZMod n), (v : ZMod n)} := by
      ext x
      simpa [u, v] using Set.ext_iff.mp (reflection_shift_solutions_even_odd n a hn ha) x
    rw [ite_eq_left ha, hx, Finset.card_pair hne]
  · have hx : (Finset.univ.filter fun x : ZMod n => x = -1 - x - a) = ∅ := by
      ext x
      simpa using Set.ext_iff.mp (reflection_shift_solutions_even_even n a hn
        (Nat.not_odd_iff_even.mp ha)) x
    rw [ite_eq_right ha, hx, Finset.card_empty]

private theorem fixedTilingCount_shiftedHalfTurn_even_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) (hm : Odd m) (a : ZMod n) (b : ZMod m)
    (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2 + b)) σ =
      if Odd a.val then Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2
      else Fintype.card T ^ (n * m / 2) := by
  have hφ : Function.Involutive fun c : ZMod n × ZMod m => cellR2 n m (c.1 + a, c.2 + b) :=
    fun c => Prod.ext (by dsimp [cellR2]; ring) (by dsimp [cellR2]; ring)
  rw [fixedTilingCount_of_involution _ hφ σ hσ, card_shiftedHalfTurn_fixed_even_odd n m hn hm a b,
    Fintype.card_prod, ZMod.card, ZMod.card]
  split_ifs
  · rw [show (n * m - 2) / 2 = n * m / 2 - 1 by omega]
  · rw [Nat.sub_zero, pow_zero, mul_one]

/-- **Half-turn fixed points on the rectangular torus, $n$ even and $m$ odd.** Let $T$ be a
finite set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive
even integer and $m$ a positive odd integer. For a shift
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$2\,\mathrm{fxpt} = nm\left(t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-1}\,t_{r^2}^2\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_even_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) (hm : Odd m) :
    2 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2) := by
  let A := Fintype.card T ^ (n * m / 2)
  let B := Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2
  let f (a : ZMod n) := if Odd a.val then B else A
  have hflip (a : ZMod n) : Odd (a + 1).val ↔ ¬Odd a.val := by
    have hn₂ := Nat.even_iff.mp hn
    have hn₁ : n ≠ 1 := by omega
    simp only [Nat.odd_iff, ZMod.val_add, ZMod.val_one'' hn₁,
      Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hn)]
    omega
  rw [torusShiftSum]
  simp_rw [fixedTilingCount_shiftedHalfTurn_even_odd n m hn hm _ _ σ hσ]
  change 2 * (∑ a : ZMod n, ∑ _b : ZMod m, f a) = n * m * (A + B)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.nsmul_eq_mul]
  have hsum : (∑ a : ZMod n, m * f (a + 1)) = ∑ a : ZMod n, m * f a :=
    Equiv.sum_comp (Equiv.addRight 1) (fun a => m * f a)
  calc
    2 * (∑ a : ZMod n, m * f a) = (∑ a : ZMod n, m * f (a + 1)) + ∑ a : ZMod n, m * f a := by
      rw [hsum, two_mul]
    _ = ∑ a : ZMod n, m * (A + B) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_add]
      by_cases ha : Odd a.val <;> simp [f, hflip, ha, add_comm]
    _ = n * m * (A + B) := by simp [ZMod.card, Nat.mul_assoc]

end MetaMathlibExt
