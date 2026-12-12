/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnOdd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quarter-turn fixed tilings of the odd square torus

Each shift followed by a quarter-turn is conjugate to the unshifted turn by a translation.
Precomposing with that translation gives a bijection on fixed tilings without changing the
permutation of tile designs. The unshifted count therefore contributes once for each shift.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39, Equation (42a), pp. 26–27,
  and Lemma 25. <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The half-shift construction and fixed-tiling reindexing adapt the argument in
  `RectangularTorusHalfTurnOddOdd`. The unshifted counts are from `SquareGridQuarterTurnOdd`.
-/

namespace MetaMathlibExt

private theorem exists_half_shift (n : ℕ) [NeZero n] (hn : Odd n) (a : ZMod n) :
    ∃ u : ZMod n, u + u = a := by
  obtain ⟨u, hu⟩ : ∃ u : ZMod n, u = -1 - u - (-1 - a) := by
    change Set.Nonempty {u : ZMod n | u = -1 - u - (-1 - a)}
    rw [reflection_shift_solutions_odd n (-1 - a) hn]
    exact Set.singleton_nonempty _
  exact ⟨u, by linear_combination hu⟩

private theorem fixedTilingCount_conj {A T : Type*} [Fintype A] [DecidableEq A]
    [Fintype T] [DecidableEq T] {φ ψ : A → A} (e : Equiv.Perm A)
    (he : ∀ c, e (φ c) = ψ (e c)) (σ : Equiv.Perm T) :
    fixedTilingCount φ σ = fixedTilingCount ψ σ := by
  -- Precompose a tiling fixed by `ψ` with `e` to obtain one fixed by `φ`.
  let reindex : {F : A → T // ∀ c, F (ψ c) = σ (F c)} ≃
      {F : A → T // ∀ c, F (φ c) = σ (F c)} :=
    (e.symm.arrowCongr (Equiv.refl T)).subtypeEquiv fun F => by
      change (∀ c, F (ψ c) = σ (F c)) ↔ ∀ c, F (e (φ c)) = σ (F (e c))
      simp only [he]
      exact e.surjective.forall
  exact Fintype.card_congr reindex.symm

private theorem fixedTilingCount_shifted_r {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hn : Odd n) (a b : ZMod n) :
    fixedTilingCount (fun c => cellR n (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (cellR n) σ := by
  -- The translation by `(u, v)` must satisfy `u + v = b` and `u - v = a`.
  obtain ⟨u, hu⟩ := exists_half_shift n hn (a + b)
  let v := u - a
  refine fixedTilingCount_conj ((Equiv.addRight u).prodCongr (Equiv.addRight v)) ?_ σ
  intro c
  apply Prod.ext
  · change -1 - (c.2 + b) + u = -1 - (c.2 + (u - a))
    linear_combination hu
  · change c.1 + a + (u - a) = c.1 + u
    ring

private theorem fixedTilingCount_shifted_r3 {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hn : Odd n) (a b : ZMod n) :
    fixedTilingCount (fun c => cellR3 n (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (cellR3 n) σ := by
  -- For the opposite turn the equations are `v = u + b` and `u + v = a`.
  obtain ⟨u, hu⟩ := exists_half_shift n hn (a - b)
  let v := u + b
  refine fixedTilingCount_conj ((Equiv.addRight u).prodCongr (Equiv.addRight v)) ?_ σ
  intro c
  apply Prod.ext
  · change c.2 + b + u = c.2 + (u + b)
    ring
  · change -1 - (c.1 + a) + (u + b) = -1 - (c.1 + u)
    linear_combination hu

private theorem torusShiftSum_of_constant {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (g : ZMod n × ZMod n → ZMod n × ZMod n) (σ : Equiv.Perm T)
    (h : ∀ a b : ZMod n,
      fixedTilingCount (fun c => g (c.1 + a, c.2 + b)) σ = fixedTilingCount g σ) :
    torusShiftSum n n g σ = n ^ 2 * fixedTilingCount g σ := by
  simp only [torusShiftSum, h, Finset.sum_const, Finset.card_univ, ZMod.card, Nat.nsmul_eq_mul,
    pow_two, mul_assoc]

/-- **Fixed tilings of the odd square torus under a quarter-turn.** Let $n$ be an odd positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^4 = 1$,
and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$ be the torus
shift sum of the quarter-turn cell map $r(x, y) = (-1-y, x)$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that
is, the sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $S = n^2 \, |T|^{(n^2-1)/4} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  rw [torusShiftSum_of_constant n (cellR n) σ (fixedTilingCount_shifted_r n σ hn),
    squareGrid_r_odd n σ hσ hn, mul_assoc]

/-- **Fixed tilings of the odd square torus under a three-quarter turn.** Let $n$ be an odd
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^4 = 1$, and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$
be the torus shift sum of the three-quarter-turn cell map $r^3(x, y) = (y, -1-x)$ on
$(\mathbb{Z}/n\mathbb{Z})^2$, that is, the sum over all shifts
$(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^3(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $S = n^2 \, |T|^{(n^2-1)/4} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r3_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR3 n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  rw [torusShiftSum_of_constant n (cellR3 n) σ (fixedTilingCount_shifted_r3 n σ hn),
    squareGrid_r3_odd n σ hσ hn, mul_assoc]

end MetaMathlibExt
