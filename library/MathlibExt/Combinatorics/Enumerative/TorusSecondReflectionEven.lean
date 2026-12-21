/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridSecondReflectionTilings
import all MathlibExt.Combinatorics.Enumerative.TorusSecondReflectionOdd
import all MathlibExt.Combinatorics.Enumerative.RectangularTorusReflectionOdd
import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenEven

/-! # The second reflection on an even-width rectangular torus -/

namespace MetaMathlibExt

open Finset

/-- **Fixed points of $r^2 f$ on the rectangular torus, $m$ even.** Let $T$ be a finite set of
tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive integer and $m$ a
positive even integer. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(x+a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the reflection $r^2 f$). Write $t_{\mathrm{id}} = |T|$, let
$t_{(r^2f)^d}$ be the number of designs $e \in T$ with $\sigma^d(e) = e$, and let $\varphi$ be
Euler's totient function. Then, with $d$ running over the positive divisors of $n$,
$$2\,\mathrm{fxpt} = m \sum_{d \mid n} \varphi(d)\left(
t_{\mathrm{id}}^{nm/\operatorname{lcm}(d,2)} +
t_{\mathrm{id}}^{n(m-2)/\operatorname{lcm}(d,2)}\,t_{(r^2f)^d}^{2n/d}\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_r2f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Even m) :
    2 * torusShiftSum n m (cellR2F n m) σ =
      m * ∑ d ∈ n.divisors, Nat.totient d *
        (Fintype.card T ^ (n * m / Nat.lcm d 2) +
          Fintype.card T ^ (n * (m - 2) / Nat.lcm d 2) *
            tileFixedCount σ d ^ (2 * n / d)) := by
  classical
  let A (d : ℕ) := Fintype.card T ^ (n * m / Nat.lcm d 2)
  let B (d : ℕ) := Fintype.card T ^ (n * (m - 2) / Nat.lcm d 2) *
    tileFixedCount σ d ^ (2 * n / d)
  let count (a : ZMod m) (b : ZMod n) := Fintype.card {F : ZMod m × ZMod n → T //
    ∀ c, F (-1 - c.1 - a, c.2 + b) = σ (F c)}
  have hcount (a : ZMod m) (b : ZMod n) : count a b =
      if Odd a.val then B (addOrderOf b) else A (addOrderOf b) := by
    have hk := card_reflection_shift_solutions_even m hm a
    by_cases ha : Odd a.val
    · rw [ite_eq_left ha]
      simpa only [count, B, Nat.mul_comm (m - 2) n, Nat.lcm_comm 2] using
        torusReflection_shift_card m n σ hσ a b 2
          (by simpa only [Nat.card_eq_fintype_card, ite_eq_left ha] using hk)
    · rw [ite_eq_right ha]
      simpa only [count, A, Nat.sub_zero, zero_mul, Nat.zero_div, pow_zero, mul_one,
        Nat.mul_comm m n, Nat.lcm_comm 2] using
        torusReflection_shift_card m n σ hσ a b 0
          (by simpa only [Nat.card_eq_fintype_card, ite_eq_right ha] using hk)
  have ho := ZMod.card_filter_odd_val m hm
  have htwo : 2 * (m / 2) = m := by obtain ⟨t, ht⟩ := hm; omega
  have he : (univ.filter fun a : ZMod m => ¬ Odd a.val).card = m / 2 := by
    have hp := card_filter_add_card_filter_not (s := (univ : Finset (ZMod m)))
      (p := fun a => Odd a.val)
    rw [card_univ, ZMod.card] at hp
    omega
  have hs (b : ZMod n) : 2 * (∑ a : ZMod m, count a b) =
      m * (A (addOrderOf b) + B (addOrderOf b)) := by
    simp_rw [hcount]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul, ho, he]
    rw [← Nat.mul_add, ← Nat.mul_assoc, htwo, Nat.add_comm (B _) (A _)]
  rw [torusShiftSum_cellR2F_eq, torusShiftSum_cellF_eq_sum_card]
  change 2 * (∑ a : ZMod m, ∑ b : ZMod n, count a b) = _
  calc
    _ = 2 * (∑ b : ZMod n, ∑ a : ZMod m, count a b) := by rw [Finset.sum_comm]
    _ = ∑ b : ZMod n, m * (A (addOrderOf b) + B (addOrderOf b)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => hs b
    _ = m * ∑ b : ZMod n, (A (addOrderOf b) + B (addOrderOf b)) := by rw [Finset.mul_sum]
    _ = _ := by
      congr 1
      exact sum_zmod_addOrderOf n (fun d => A d + B d)

/-- **Fixed tilings of the even square torus under the reflection $r^2 f$.** Let $n$ be an even
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^2 = 1$; for $k \in \mathbb{N}$ write $t_k$ for the number of designs $d \in T$ with
$\sigma^k(d) = d$, and let $\varphi$ be Euler's totient function. Let $S$ be the torus shift sum
of the cell map $g(x, y) = (x, -1-y)$ of $r^2 f$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the
sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(g(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $2S = n \sum_{d \mid n} \varphi(d) \left(|T|^{n^2/\operatorname{lcm}(2, d)} + |T|^{(n^2-2n)/
\operatorname{lcm}(2, d)} \, t_d^{2n/d}\right)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellR2F n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        (Fintype.card T ^ (n ^ 2 / Nat.lcm 2 d) +
          Fintype.card T ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
            tileFixedCount σ d ^ (2 * n / d)) := by
  simpa only [Nat.mul_comm n (n - 2), Nat.sub_mul, pow_two, Nat.lcm_comm 2] using
    rectangularTorus_r2f_even n n σ hσ hn

end MetaMathlibExt
