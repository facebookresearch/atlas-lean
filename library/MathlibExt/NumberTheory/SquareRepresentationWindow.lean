/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareRepresentationCongruences

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# A prime window congruence for square representation counts

Modulo `p`, the sum of `p` consecutive powers of the square theta series is a power of the
series times the `(p - 1)`-st power of its nonconstant part. That factor forces all
coefficients below degree `p - 1` to vanish.

## References

- Mateus Alegri and David Christopher, *On Formulas, Recurrences, and Congruences for
  Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS 26 (2026),
  [Article A93](https://math.colgate.edu/~integers/aa93/aa93.pdf), Theorem 5, p. 7.
-/

namespace MetaMathlibExt

open Finset PowerSeries

private theorem primeGeomSum {R : Type*} [CommRing R] [NoZeroDivisors R] {p : ℕ}
    [CharP R p] (hp : p.Prime) {f : R} (hf : f - 1 ≠ 0) :
    ∑ i ∈ range p, f ^ i = (f - 1) ^ (p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply mul_right_cancel₀ hf
  rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.pos, sub_pow_char, one_pow]

/-- **Window congruence for sums of squares.** For an integer $k$, let $r_k(n)$ be the coefficient
of $q^n$ in $\theta(q)^k$, where $\theta(q) = \sum_{m \in \mathbb{Z}} q^{m^2}$. Let $n \ge 1$, let
$p$ be an odd prime with $p - 1 \ge n + 1$, and let $s \ge p$ be an integer. Then $p$ divides
$\sum_{i=0}^{p-1} r_{s-i}(n)$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 5 (`integers-2026-A93-thm-5`). -/
public theorem sum_sumOfSquaresRepCount_window {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpn : n + 1 ≤ p - 1) {s : ℤ} (hs : (p : ℤ) ≤ s) :
    (p : ℤ) ∣ ∑ i ∈ Finset.range p, sumOfSquaresRepCount (s - i) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom C_injective p
  let red := PowerSeries.map (Int.castRingHom (ZMod p))
  let f := red squareThetaSeries
  let u := isUnit_squareThetaSeries.unit
  let m := (s - (p : ℤ) + 1).toNat
  have hX : (X : PowerSeries (ZMod p)) ∣ f - 1 := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (red squareThetaSeries - 1) = 0
    rw [map_sub, coeff_map, coeff_squareThetaSeries_small.1]
    simp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hdiv : (p : ℤ) ∣ 2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast he)
    have hnat : p ∣ 2 := by exact_mod_cast hdiv
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hnat) hp.two_le)
  have hf : f - 1 ≠ 0 := by
    intro he
    have heq := congrArg (coeff (R := ZMod p) 1) (sub_eq_zero.mp he)
    change coeff 1 (PowerSeries.map (Int.castRingHom (ZMod p)) squareThetaSeries) =
      coeff 1 (1 : PowerSeries (ZMod p)) at heq
    rw [coeff_map, coeff_squareThetaSeries_small.2.1, coeff_one,
      ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at heq
    exact h2 (by simpa only [map_ofNat] using heq)
  have hexp {i : ℕ} (hi : i ∈ range p) : s - (i : ℤ) = (m + (p - 1 - i) : ℕ) := by
    have hi' := mem_range.mp hi
    dsimp [m]
    omega
  let window : PowerSeries ℤ := ∑ i ∈ range p, ((u ^ (s - (i : ℤ)) : _) : PowerSeries ℤ)
  have hwindow : red window = f ^ m * (f - 1) ^ (p - 1) := by
    unfold window
    rw [map_sum, ← primeGeomSum hp hf, mul_sum]
    calc
      (∑ i ∈ range p, red (↑(u ^ (s - (i : ℤ))) : PowerSeries ℤ)) =
          ∑ i ∈ range p, f ^ m * f ^ (p - 1 - i) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [hexp hi, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
        exact pow_add f m (p - 1 - i)
      _ = ∑ i ∈ range p, f ^ m * f ^ i := sum_range_reflect (fun i ↦ f ^ m * f ^ i) p
  have hd : (X : PowerSeries (ZMod p)) ^ (p - 1) ∣ red window := by
    rw [hwindow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX (p - 1)) _
  have hc : coeff (d + 1) window = ∑ i ∈ range p, sumOfSquaresRepCount (s - i) (d + 1) := by
    simp only [window, map_sum, sumOfSquaresRepCount, u]
  have hz := (X_pow_dvd_iff.mp hd) (d + 1) (Nat.lt_of_succ_le hpn)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [coeff_map, hc] at hz
  exact hz

end MetaMathlibExt
