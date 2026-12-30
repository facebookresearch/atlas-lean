/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.ElevenCodes
import Mathlib.Tactic

/-!
# Computing the second coordinate modulo 121

Write the curve equation as `y = (c - 11 y²) / (1 + 12 x)`,
where `c = x² + 11 x³`. Starting at zero, two substitutions give
the correct residues because each substitution supplies an extra
factor of eleven in the error.
-/

open PowerSeries

namespace MathlibExt.PartitionCongruences.Packed

attribute [local instance] primeEleven
local instance levelBound : Fact ((11 : ℕ) ≤ 11) := ⟨le_rfl⟩

/-- Two substitutions in the level eleven curve equation starting
at zero, on a prefix of the first coordinate. -/
@[expose] public def secondCode (n a : ℕ) :=
  let b := invert 11 n (plus 11 n 1 (scale 11 n 12 a)) 10
  let c := plus 11 n (power 11 n a 2) (scale 11 n 11 (power 11 n a 3))
  let t := times 11 n c b
  times 11 n (minus 11 n c (scale 11 n 11 (power 11 n t 2))) b

private theorem error (x y b c t : ℂ⟦X⟧) (hb : (1 + 12 * x) * b = 1)
    (hc : c = x ^ 2 + 11 * x ^ 3) (ht : t = c * b) (h : Eleven.equation x y = 0) :
    y - (c - 11 * t ^ 2) * b = 11 ^ 2 * (y ^ 2 * (y + t) * b ^ 2) := by
  have he : y = (c - 11 * y ^ 2) * b := by
    rw [hc]
    unfold Eleven.equation at h
    linear_combination b * h - y * hb
  have hd : y - t = -11 * y ^ 2 * b := by rw [ht]; linear_combination he
  linear_combination he - 11 * b * (y + t) * hd

/-- Let two series over the local ring at eleven satisfy the curve
equation, with the first of constant term zero. From a code for
the first series of length at most 650, two substitutions give a
code for the second series of the same length. -/
public theorem second_jet {n a : ℕ} {x y : ℂ⟦X⟧} (hn : n ≤ 650)
    (hx : Jet 11 n a x) (ix : x ∈ seriesOver (integral 11)) (iy : y ∈ seriesOver (integral 11))
    (cx : constantCoeff x = 0) (he : Eleven.equation x y = 0) :
    Jet 11 n (secondCode n a) y := by
  let b := (1 + 12 * x)⁻¹
  let c := x ^ 2 + 11 * x ^ 3
  let t := c * b
  have hb : constantCoeff (1 + 12 * x) = 1 := by simp [cx]
  have ib : b ∈ seriesOver (integral 11) :=
    inverse_integral (add_mem (one_mem _) (mul_mem (by norm_num) ix)) hb
  have ic : c ∈ seriesOver (integral 11) :=
    add_mem (pow_mem ix 2) (mul_mem (by norm_num) (pow_mem ix 3))
  have it : t ∈ seriesOver (integral 11) := mul_mem ic ib
  have qb := (Jet.one.add (hx.smul 12)).inv hn (by simp [cx])
  have qc := (hx.pow 2 hn).add ((hx.pow 3 hn).smul 11)
  have qt := qc.mul qb hn
  have q := (qc.sub ((qt.pow 2 hn).smul 11)).mul qb hn
  apply q.congr (mul_mem (mul_mem (pow_mem iy 2) (add_mem iy it)) (pow_mem ib 2))
  have hh : (1 + 12 * x) * b = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb])
  simpa only [Nat.cast_ofNat, b, c, t] using error x y b c t hh rfl rfl he

end MathlibExt.PartitionCongruences.Packed
