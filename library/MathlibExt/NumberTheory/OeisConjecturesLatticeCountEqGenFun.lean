/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The generating function of lattice points by `ℓ¹` norm

Counting the integer points `x` of the cube `[-k, k]^m` by `∑ |xᵢ|` is a coefficient extraction:
the generating function is the `m`-th power of the one-variable series `∑_{|a| ≤ k} X^{|a|}`, which
equals `1 + 2X(1 - Xᵏ)/(1 - X)`.

## References

* Sela Fried, *Proofs of Several Conjectures From the OEIS*, Journal of Integer Sequences 28
  (2025), Article 25.4.3, Theorem 1.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Fried/fried15.html>
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisConjecturesWanted

open PowerSeries

/-- `b_{n,k}^{(m)}`: the number of integer points
`(x_1, …, x_m)` with `max |x_i| ≤ k` and
`∑ |x_i| = n`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 2. -/
def latticeCountEq (m k n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(k : ℤ)) k).filter
    (fun x => ∑ i, |x i| = (n : ℤ))).card

/-- The one-variable series `∑_{|a| ≤ k} X^{|a|}`. -/
private noncomputable def coordSeries (k : ℕ) : PowerSeries ℚ :=
  ∑ a ∈ Finset.Icc (-(k : ℤ)) k, X ^ a.natAbs

private lemma coordSeries_eq (k : ℕ) :
    coordSeries k = 1 + 2 * X * (1 - X ^ k) * (1 - X : PowerSeries ℚ)⁻¹ := by
  have h1 : (1 - X : PowerSeries ℚ) * (1 - X : PowerSeries ℚ)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  have hsum : coordSeries k = 1 + 2 * ∑ i ∈ Finset.range k, X ^ (i + 1) := by
    unfold coordSeries
    induction k with
    | zero => simp
    | succ k ih =>
      have e : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
        ext a
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        Finset.sum_range_succ]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      ring
  have hgeom : (1 - X : PowerSeries ℚ) * ∑ i ∈ Finset.range k, X ^ (i + 1) = X * (1 - X ^ k) := by
    have := mul_neg_geom_sum (X : PowerSeries ℚ) k
    simp only [pow_succ', ← Finset.mul_sum]
    linear_combination X * this
  rw [hsum]
  have : (1 - X : PowerSeries ℚ)⁻¹ * (1 - X) = 1 := by rw [mul_comm]; exact h1
  linear_combination (2 * (1 - X : PowerSeries ℚ)⁻¹) * hgeom -
    (2 * ∑ i ∈ Finset.range k, X ^ (i + 1)) * this

/-- **Theorem 1**: the generating function of
`b_{n,k}^{(m)}` in `n` is
`B_k^{(m)}(x) = (1 + 2x(1 - x^k)/(1 - x))^m`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Theorem 1. -/
public theorem latticeCountEq_genFun (m k : ℕ) :
    PowerSeries.mk (fun n => (latticeCountEq m k n : ℚ)) =
      (1 + 2 * PowerSeries.X * (1 - PowerSeries.X ^ k) *
        (1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m := by
  rw [← coordSeries_eq]
  ext n
  rw [coeff_mk]
  have hpow : coordSeries k ^ m = ∑ x ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(k : ℤ)) k,
      X ^ (∑ i, (x i).natAbs) := by
    have := Finset.prod_univ_sum (fun _ : Fin m => Finset.Icc (-(k : ℤ)) k)
      (fun _ a => (X : PowerSeries ℚ) ^ a.natAbs)
    simp only [Finset.prod_pow_eq_pow_sum] at this
    rw [coordSeries, ← Fin.prod_const m, ← this]
  rw [hpow, map_sum]
  simp only [coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold latticeCountEq
  norm_cast
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  have : (∑ i, |x i|) = ((∑ i, (x i).natAbs : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Int.natCast_natAbs]
  rw [this, Nat.cast_inj, eq_comm]

end MathlibExt.NumberTheory.OeisConjecturesWanted
