/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.Linarith

/-! # A stationary row vector is determined by its value at a globally reachable vertex -/

@[expose] public section

namespace ProbabilityTheory.IsRateMatrix

open Finset Matrix

variable {V : Type*} [Fintype V] {Q : Matrix V V ℝ}

private theorem abs_invariant (hQ : IsRateMatrix Q) {u : V → ℝ} (hu : u ᵥ* Q = 0) :
    (fun i => |u i|) ᵥ* Q = 0 := by
  classical
  obtain ⟨c, hc, hP⟩ := hQ.exists_add_smul_one_nonneg
  let P := Q + c • (1 : Matrix V V ℝ)
  have huP : u ᵥ* P = c • u := by simp [P, vecMul_add, vecMul_smul, hu]
  let v := fun i => |u i|
  have hn (j : V) : 0 ≤ (v ᵥ* Q) j := by
    have h := Finset.abs_sum_le_sum_abs (fun i => u i * P i j) univ
    change |(u ᵥ* P) j| ≤ _ at h
    have habs (i : V) : |P i j| = P i j := abs_of_nonneg (hP i j)
    simp only [huP, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, habs] at h
    have he : (v ᵥ* P) j = (v ᵥ* Q) j + c * v j := by
      simp [P, vecMul_add, vecMul_smul]
    change c * v j ≤ (v ᵥ* P) j at h
    linarith
  have hs : ∑ j, (v ᵥ* Q) j = 0 := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ.sum_row, mul_zero, Finset.sum_const_zero]
  exact funext fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).1 hs j (mem_univ j)

/-- For a finite real rate matrix `Q` (nonnegative off the diagonal, zero row sums), let `r` be
reachable from every vertex along positive off-diagonal entries. Two stationary row vectors
`u Q = v Q = 0` agreeing at `r` agree everywhere. They need not be nonnegative, and `Q` need not
be irreducible.

Sources: Feliu and Wiuf, SIAM J. Appl. Math. 72 (2012), §8, Proposition 8.5 and the derivation
of (8.6), https://doi.org/10.1137/110847305; real rate-matrix formulation derived here. -/
theorem stationary_ext_of_reachable_root (hQ : IsRateMatrix Q) (r : V)
    (hr : ∀ i, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i r)
    {u v : V → ℝ} (hu : u ᵥ* Q = 0) (hv : v ᵥ* Q = 0) (he : u r = v r) : u = v := by
  classical
  let w := fun i => |(u - v) i|
  have hw : w ᵥ* Q = 0 := abs_invariant hQ (u := u - v) (by rw [sub_vecMul, hu, hv, sub_self])
  have hz (i : V) : w i = 0 := by
    induction hr i using Relation.ReflTransGen.head_induction_on with
    | refl => simp [w, he]
    | @head a b hab _ ih =>
      have h := congrFun hw b
      change (∑ i, w i * Q i b) = 0 at h
      rw [← add_sum_erase _ _ (mem_univ b), ih, zero_mul, zero_add] at h
      have ha := (sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg
        (abs_nonneg ((u - v) i)) (hQ.nonneg_of_ne (ne_of_mem_erase hi)))).1 h a
        (mem_erase.mpr ⟨hab.1, mem_univ a⟩)
      exact (mul_eq_zero.mp ha).resolve_right hab.2.ne'
  exact funext fun i => sub_eq_zero.mp (abs_eq_zero.mp (hz i))

end ProbabilityTheory.IsRateMatrix
