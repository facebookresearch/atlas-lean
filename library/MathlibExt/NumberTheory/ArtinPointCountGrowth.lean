/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Analysis.TuranPowerSumLowerBound
import Mathlib.Tactic

/-!
# Artin's growth criterion for reciprocal point-count data

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV §9.
-/

namespace Complex
open Finset

private lemma le_radius {n : ℕ} (a : Fin (n + 1) → ℂ) {R C : ℝ} (hR : 0 < R)
    (hC : 0 < C) (bound : ∀ m : ℕ, 0 < m → ‖∑ i, a i ^ m‖ ≤ C * R ^ m) (i : Fin (n+1)) :
    ‖a i‖ ≤ R := by
  classical
  by_contra! large
  have pos : 0 < ‖a i‖ := hR.trans large
  obtain ⟨c, hc, witness⟩ :=
    MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted.powerSumMaxBoundedBelow_holds
  let t := R / ‖a i‖
  have t0 : 0 ≤ t := (div_pos hR pos).le
  have t1 : t < 1 := (div_lt_one pos).mpr large
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) t1
  let K := k + 1
  let e := Equiv.swap 0 i
  let z := fun j => (a (e j) / a i) ^ K
  have nz : a i ≠ 0 := norm_pos_iff.mp pos
  have z0 : z 0 = 1 := by simp [z, e, nz]
  obtain ⟨m, hm, _, big⟩ := witness n z z0
  let M := K * m
  have eq : ∑ j, z j ^ m = (∑ j, a j ^ M) / a i ^ M := by
    simp only [z, ← pow_mul, div_pow, ← Finset.sum_div, M, Equiv.sum_comp e (fun j => a j ^ (K*m))]
  rw [eq, norm_div, norm_pow] at big
  have upper := div_le_div_of_nonneg_right (bound M (Nat.mul_pos (Nat.succ_pos _) hm))
    (pow_nonneg pos.le M)
  have kle : k ≤ M := (Nat.le_succ k).trans (Nat.le_mul_of_pos_right K hm)
  have small := (pow_le_pow_of_le_one t0 t1.le kle).trans_lt hk
  rw [lt_div_iff₀ hC] at small
  have equal : C * R ^ M / ‖a i‖ ^ M = t ^ M * C := by dsimp only [t]; rw [div_pow]; ring
  linarith [upper.trans (le_of_eq equal)]

/-- **Square-root error growth is equivalent to the Riemann hypothesis for reciprocal zeta data.**
Let $q>1$ be a natural number, let $a_1,\dots,a_d$ be nonzero complex numbers (repetitions
allowed) such that for each $i$ the number $q/a_i$ equals some $a_j$, and let $N_m$ be natural
numbers with $N_m=1+q^m-\sum_i a_i^m$ for every $m\ge1$. There is a real $C$ with
$|N_m-1-q^m|\le C(\sqrt{q})^m$ for all $m\ge1$ if and only if $|a_i|=\sqrt{q}$ for every $i$;
in that case $C=d$ works, that is $|N_m-1-q^m|\le d(\sqrt{q})^m$ for all $m\ge1$.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV §9, pp. 158–159 (Artin's criterion and Schmidt's projective formulas). This is the
criterion for the supplied projective zeta data, not a proof of RH for arbitrary curves. -/
public theorem artin_point_count_growth_iff_reciprocal_root_moduli {q : ℕ} (hq : 1 < q)
    {d : ℕ} (a : Fin d → ℂ) (N : ℕ → ℕ) (nz : ∀ i, a i ≠ 0)
    (recip : ∀ i, ∃ j, a j = q / a i)
    (counts : ∀ m : ℕ, 0 < m → (N m : ℂ) = 1 + (q : ℂ) ^ m - ∑ i, a i ^ m) :
    ((∃ C : ℝ, ∀ m : ℕ, 0 < m → |(N m : ℝ) - 1 - (q : ℝ) ^ m| ≤ C * (Real.sqrt q) ^ m) ↔
      ∀ i, ‖a i‖ = Real.sqrt q) ∧
    ((∀ i, ‖a i‖ = Real.sqrt q) → ∀ m : ℕ, 0 < m →
      |(N m : ℝ) - 1 - (q : ℝ) ^ m| ≤ d * (Real.sqrt q) ^ m) := by
  have E (m : ℕ) (hm : 0 < m) : |(N m : ℝ) - 1 - (q : ℝ) ^ m| = ‖∑ i, a i ^ m‖ := by
    have h : (((N m : ℝ) - 1 - (q : ℝ) ^ m : ℝ) : ℂ) = -(∑ i, a i ^ m) := by
      push_cast; rw [counts m hm]; ring
    simpa only [Complex.norm_real, Real.norm_eq_abs, norm_neg] using congrArg norm h
  have back (all : ∀ i, ‖a i‖ = Real.sqrt q) (m : ℕ) (hm : 0 < m) := calc
    |(N m : ℝ) - 1 - (q : ℝ) ^ m| = ‖∑ i, a i ^ m‖ := E m hm
    _ ≤ ∑ i, ‖a i ^ m‖ := norm_sum_le ..
    _ = d * (Real.sqrt q) ^ m := by simp [norm_pow, all]
  refine ⟨⟨?_, fun h => ⟨d, back h⟩⟩, back⟩
  rintro ⟨C, bound⟩
  have pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hq)
  have h (i : Fin d) : ‖a i‖ ≤ Real.sqrt q := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ n =>
      apply le_radius a pos (C := max 1 C) (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _ i
      intro m hm; rw [← E m hm]; exact (bound m hm).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg pos.le _))
  intro i; obtain ⟨j, hj⟩ := recip i
  have lo := h j; rw [hj, norm_div, Complex.norm_natCast] at lo
  have positive : 0 < ‖a i‖ := norm_pos_iff.mpr (nz i)
  rw [div_le_iff₀ positive] at lo; apply le_antisymm (h i)
  nlinarith [Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)]
end Complex
