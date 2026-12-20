/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FivePointLaplacianConsistency
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Tests for `MathlibExt.Analysis.Numerical.FivePointLaplacian.fivePointLaplacian_consistency`.

* For `x² + y²` the five-point Laplacian is exact at every interior mesh point.
* For `x⁴ + y⁴` both statements apply; the error at every interior mesh point is `4 h²`, which
  is the fourth-order bound `h² / 6 · M₄` with `M₄ = 24`, so the bound is attained. -/

open Set Filter Topology MathlibExt.Analysis.Numerical.FivePointLaplacian

namespace MathlibExtTest.Analysis.Numerical.FivePointLaplacianConsistency

-- Each interior mesh exists only for `N ≥ 2`.
example (N : ℕ) (p : ↥(interiorMesh N)) : (2 : ℝ) ≤ N := by
  obtain ⟨hi, hi', -, -⟩ := (mem_interiorMesh_iff N p.val).mp p.property
  exact_mod_cast (show (2 : ℤ) ≤ N by omega)

-- `x² + y²`: the five-point Laplacian equals the Laplacian `4` at every interior mesh point.
example (N : ℕ) (p : ↥(interiorMesh N)) :
    fivePointLaplacian N
        (fun q : ↥(closedMesh N) => ((q.val.1 : ℝ) / N) ^ 2 + ((q.val.2 : ℝ) / N) ^ 2) p =
      iteratedDeriv 2 (fun t : ℝ => t ^ 2 + ((p.val.2 : ℝ) / N) ^ 2) ((p.val.1 : ℝ) / N) +
        iteratedDeriv 2 (fun s : ℝ => ((p.val.1 : ℝ) / N) ^ 2 + s ^ 2) ((p.val.2 : ℝ) / N) := by
  obtain ⟨hi, hi', -, -⟩ := (mem_interiorMesh_iff N p.val).mp p.property
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hx : iteratedDeriv 2 (fun t : ℝ => t ^ 2 + ((p.val.2 : ℝ) / N) ^ 2) ((p.val.1 : ℝ) / N) =
      2 := by
    rw [show (fun t : ℝ => t ^ 2 + ((p.val.2 : ℝ) / N) ^ 2) =
        fun t => ((p.val.2 : ℝ) / N) ^ 2 + t ^ 2 from funext fun _ => add_comm _ _,
      iteratedDeriv_const_add (by norm_num), iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have hy : iteratedDeriv 2 (fun s : ℝ => ((p.val.1 : ℝ) / N) ^ 2 + s ^ 2) ((p.val.2 : ℝ) / N) =
      2 := by
    rw [iteratedDeriv_const_add (by norm_num), iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  rw [fivePointLaplacian_apply_restrict N
    (fun z => ((z.1 : ℝ) / N) ^ 2 + ((z.2 : ℝ) / N) ^ 2) p, hx, hy]
  push_cast
  field_simp
  ring

-- `x⁴ + y⁴` is smooth, so both statements apply to it.
example : ContDiffOn ℝ 4 (fun z : ℝ × ℝ => z.1 ^ 4 + z.2 ^ 4) (Icc 0 1 ×ˢ Icc 0 1) :=
  (by fun_prop : ContDiff ℝ 4 fun z : ℝ × ℝ => z.1 ^ 4 + z.2 ^ 4).contDiffOn

example : Tendsto (fun N : ℕ => ⨆ p : ↥(interiorMesh N),
    |fivePointLaplacian N
        (fun q : ↥(closedMesh N) => ((q.val.1 : ℝ) / N) ^ 4 + ((q.val.2 : ℝ) / N) ^ 4) p -
      (iteratedDeriv 2 (fun t : ℝ => t ^ 4 + ((p.val.2 : ℝ) / N) ^ 4) ((p.val.1 : ℝ) / N) +
        iteratedDeriv 2 (fun s : ℝ => ((p.val.1 : ℝ) / N) ^ 4 + s ^ 4) ((p.val.2 : ℝ) / N))|)
    atTop (𝓝 0) :=
  (fivePointLaplacian_consistency (v := fun z : ℝ × ℝ => z.1 ^ 4 + z.2 ^ 4)).1
    (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ => z.1 ^ 4 + z.2 ^ 4).contDiffOn

-- For `x⁴ + y⁴` the bound `h² / 6 · M₄` is `4 h²`: both fourth derivatives equal `24`.
example (N : ℕ) :
    (1 / (N : ℝ)) ^ 2 / 6 *
        max (sSup ((fun q : ℝ × ℝ => |iteratedDerivWithin 4 (fun t => t ^ 4 + q.2 ^ 4)
              (Icc 0 1) q.1|) '' (Icc 0 1 ×ˢ Icc 0 1)))
          (sSup ((fun q : ℝ × ℝ => |iteratedDerivWithin 4 (fun s => q.1 ^ 4 + s ^ 4)
              (Icc 0 1) q.2|) '' (Icc 0 1 ×ˢ Icc 0 1))) =
      4 * (1 / (N : ℝ)) ^ 2 := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h4 (c z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      |iteratedDerivWithin 4 (fun t => t ^ 4 + c) (Icc 0 1) z| = 24 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU
        (by fun_prop : ContDiffAt ℝ 4 (fun t : ℝ => t ^ 4 + c) z) hz,
      show (fun t : ℝ => t ^ 4 + c) = fun t => c + t ^ 4 from funext fun _ => add_comm _ _,
      iteratedDeriv_const_add (by norm_num), iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have h4' (c z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      |iteratedDerivWithin 4 (fun s => c + s ^ 4) (Icc 0 1) z| = 24 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU
        (by fun_prop : ContDiffAt ℝ 4 (fun s : ℝ => c + s ^ 4) z) hz,
      iteratedDeriv_const_add (by norm_num), iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  rw [Set.image_congr fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      h4 (q.2 ^ 4) q.1 hq.1,
    Set.image_congr fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      h4' (q.1 ^ 4) q.2 hq.2,
    hne.image_const, csSup_singleton, max_self]
  ring

-- For `x⁴ + y⁴` the error at every interior mesh point is exactly `4 h²`.
example (N : ℕ) (p : ↥(interiorMesh N)) :
    |fivePointLaplacian N
        (fun q : ↥(closedMesh N) => ((q.val.1 : ℝ) / N) ^ 4 + ((q.val.2 : ℝ) / N) ^ 4) p -
      (iteratedDeriv 2 (fun t : ℝ => t ^ 4 + ((p.val.2 : ℝ) / N) ^ 4) ((p.val.1 : ℝ) / N) +
        iteratedDeriv 2 (fun s : ℝ => ((p.val.1 : ℝ) / N) ^ 4 + s ^ 4) ((p.val.2 : ℝ) / N))| =
      4 * (1 / (N : ℝ)) ^ 2 := by
  obtain ⟨hi, hi', -, -⟩ := (mem_interiorMesh_iff N p.val).mp p.property
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hx : iteratedDeriv 2 (fun t : ℝ => t ^ 4 + ((p.val.2 : ℝ) / N) ^ 4) ((p.val.1 : ℝ) / N) =
      12 * ((p.val.1 : ℝ) / N) ^ 2 := by
    rw [show (fun t : ℝ => t ^ 4 + ((p.val.2 : ℝ) / N) ^ 4) =
        fun t => ((p.val.2 : ℝ) / N) ^ 4 + t ^ 4 from funext fun _ => add_comm _ _,
      iteratedDeriv_const_add (by norm_num), iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have hy : iteratedDeriv 2 (fun s : ℝ => ((p.val.1 : ℝ) / N) ^ 4 + s ^ 4) ((p.val.2 : ℝ) / N) =
      12 * ((p.val.2 : ℝ) / N) ^ 2 := by
    rw [iteratedDeriv_const_add (by norm_num), iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  rw [fivePointLaplacian_apply_restrict N
    (fun z => ((z.1 : ℝ) / N) ^ 4 + ((z.2 : ℝ) / N) ^ 4) p, hx, hy]
  rw [abs_of_nonneg]
  · push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring_nf
    positivity

end MathlibExtTest.Analysis.Numerical.FivePointLaplacianConsistency
