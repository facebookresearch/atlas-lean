/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial bounds with a fixed block size

Tilting the binomial expansion by a small positive weight gives an estimate uniform in the
number of blocks, with no factorial asymptotics or rounding errors.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Filter Topology

private theorem choose_le_weighted {u : ℝ} (hu : 0 < u) {N K : ℕ} (hK : K ≤ N) :
    (N.choose K : ℝ) ≤ (u + 1) ^ N / u ^ K := by
  apply (le_div_iff₀ (pow_pos hu K)).mpr
  rw [add_pow]
  simpa [mul_comm] using Finset.single_le_sum (f := fun j ↦ u ^ j * 1 ^ (N - j) * (N.choose j : ℝ))
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))

/-- **Subexponential binomial bound on fixed blocks.** Given $b>1$ and fixed natural numbers
$d,D$, all sufficiently large block lengths $L$ have the following property simultaneously for
every natural $m$: the $D$th power of $\binom{(L+d)m}{dm}$ is at most $b^{Lm}$. -/
public theorem eventually_choose_blocks_le_pow {b : ℝ} (hb : 1 < b) (d D : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, (((L + d) * m).choose (d * m) : ℝ) ^ D ≤ b ^ (L * m) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ (u + 1) ^ D) 0 := by fun_prop
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, (u + 1) ^ D < b :=
    (hcont.eventually_lt continuousAt_const (by simpa using hb)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, h₀⟩ := Filter.Eventually.exists (Filter.Eventually.and hpos hsmall)
  let a := (u + 1) ^ D
  let C := ((u + 1) ^ d / u ^ d) ^ D
  have ha : 0 < a := pow_pos (by linarith) _
  have hr : 1 < b / a := (one_lt_div ha).mpr h₀
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop C] with L hL
  intro m
  have hblock : ((u + 1) ^ (L + d) / u ^ d) ^ D ≤ b ^ L := by
    rw [pow_add, mul_div_assoc, mul_pow, ← pow_mul, Nat.mul_comm L D, pow_mul]
    rw [div_pow] at hL
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos ha L)).mp hL)
  have h := choose_le_weighted hu (Nat.mul_le_mul_right m (Nat.le_add_left d L))
  rw [pow_mul, pow_mul, ← div_pow] at h
  calc
    (((L + d) * m).choose (d * m) : ℝ) ^ D ≤ (((u + 1) ^ (L + d) / u ^ d) ^ m) ^ D :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h D
    _ = (((u + 1) ^ (L + d) / u ^ d) ^ D) ^ m := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (b ^ L) ^ m := pow_le_pow_left₀ (by positivity) hblock m
    _ = b ^ (L * m) := (pow_mul _ _ _).symm

end MathlibExt.Combinatorics.ConvexPosition3D
