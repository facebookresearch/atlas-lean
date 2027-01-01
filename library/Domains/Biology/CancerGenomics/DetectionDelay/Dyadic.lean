/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BrownianQuadraticVariationMoments
import MathlibExt.Probability.Process.DyadicStoppingTime
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic variation on the dyadic mesh

At each fixed dyadic prefix the mean-square error gives a summable sequence of
`L²` norms as the level increases. Intersect the resulting countably many full-measure
events. Monotonicity then controls all prefixes simultaneously by comparison with the
two adjacent points on a coarse mesh.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

/-- The real coordinate of point `k` on the level-`j` dyadic grid of `[0,T]`.
The formula also defines points beyond the endpoint. -/
def mesh (T : ℝ≥0) (j k : ℕ) : ℝ := T * (k : ℝ) / (2 : ℝ) ^ j

/-- The grid spacing at level `j`. -/
def spacing (T : ℝ≥0) (j : ℕ) : ℝ := T / (2 : ℝ) ^ j

/-- The increment of a real path across one grid cell. -/
def jump (T : ℝ≥0) (w : ℝ → ℝ) (j k : ℕ) := w (mesh T j (k + 1)) - w (mesh T j k)

/-- The sum of squared increments up to grid point `k`. -/
def squares (T : ℝ≥0) (w : ℝ → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, jump T w j i ^ 2

/-- Uniform convergence of the partial sums of squared increments to the grid times. -/
def HasDyadicVariation (T : ℝ≥0) (w : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ 2 ^ j, |squares T w j k - mesh T j k| < ε

variable {T : ℝ≥0} {j k : ℕ}

/-- The grid starts at zero. -/
@[simp] theorem mesh_zero (T : ℝ≥0) (j : ℕ) : mesh T j 0 = 0 := by simp [mesh]

/-- Point `2^j` is the horizon. -/
@[simp] theorem mesh_end (T : ℝ≥0) (j : ℕ) : mesh T j (2 ^ j) = T := by
  simp [mesh]

/-- Grid times are nonnegative. -/
theorem mesh_nonneg (T : ℝ≥0) (j k : ℕ) : 0 ≤ mesh T j k := by unfold mesh; positivity

/-- `MathlibExt.Probability.DyadicStoppingTime.grid_mono` scaled by the nonnegative horizon. -/
theorem mesh_mono (T : ℝ≥0) (j : ℕ) : Monotone (mesh T j) := by
  intro i k hik
  have h := NNReal.coe_le_coe.mpr (MathlibExt.Probability.DyadicStoppingTime.grid_mono j hik)
  simpa only [mesh, MathlibExt.Probability.DyadicStoppingTime.grid, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, ← mul_div_assoc] using
    mul_le_mul_of_nonneg_left h T.coe_nonneg

/-- The mesh advances by the spacing at each step. -/
theorem mesh_succ (T : ℝ≥0) (j k : ℕ) : mesh T j (k + 1) = mesh T j k + spacing T j := by
  unfold mesh spacing
  push_cast
  ring

/-- The mesh width tends to zero. -/
theorem spacing_tendsto (T : ℝ≥0) : Tendsto (spacing T) atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop _

/-- Every point with index at most `2^j` belongs to the time interval. -/
theorem mesh_mem (T : ℝ≥0) (hk : k ≤ 2 ^ j) : mesh T j k ∈ Icc (0 : ℝ) T := by
  exact ⟨mesh_nonneg .., (mesh_mono T j hk).trans_eq (mesh_end T j)⟩

private theorem mesh_refine (T : ℝ≥0) (m l j : ℕ) :
    mesh T (j + l) (m * 2 ^ j) = mesh T l m := by
  unfold mesh
  push_cast
  rw [pow_add]
  field_simp

private theorem coarse_to_uniform {w : ℝ → ℝ}
    (hp : ∀ l m : ℕ, Tendsto (fun j => squares T w (j + l) (m * 2 ^ j)) atTop
      (𝓝 (mesh T l m))) : HasDyadicVariation T w := by
  intro ε hε
  obtain ⟨l, hl⟩ := ((spacing_tendsto T).eventually_lt_const (half_pos hε)).exists
  have he : ∀ᶠ j in atTop, ∀ m ∈ Finset.range (2 ^ l + 2),
      |squares T w (j + l) (m * 2 ^ j) - mesh T l m| < ε / 2 := by
    rw [Finset.eventually_all]
    intro m _
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hp l m) _ (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (N + l)] with n hn k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show l ≤ n by omega)
  let m := k / 2 ^ j
  have hm : m ≤ 2 ^ l := Nat.div_le_of_le_mul (by rw [← pow_add]; exact hk)
  have lo : m * 2 ^ j ≤ k := Nat.div_mul_le_self ..
  have hi : k ≤ (m + 1) * 2 ^ j := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ k (by positivity : 0 < 2 ^ j)).le
  have hmono : Monotone (squares T w (j + l)) := fun i k h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => sq_nonneg _)
  have h₁ := mesh_mono T (j + l) lo
  have h₂ := mesh_mono T (j + l) hi
  rw [mesh_refine] at h₁
  rw [mesh_refine, mesh_succ] at h₂
  have e₁ := abs_lt.mp (hN j (by omega) m (Finset.mem_range.mpr (by omega)))
  have e₂ := abs_lt.mp (hN j (by omega) (m + 1) (Finset.mem_range.mpr (by omega)))
  rw [mesh_succ] at e₂
  exact abs_lt.mpr ⟨by linarith [hmono lo], by linarith [hmono hi]⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private def deviationSum (W : ℝ≥0 → Ω → ℝ) (R : ℝ≥0) (n : ℕ) (ω : Ω) :=
  (∑ k ∈ Finset.range n, (W (R * (k + 1) / n) ω - W (R * k / n) ω) ^ 2) - R

private theorem mesh_l2 (hW : IsPreBrownianReal W P) (R : ℝ≥0) {m : ℕ} (hm : m ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => deviationSum W R (m * 2 ^ j) ω) atTop (𝓝 0) := by
  let ρ := Real.sqrt (1 / 2)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ' : ρ < 1 := by
    unfold ρ
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let C := Real.sqrt (2 / m) * (R : ℝ)
  have hsum := ((summable_geometric_of_lt_one hρ hρ').mul_left C).tsum_ofReal_ne_top
  have he (j : ℕ) : eLpNorm (deviationSum W R (m * 2 ^ j)) 2 P = ENNReal.ofReal (C * ρ ^ j) := by
    unfold deviationSum
    rw [hW.eLpNorm_sum_sq_increment_uniformMesh_sub R (by positivity)]
    congr 1
    unfold C ρ
    push_cast
    have h : Real.sqrt (2 / ((m : ℝ) * 2 ^ j)) =
        Real.sqrt (2 / m) * Real.sqrt (1 / 2) ^ j := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
        ← pow_mul, Nat.mul_comm j 2, pow_mul, Real.sq_sqrt (by positivity), div_pow, one_pow]
      ring
    rw [h]
    ring
  have hs : ∑' j : ℕ, eLpNorm (deviationSum W R (m * 2 ^ j)) 2 P ≠ ∞ := by
    simp_rw [he]
    exact hsum
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hs] with ω hω
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hω.tendsto_atTop_zero

private theorem fixed_prefix (hW : IsPreBrownianReal W P) (T : ℝ≥0) (l m : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => squares T (fun t => W t.toNNReal ω) (j + l) (m * 2 ^ j))
      atTop (𝓝 (mesh T l m)) := by
  by_cases hm : m = 0
  · subst m
    simp [squares]
  let R := (mesh T l m).toNNReal
  have hR : (R : ℝ) = mesh T l m := Real.coe_toNNReal _ (mesh_nonneg ..)
  have hh (j k : ℕ) : (mesh T (j + l) k).toNNReal = R * k / (↑(m * 2 ^ j : ℕ)) := by
    apply NNReal.coe_inj.mp
    rw [Real.coe_toNNReal _ (mesh_nonneg ..), NNReal.coe_div, NNReal.coe_mul, hR]
    unfold mesh
    push_cast
    rw [pow_add]
    field_simp
  filter_upwards [mesh_l2 hW R hm] with ω hω
  have h := hω.add_const (R : ℝ)
  rw [zero_add, hR] at h
  apply h.congr'
  filter_upwards with j
  simp only [deviationSum, hR, sub_add_cancel, squares, jump, hh, Nat.cast_add, Nat.cast_one]

/-- At a fixed nonnegative horizon, almost every pre-Brownian path has cumulative
squared increments converging uniformly to elapsed time over all dyadic grid points.
No path continuity is required for this assertion. -/
theorem ae_dyadic_variation (hW : IsPreBrownianReal W P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, HasDyadicVariation T (fun t => W t.toNNReal ω) := by
  have h : ∀ᵐ ω ∂P, ∀ l m : ℕ, Tendsto
      (fun j : ℕ => squares T (fun t => W t.toNNReal ω) (j + l) (m * 2 ^ j))
      atTop (𝓝 (mesh T l m)) :=
    ae_all_iff.mpr fun l => ae_all_iff.mpr fun m => fixed_prefix hW T l m
  exact h.mono fun _ hw => coarse_to_uniform hw

end

end Domains.Biology.CancerGenomics.DetectionDelay
