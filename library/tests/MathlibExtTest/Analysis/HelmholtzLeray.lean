/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HelmholtzLeray
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Tests for the Helmholtz–Leray decomposition.

* The unit ball of `ℝⁿ` is a bounded Lipschitz domain (`isBoundedLipschitzDomain_ball`): near a
  boundary point `x₀` it lies on one side of the graph of `-√(1 - ‖P y‖²)` over the component `P y`
  of `y` orthogonal to `x₀`.
* On the unit disk (`n = 2`) and the unit ball (`n = 3`) every square-integrable field is the sum
  of a divergence-free field with zero normal component and a weak gradient of an `H¹` function.
* On both, a divergence-free field with components in `H¹₀` that is also a weak gradient of an `H¹`
  function vanishes, and a weakly divergence-free field with zero normal component is an `L²`
  limit of test velocities.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.HelmholtzLeray

open MeasureTheory Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.HelmholtzLerayWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDivergenceOn HasZeroNormalComponentOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

private theorem abs_sqrt_sub_le {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) : |√(1 - a ^ 2) - √(1 - b ^ 2)| ≤ |a - b| := by
  have h1 : 1 / 2 ≤ √(1 - a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : 1 / 2 ≤ √(1 - b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have e1 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have e2 : √(1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  set A := √(1 - a ^ 2)
  set B := √(1 - b ^ 2)
  have h : |A - B| * (A + B) = |a - b| * (a + b) := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ A + B), ← abs_of_nonneg (by linarith : 0 ≤ a + b),
      ← abs_mul, ← abs_mul, ← abs_neg]
    congr 1
    linarith
  nlinarith [abs_nonneg (A - B), abs_nonneg (a - b)]

theorem isBoundedLipschitzDomain_ball (n : ℕ) :
    IsBoundedLipschitzDomain (Metric.ball (0 : E n) 1) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun x₀ hx₀ => ?_⟩
  rw [frontier_ball (0 : E n) one_ne_zero, mem_sphere_zero_iff_norm] at hx₀
  let P : E n → E n := fun y => y - ⟪y, x₀⟫ • x₀
  have hP : ∀ y, ‖P y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, x₀⟫ ^ 2 := fun y => by
    simp only [P]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hx₀, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hPle : ∀ y, ‖P y‖ ≤ ‖y‖ := fun y =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hP]; nlinarith [sq_nonneg ⟪y, x₀⟫])
  have hPsub : ∀ y z, P y - P z = P (y - z) := fun y z => by
    simp only [P, inner_sub_left]
    module
  have hx1 : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀, one_pow]
  have hPx : ∀ y (c : ℝ), P (y + c • -x₀) = P y := fun y c => by
    simp only [P, inner_add_left, inner_smul_left, inner_neg_left, hx1]
    simp only [RCLike.conj_to_real]
    module
  refine ⟨1 / 2, by norm_num, -x₀, by rw [norm_neg, hx₀], 1,
    fun y => -√(1 - min ‖P y‖ (1 / 2) ^ 2), LipschitzWith.of_dist_le_mul fun y z => ?_,
    fun y c => by simp only [hPx], ?_⟩
  · rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← abs_neg]
    calc |-(-√(1 - min ‖P y‖ (1 / 2) ^ 2) - -√(1 - min ‖P z‖ (1 / 2) ^ 2))|
        = |√(1 - min ‖P y‖ (1 / 2) ^ 2) - √(1 - min ‖P z‖ (1 / 2) ^ 2)| := by
          congr 1; ring
      _ ≤ |min ‖P y‖ (1 / 2) - min ‖P z‖ (1 / 2)| :=
          abs_sqrt_sub_le (le_min (norm_nonneg _) (by norm_num)) (min_le_right _ _)
            (le_min (norm_nonneg _) (by norm_num)) (min_le_right _ _)
      _ ≤ |‖P y‖ - ‖P z‖| := by
          refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
          simp
      _ ≤ ‖P y - P z‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖y - z‖ := by rw [hPsub]; exact hPle _
  · ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
      and_comm (a := ‖y‖ < 1)]
    refine and_congr_right fun hy => ?_
    rw [dist_eq_norm] at hy
    have hPx₀ : P x₀ = 0 := by simp only [P, hx1, one_smul, sub_self]
    have h1 : ‖P y‖ < 1 / 2 := by
      have h := hPle (y - x₀)
      rw [← hPsub, hPx₀, sub_zero] at h
      linarith
    have h2 : 0 ≤ ⟪y, x₀⟫ := by
      have h := (abs_le.1 (abs_real_inner_le_norm (y - x₀) x₀)).1
      rw [inner_sub_left, hx1, hx₀] at h
      linarith
    rw [min_eq_left h1.le, inner_neg_right, neg_lt_neg_iff, Real.lt_sqrt h2, hP,
      ← sq_lt_one_iff₀ (norm_nonneg y)]
    constructor <;> intro h <;> linarith

/-- Helmholtz decomposition on the unit ball of `ℝ²` or `ℝ³`. -/
theorem exists_decomposition_ball {n : ℕ} (hn : n = 2 ∨ n = 3)
    (v : VelocityL2 (Metric.ball (0 : E n) 1)) :
    ∃ u g : VelocityL2 (Metric.ball (0 : E n) 1), v = u + g ∧
      IsWeakDivergenceOn (Metric.ball 0 1) (fun i x => u x i) 0 ∧
      HasZeroNormalComponentOn (Metric.ball 0 1) (fun i x => u x i) ∧
      ∃ q : E n → ℝ, MemH1On (Metric.ball 0 1) q ∧
        ∀ i, IsWeakPartialDerivOn (Metric.ball 0 1) i q (fun x => g x i) := by
  obtain ⟨-, -, -, hproj, -, hH, hG, -⟩ :=
    divergence_free_spaces_helmholtz_leray hn (isBoundedLipschitzDomain_ball n)
  have h := (hH _).1 (helmholtzLerayProjection (Metric.ball (0 : E n) 1) v).2
  exact ⟨_, _, (add_sub_cancel _ v).symm, h.1, h.2, (hG _).1 (hproj v)⟩

example (v : VelocityL2 (Metric.ball (0 : E 2) 1)) :
    ∃ u g : VelocityL2 (Metric.ball (0 : E 2) 1), v = u + g ∧
      HasZeroNormalComponentOn (Metric.ball 0 1) (fun i x => u x i) ∧
      ∃ q : E 2 → ℝ, MemH1On (Metric.ball 0 1) q ∧
        ∀ i, IsWeakPartialDerivOn (Metric.ball 0 1) i q (fun x => g x i) := by
  obtain ⟨u, g, h, -, h2, h3⟩ := exists_decomposition_ball (.inl rfl) v
  exact ⟨u, g, h, h2, h3⟩

example (v : VelocityL2 (Metric.ball (0 : E 3) 1)) :
    ∃ u g : VelocityL2 (Metric.ball (0 : E 3) 1), v = u + g ∧
      HasZeroNormalComponentOn (Metric.ball 0 1) (fun i x => u x i) ∧
      ∃ q : E 3 → ℝ, MemH1On (Metric.ball 0 1) q ∧
        ∀ i, IsWeakPartialDerivOn (Metric.ball 0 1) i q (fun x => g x i) := by
  obtain ⟨u, g, h, -, h2, h3⟩ := exists_decomposition_ball (.inr rfl) v
  exact ⟨u, g, h, h2, h3⟩

/-- On the unit ball, a no-slip divergence-free field that is a gradient vanishes. -/
theorem eq_zero_of_noSlip_of_gradient {n : ℕ} (hn : n = 2 ∨ n = 3)
    {u : VelocityL2 (Metric.ball (0 : E n) 1)}
    (h0 : ∀ i, MemH10On (Metric.ball 0 1) (fun x => u x i))
    (hd : IsWeakDivergenceOn (Metric.ball 0 1) (fun i x => u x i) 0) {q : E n → ℝ}
    (hq : MemH1On (Metric.ball 0 1) q)
    (hg : ∀ i, IsWeakPartialDerivOn (Metric.ball 0 1) i q (fun x => u x i)) : u = 0 := by
  obtain ⟨hcl, -, -, -, -, -, hG, V, J, -, -, hgraph, -, -, hV⟩ :=
    divergence_free_spaces_helmholtz_leray hn (isBoundedLipschitzDomain_ball n)
  obtain ⟨v, rfl⟩ := (hV u).2 ⟨h0, hd⟩
  have hmem : (J v, (v : GradientL2 (Metric.ball (0 : E n) 1))) ∈
      closure (testVelocityGraphs (Metric.ball (0 : E n) 1)) :=
    hgraph.subset ⟨v, rfl, rfl⟩
  have hv : J v ∈ closure (testVelocities (Metric.ball (0 : E n) 1)) :=
    map_mem_closure (f := Prod.fst) continuous_fst hmem fun p hp => by
      obtain ⟨φ, h1, h2, -⟩ := hp
      exact ⟨φ, h1, h2⟩
  have hH : J v ∈ H (Metric.ball (0 : E n) 1) := hcl.superset hv
  exact inner_self_eq_zero.1 ((hG _).2 ⟨q, hq, hg⟩ _ hH)

/-- On the unit ball, solenoidal fields with zero normal component are limits of test velocities. -/
example {n : ℕ} (hn : n = 2 ∨ n = 3) {u : VelocityL2 (Metric.ball (0 : E n) 1)}
    (hd : IsWeakDivergenceOn (Metric.ball 0 1) (fun i x => u x i) 0)
    (h0 : HasZeroNormalComponentOn (Metric.ball 0 1) (fun i x => u x i)) :
    u ∈ closure (testVelocities (Metric.ball (0 : E n) 1)) := by
  obtain ⟨hcl, -, -, -, -, hH, -⟩ :=
    divergence_free_spaces_helmholtz_leray hn (isBoundedLipschitzDomain_ball n)
  exact hcl.subset ((hH u).2 ⟨hd, h0⟩)

end MathlibExtTest.Analysis.HelmholtzLeray
