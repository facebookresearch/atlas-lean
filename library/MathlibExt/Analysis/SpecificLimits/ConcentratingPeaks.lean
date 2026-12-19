/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rational peaks concentrating at the origin

The height does not shrink, but the points of maximum approach zero. This obstructs uniform
convergence on a compact interval despite pointwise convergence and a uniform bound.
-/

public section

open Set Filter Topology

namespace Real

/-- **Rational peaks concentrating at zero.**
For $n\ge 0$ and $x\in\mathbb R$, set $P_n(x)=nx/(1+(nx)^2)$.

Source: The compact-interval problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.1, p. 176.
The exercise gives the family on $[-1,1]$ for positive indices; the definition here also covers
all real arguments and the index zero. -/
@[expose] noncomputable def concentratingPeak (n : ℕ) (x : ℝ) : ℝ :=
  (n * x) / (1 + (n * x) ^ 2)

private theorem peak_bound (n : ℕ) (x : ℝ) : |concentratingPeak n x| ≤ 1 / 2 := by
  let u : ℝ := n * x
  change |u / (1 + u ^ 2)| ≤ _
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
  apply (div_le_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
  rw [abs_le']
  constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]

private theorem reciprocal_mem (n : ℕ) (hn : 0 < n) : (n : ℝ)⁻¹ ∈ Icc (-1 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(by positivity : 0 ≤ (n : ℝ)⁻¹) |> le_trans (by norm_num : (-1 : ℝ) ≤ 0),
    inv_le_one_of_one_le₀ h⟩

/-- **The concentrating peak reaches its uniform bound at the reciprocal index.**
For every positive integer $n$, $P_n(1/n)=1/2$, while $|P_n(x)|\le 1/2$ for all real $x$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.1, p. 176, poses uniform boundedness on $[-1,1]$ as an exercise. The bound
on the whole real line and the equality at $1/n$ for positive $n$ are proved here. -/
theorem concentratingPeak_attains_half {n : ℕ} (hn : 0 < n) :
    concentratingPeak n (n : ℝ)⁻¹ = 1 / 2 ∧ ∀ x, |concentratingPeak n x| ≤ 1 / 2 := by
  refine ⟨?_, peak_bound n⟩
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  norm_num [concentratingPeak, h]

private theorem reciprocal_indices : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem peak_limit (x : ℝ) : Tendsto (fun n => concentratingPeak n x) atTop (𝓝 0) := by
  by_cases hx : x = 0
  · subst x; simp [concentratingPeak]
  have h := (reciprocal_indices.mul_const x).div
    ((reciprocal_indices.pow 2).add_const (x ^ 2)) (by simp [hx])
  change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * x / (((n : ℝ)⁻¹)^2 + x^2)) atTop
    (𝓝 (0 * x / (0^2 + x^2))) at h
  simp only [zero_mul, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold concentratingPeak
  field_simp

/-- **Concentrating peaks lack uniform equicontinuity and uniformly convergent subsequences.**
On $[-1,1]$, the functions $P_n(x)=nx/(1+(nx)^2)$ are continuous, bounded in absolute value
by $1/2$, and converge to zero at every point. The family is not uniformly equicontinuous, and
no subsequence converges uniformly on that interval to any real-valued function.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.1, p. 176; the explicit
numerical bound is derived here. -/
theorem concentratingPeak_compact_counterexample :
    (∀ n, ContinuousOn (concentratingPeak n) (Icc (-1 : ℝ) 1)) ∧
    (∀ n x, x ∈ Icc (-1 : ℝ) 1 → |concentratingPeak n x| ≤ 1 / 2) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, Tendsto (fun n => concentratingPeak n x) atTop (𝓝 0)) ∧
    (¬ UniformEquicontinuous (fun (n : ℕ) (x : Icc (-1 : ℝ) 1) => concentratingPeak n x)) ∧
    ¬ ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      TendstoUniformlyOn (fun n => concentratingPeak (φ n)) g atTop (Icc (-1 : ℝ) 1) := by
  refine ⟨fun n => ?_, fun n x _ => peak_bound n x, fun x _ => peak_limit x, ?_, ?_⟩
  · unfold concentratingPeak
    fun_prop (disch := intros; positivity)
  · intro he
    obtain ⟨δ, hδ, h⟩ := Metric.uniformEquicontinuous_iff.mp he (1 / 2) (by norm_num)
    obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (reciprocal_indices.eventually_lt_const hδ)).exists
    let z : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let y : Icc (-1 : ℝ) 1 := ⟨(n : ℝ)⁻¹, reciprocal_mem n hn⟩
    have hd : dist y z < δ := by
      change |(n : ℝ)⁻¹ - 0| < δ
      rwa [sub_zero, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    have hh := h y z hd n
    change dist (concentratingPeak n (n : ℝ)⁻¹) (concentratingPeak n 0) < 1 / 2 at hh
    rw [(concentratingPeak_attains_half hn).1] at hh
    norm_num [concentratingPeak, Real.dist_eq] at hh
  · rintro ⟨φ, g, hφ, hu⟩
    have hg (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : g x = 0 :=
      tendsto_nhds_unique (hu.tendsto_at hx) ((peak_limit x).comp hφ.tendsto_atTop)
    obtain ⟨k, hk, hpos⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu (1 / 2) (by norm_num)).and
      (hφ.tendsto_atTop.eventually_gt_atTop 0)).exists
    have hy := reciprocal_mem (φ k) hpos
    have hh := hk _ hy
    rw [hg _ hy, (concentratingPeak_attains_half hpos).1] at hh
    norm_num [Real.dist_eq] at hh

end Real
