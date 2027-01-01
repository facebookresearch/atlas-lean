/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Normed.Module.Basic
import MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillation of a scale-invariant planar quotient

Positive scaling preserves each value of the quotient, so the image of every neighbourhood of
zero already contains its entire range. Along the line $(1, t)$ the quotient takes every value
between $-1/2$ and $1/2$. Thus the oscillation at zero is the full width of this interval.
-/

public section

open Set Filter Metric
open MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuityWanted
open scoped Topology ENNReal

namespace ScaleInvariantOscillation

variable {E : Type*} [TopologicalSpace E] [Zero E] [SMulWithZero ℝ E] [ContinuousSMul ℝ E]

/-- **Every neighbourhood of the origin sees the full range of a scale-invariant function.**
Let $E$ be a topological space with a zero and a continuous real scalar multiplication satisfying
$t\cdot 0=0$ and $0\cdot x=0$, and let $f:E\to A$ be any function satisfying $f(tx)=f(x)$ for
every $x$ and every real $t>0$. For every neighbourhood $N$ of zero, $f(N)=f(E)$. A real normed
space, such as the plane $\mathbb{R}^2$, is the special case.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.10, p. 122, poses the oscillation problem for a particular planar quotient. This general
neighbourhood-image statement is derived here. -/
theorem image_nhds_eq_range {A : Type*} {f : E → A} (hf : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = f x)
    {N : Set E} (hN : N ∈ 𝓝 (0 : E)) : f '' N = range f := by
  refine (image_subset_range ..).antisymm ?_
  rintro _ ⟨x, rfl⟩
  have H : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    simpa only [zero_smul] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨r, hr, hmem⟩ := (hp.and (H hN)).exists
  exact ⟨r • x, hmem, hf r hr x⟩

/-- **Origin oscillation of a function constant on positive rays.**
For a function $f$ with values in a pseudo extended metric space, on a topological space with a
zero and a continuous real scalar multiplication satisfying $t\cdot 0=0$ and $0\cdot x=0$, if
$f(tx)=f(x)$ for every $t>0$, its oscillation at zero is the extended diameter of its range.
The value at the origin is included when computing this diameter. A real normed space is the
special case.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.10, p. 122, poses the planar example. The scale-invariant diameter formula is derived here. -/
theorem oscillation_zero_eq_ediam_range {A : Type*} [PseudoEMetricSpace A] {f : E → A}
    (hf : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = f x) : oscillation f 0 = ediam (range f) := by
  unfold oscillation
  refine (biInf_le _ (show range f ∈ (𝓝 0).map f by simp)).antisymm ?_
  refine le_iInf fun T => le_iInf fun hT => ediam_mono ?_
  rw [← image_nhds_eq_range hf (Filter.mem_map.mp hT)]
  exact image_preimage_subset f T

private noncomputable abbrev quotient (p : ℝ × ℝ) := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

private theorem invariant (r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) : quotient (r • p) = quotient p := by
  change (r * p.1) * (r * p.2) / ((r * p.1) ^ 2 + (r * p.2) ^ 2) = _
  rw [show (r * p.1) ^ 2 + (r * p.2) ^ 2 = r ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    show (r * p.1) * (r * p.2) = r ^ 2 * (p.1 * p.2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]

/-- **Range of the planar quotient on every neighbourhood of zero.**
The function equal to $xy/(x ^ 2 + y ^ 2)$ away from the origin and zero at the origin takes exactly
the values in $[-1/2,1/2]$ in each neighbourhood of $(0,0)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.10, p. 122, specifies this function and asks for its oscillation. The full interval of
attained values on every neighbourhood is derived here. -/
theorem image_planar_quotient {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 0) :
    (fun p : ℝ × ℝ => p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) '' N = Icc (-(1 / 2)) (1 / 2) := by
  rw [image_nhds_eq_range invariant hN]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    change -(1 / 2) ≤ x * y / (x ^ 2 + y ^ 2) ∧ x * y / (x ^ 2 + y ^ 2) ≤ 1 / 2
    by_cases h : x ^ 2 + y ^ 2 = 0
    · rw [h, div_zero]; norm_num
    · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith [sq_nonneg (x + y)]),
        (div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg (x - y)])⟩
  · let g (t : ℝ) := t / (1 + t ^ 2)
    have hg : Continuous g := continuous_id.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by change 1 + t ^ 2 ≠ 0; positivity)
    have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hg.continuousOn
    have hends : Icc (-(1 / 2)) (1 / 2) ⊆ g '' Icc (-1) 1 := by
      rwa [show g (-1) = -(1 / 2) by norm_num [g], show g 1 = 1 / 2 by norm_num [g]] at h
    intro y hy
    obtain ⟨t, -, rfl⟩ := hends hy
    exact ⟨(1, t), by simp [quotient, g]⟩

/-- **Pointwise oscillation of the function $xy/(x ^ 2 + y ^ 2)$.**
For the planar quotient with value zero at the origin, the oscillation equals one at the
origin and zero at every other point.

Source: Computing this oscillation is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise 10.4.10, p. 122. The
explicit values are derived here. -/
theorem oscillation_planar_quotient (p : ℝ × ℝ) :
    oscillation (fun q : ℝ × ℝ => q.1 * q.2 / (q.1 ^ 2 + q.2 ^ 2)) p = if p = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · subst p; simp only [ite_true]; rw [oscillation_zero_eq_ediam_range invariant]
    have h := image_planar_quotient (N := univ) univ_mem
    rw [image_univ] at h
    rw [h, Real.ediam_Icc]; norm_num
  · simp only [hp, ite_false]
    obtain ⟨hc, -⟩ := continuousOn_compl_and_not_continuousAt_mul_div_sq_add_sq quotient
        ⟨fun _ _ => rfl, by norm_num [quotient]⟩
    exact (hc.continuousAt (isOpen_compl_singleton.mem_nhds hp)).oscillation_eq_zero

end ScaleInvariantOscillation
