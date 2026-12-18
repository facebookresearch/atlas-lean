/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The unit ball of quadratic functions on the unit interval

Sampling a quadratic at zero, one half and one bounds its three coefficients. Conversely,
continuous dependence on the coefficients makes the bounded family compact in the uniform norm.
-/

public section

open Set Metric Topology

namespace Real

-- Sample at zero, one half and one to enclose the coefficient vectors in a compact box.
private theorem abs_coeff_le_of_quadratic_bounded {a b c : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |a + b * x + c * x ^ 2| ≤ 1) :
    |a| ≤ 1 ∧ |b| ≤ 8 ∧ |c| ≤ 8 := by
  have h₀ := abs_le.mp (h 0 (by norm_num))
  have h₁ := abs_le.mp (h 1 (by norm_num))
  have hh := abs_le.mp (h (1 / 2) (by norm_num))
  norm_num at h₀ h₁ hh
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [h₀.1, h₀.2, h₁.1, h₁.2, hh.1, hh.2]

/-- **Compactness of the bounded quadratic functions on the unit interval.**
Consider $C([0,1],\mathbb R)$ with the uniform metric. Its subset of functions
$f(x)=a+bx+cx^2$ for real coefficients $a,b,c$ with $|f(x)|\le1$ for all
$x\in[0,1]$ is compact. The coefficient $c$ may be zero.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.4,
Exercise 7.4.11, p. 286, https://www.jirka.org/ra/. -/
theorem isCompact_bounded_quadratics_unitInterval :
    IsCompact {f : C(Icc (0 : ℝ) 1, ℝ) |
      (∃ a b c : ℝ, ∀ x, f x = a + b * (x : ℝ) + c * (x : ℝ) ^ 2) ∧ ∀ x, |f x| ≤ 1} := by
  let E (p : ℝ × ℝ × ℝ) : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ p.1 + p.2.1 * (x : ℝ) + p.2.2 * (x : ℝ) ^ 2, by fun_prop⟩
  have hE : Continuous E := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : (ℝ × ℝ × ℝ) × Icc (0 : ℝ) 1 ↦
      q.1.1 + q.1.2.1 * (q.2 : ℝ) + q.1.2.2 * (q.2 : ℝ) ^ 2)
    fun_prop
  let B := Icc (-1 : ℝ) 1 ×ˢ Icc (-8 : ℝ) 8 ×ˢ Icc (-8 : ℝ) 8
  have hb : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcompact := (hb.image hE).inter_right
    (isClosed_closedBall (x := (0 : C(Icc (0 : ℝ) 1, ℝ))) (ε := 1))
  convert hcompact using 1
  ext f
  constructor
  · rintro ⟨⟨a, b, c, hf⟩, h⟩
    have hh : ∀ x ∈ Icc (0 : ℝ) 1, |a + b * x + c * x ^ 2| ≤ 1 := by
      intro x hx
      simpa only [hf ⟨x, hx⟩] using h ⟨x, hx⟩
    obtain ⟨ha, hb, hc⟩ := abs_coeff_le_of_quadratic_bounded hh
    refine ⟨⟨(a, b, c), ⟨abs_le.mp ha, abs_le.mp hb, abs_le.mp hc⟩, ?_⟩, ?_⟩
    · exact ContinuousMap.ext fun x ↦ (hf x).symm
    · rw [mem_closedBall, dist_zero_right]
      exact (f.norm_le zero_le_one).mpr fun x ↦ by simpa only [Real.norm_eq_abs] using h x
  · rintro ⟨⟨⟨a, b, c⟩, _, rfl⟩, hn⟩
    refine ⟨⟨a, b, c, fun _ ↦ rfl⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right] at hn
    intro x
    simpa only [Real.norm_eq_abs] using ((E (a, b, c)).norm_coe_le_norm x).trans hn

end Real
