/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Ring

/-!
# Oxygen consumption in the core of an encapsulated transplant

The truncated Michaelis–Menten response is nonincreasing and globally Lipschitz in the
transformed oxygen variable. It vanishes at and above the hypoxia threshold.
-/

public section

namespace Domains.Biology.SystemsBiology.CoreShellOxygen

/-- **Oxygen response of the transplanted cells.** For real parameters $c_0,c_1$ and transformed
oxygen variable $z$, the core response is $(c_0-z)/(c_1-z)$ if $z \le c_0$ and zero otherwise.
Division by zero gives zero; in the model $0<c_0<c_1$ so the denominator in the first branch
is positive.

Source: [T. G. de Jong, G. Prokert and A. E. Sterk, *Reaction-diffusion transport into
core-shell geometry: Well-posedness and stability of stationary solutions*
(model (6)–(7)) (not read; unverified)][deJong2023coreShell]. -/
noncomputable def oxygenResponse (c₀ c₁ z : ℝ) : ℝ :=
  if z ≤ c₀ then (c₀ - z) / (c₁ - z) else 0

/-- **Bounds and monotonicity of the core oxygen response.** For $0<c_0<c_1$, let $\varphi$ be
the ratio $(c_0-z)/(c_1-z)$ up to $c_0$ and zero above it. For every real $z$,
$0 \le \varphi(z)<1$ and $z\varphi(z) \le c_0$. The response is nonincreasing and Lipschitz
on the real line with constant $1/(c_1-c_0)$.

Source: [T. G. de Jong, G. Prokert and A. E. Sterk, *Reaction-diffusion transport into
core-shell geometry: Well-posedness and stability of stationary solutions*
(Lemma 1) (not read; unverified)][deJong2023coreShell]. -/
theorem oxygenResponse_bounds {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    (∀ z, 0 ≤ oxygenResponse c₀ c₁ z ∧ oxygenResponse c₀ c₁ z < 1 ∧
      z * oxygenResponse c₀ c₁ z ≤ c₀) ∧ Antitone (oxygenResponse c₀ c₁) ∧
      LipschitzWith ((c₁ - c₀)⁻¹).toNNReal (oxygenResponse c₀ c₁) := by
  have hd : 0 < c₁ - c₀ := sub_pos.mpr hc
  have bound (z : ℝ) : 0 ≤ oxygenResponse c₀ c₁ z ∧ oxygenResponse c₀ c₁ z < 1 := by
    unfold oxygenResponse
    split_ifs with hz
    · have hden := sub_pos.mpr (hz.trans_lt hc)
      exact ⟨div_nonneg (sub_nonneg.mpr hz) hden.le, (div_lt_one hden).mpr (by linarith)⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have diff (x y : ℝ) (hxy : x ≤ y) :
      oxygenResponse c₀ c₁ y ≤ oxygenResponse c₀ c₁ x ∧
      oxygenResponse c₀ c₁ x - oxygenResponse c₀ c₁ y ≤ (y - x) / (c₁ - c₀) := by
    by_cases hy : y ≤ c₀
    · have hx := hxy.trans hy
      have h₁ : 0 < c₁ - x := by linarith
      have h₂ : 0 < c₁ - y := by linarith
      have he : oxygenResponse c₀ c₁ x - oxygenResponse c₀ c₁ y =
          (y - x) * (c₁ - c₀) / ((c₁ - x) * (c₁ - y)) := by
        rw [oxygenResponse, ite_eq_left hx, oxygenResponse, ite_eq_left hy,
          div_sub_div _ _ h₁.ne' h₂.ne']
        ring
      rw [← sub_nonneg, he]
      refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hd.le) (mul_pos h₁ h₂).le, ?_⟩
      rw [div_le_div_iff₀ (mul_pos h₁ h₂) hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith) (by linarith) hd.le h₁.le) (sub_nonneg.mpr hxy)
    · rw [show oxygenResponse c₀ c₁ y = 0 by simp [oxygenResponse, hy], sub_zero]
      refine ⟨(bound x).1, ?_⟩
      unfold oxygenResponse
      split_ifs with hx
      · exact div_le_div₀ (sub_nonneg.mpr hxy) (by linarith) hd (by linarith)
      · exact div_nonneg (sub_nonneg.mpr hxy) hd.le
  refine ⟨fun z => ⟨(bound z).1, (bound z).2, ?_⟩, fun x y h => (diff x y h).1, ?_⟩
  · by_cases hz : z ≤ c₀
    · exact (mul_le_mul_of_nonneg_right hz (bound z).1).trans
        (mul_le_of_le_one_right hc₀.le (bound z).2.le)
    · simp [oxygenResponse, hz, hc₀.le]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]
      exact this y x (le_of_not_ge hxy)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (diff x y hxy).1),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hd.le),
      ← div_eq_inv_mul]
    exact (diff x y hxy).2

end Domains.Biology.SystemsBiology.CoreShellOxygen
