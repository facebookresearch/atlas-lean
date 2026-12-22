/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.ODE.LocallyLipschitzInState

/-!
# Tests for local Lipschitz control in the state

* A field with one Lipschitz constant in the state on all of `ℝ × ℝ` has local control on every
  domain.
* Local control on `U` gives local control on every smaller domain.
* A field that depends on time alone, however irregularly, has local control with constant `0`:
  only states at the same time are compared.
* For `u' = u² - t²`, the field `(t, x) ↦ x² - t²` has local control on `ℝ × ℝ`, although no
  single constant works on all of it.
* The field `(t, x) ↦ √|x|` has no local control on `ℝ × ℝ`: the compact set `{0} × [0, 1]` has no
  constant.
-/

namespace MathlibExtTest.Analysis.ODE.LocallyLipschitzInState

open Set MathlibExt.Analysis.ODE

/-- A field with one Lipschitz constant $L \ge 0$ in the state on all of $\mathbb{R}^2$ has local
control on every domain $U$. -/
example (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ t u v, |f t u - f t v| ≤ L * |u - v|) : IsLocallyLipschitzInState f U :=
  fun _ _ _ ↦ ⟨L, hL, fun t u v _ _ ↦ h t u v⟩

/-- Local control on $U$ gives local control on every $V \subseteq U$. -/
example {f : ℝ → ℝ → ℝ} {U V : Set (ℝ × ℝ)} (h : IsLocallyLipschitzInState f U) (hVU : V ⊆ U) :
    IsLocallyLipschitzInState f V :=
  fun K hK hKc ↦ h K (hK.trans hVU) hKc

/-- A field $f(t, x) = g(t)$ that depends on time alone has local control on every domain, with
the constant $0$, whatever $g$. -/
example (g : ℝ → ℝ) (U : Set (ℝ × ℝ)) : IsLocallyLipschitzInState (fun t _ ↦ g t) U :=
  fun _ _ _ ↦ ⟨0, le_rfl, fun t u v _ _ ↦ by simp⟩

/-- For $u' = u^2 - t^2$, the field $(t, x) \mapsto x^2 - t^2$ has local control on
$\mathbb{R}^2$. -/
example : IsLocallyLipschitzInState (fun t x ↦ x ^ 2 - t ^ 2) univ := by
  intro K _ hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_abs.comp continuous_snd).continuousOn
  refine ⟨2 * max C 0, by positivity, fun t u v hu hv ↦ ?_⟩
  have hu' : |u| ≤ max C 0 := (hC (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  have hv' : |v| ≤ max C 0 := (hC (mem_image_of_mem _ hv)).trans (le_max_left _ _)
  have hfac : (u ^ 2 - t ^ 2) - (v ^ 2 - t ^ 2) = (u + v) * (u - v) := by ring
  show |(u ^ 2 - t ^ 2) - (v ^ 2 - t ^ 2)| ≤ 2 * max C 0 * |u - v|
  rw [hfac, abs_mul]
  have hsum : |u + v| ≤ 2 * max C 0 := (abs_add_le u v).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- No single constant bounds the difference quotients of $(t, x) \mapsto x^2 - t^2$ in the state
on all of $\mathbb{R}^2$. -/
example : ¬ ∃ L : ℝ, ∀ t u v : ℝ, |(u ^ 2 - t ^ 2) - (v ^ 2 - t ^ 2)| ≤ L * |u - v| := by
  rintro ⟨L, hL⟩
  have hpos : 0 < |L| + 1 := by positivity
  have h := hL 0 (|L| + 1) 0
  have hlhs : |((|L| + 1) ^ 2 - 0 ^ 2) - (0 ^ 2 - 0 ^ 2)| = (|L| + 1) ^ 2 := by
    rw [abs_of_nonneg (by nlinarith)]
    ring
  have hrhs : |(|L| + 1) - 0| = |L| + 1 := by rw [sub_zero, abs_of_pos hpos]
  rw [hlhs, hrhs] at h
  nlinarith [le_abs_self L, abs_nonneg L]

/-- The field $(t, x) \mapsto \sqrt{|x|}$ has no local control on $\mathbb{R}^2$: on the compact
set $\{0\} \times [0, 1]$ the difference quotient at $0$ is unbounded. -/
example : ¬ IsLocallyLipschitzInState (fun _ x ↦ Real.sqrt |x|) univ := by
  intro h
  obtain ⟨L, hL0, hL⟩ :=
    h ({0} ×ˢ Icc 0 1) (subset_univ _) (isCompact_singleton.prod isCompact_Icc)
  set δ : ℝ := 1 / (L + 1) with hδ
  have hL1 : 0 < L + 1 := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one hL1]
    linarith
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have h1 : |Real.sqrt (abs (δ ^ 2)) - Real.sqrt (abs (0 : ℝ))| ≤ L * |δ ^ 2 - 0| :=
    hL 0 (δ ^ 2) 0 ⟨rfl, sq_nonneg δ, hδ2⟩ ⟨rfl, le_rfl, zero_le_one⟩
  have hsq : Real.sqrt (abs (δ ^ 2)) = δ := by
    rw [abs_of_nonneg (sq_nonneg δ), Real.sqrt_sq hδ0.le]
  rw [hsq, abs_zero, Real.sqrt_zero, sub_zero, sub_zero, abs_of_pos hδ0,
    abs_of_nonneg (sq_nonneg δ)] at h1
  have hLδ : L * δ < 1 := by
    rw [hδ, mul_one_div, div_lt_one hL1]
    linarith
  nlinarith [mul_lt_mul_of_pos_right hLδ hδ0]

end MathlibExtTest.Analysis.ODE.LocallyLipschitzInState
