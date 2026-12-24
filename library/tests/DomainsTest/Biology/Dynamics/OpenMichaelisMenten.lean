/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.OpenMichaelisMenten

/-! Tests for the open Michaelis–Menten mechanism: the point $P_0$ and the Jacobian at
$k_0 = k_1 = k_{-1} = k_2 = 1$, $e_T = 2$, a constant solution at $P_0$ (non-vacuity of
`IsSolution`), convergence for these parameters, the boundary $e_T = 0$, the values of
`qssValue` and `qssComplex` at $k_1 = 0$, the QSS curve and the zero set in the reducible case,
the invariant QSS curve at $e_T = 0$, a state of the wedge and a value of $\varepsilon^*$. -/

open Filter Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (complexRate qssComplex michaelisConstant)

namespace DomainsTest.Biology.Dynamics.OpenMichaelisMenten

open Domains.Biology.Dynamics.OpenMichaelisMenten

/-- For $k_0 = k_1 = k_{-1} = k_2 = 1$ and $e_T = 2$, the point $P_0$ is $(2, 1)$. -/
example : stationaryPoint 1 1 1 1 2 = (2, 1) := by
  simp only [stationaryPoint_def, Prod.mk.injEq]
  norm_num

/-- For $k_1 = k_{-1} = k_2 = 1$ and $e_T = 2$, the Jacobian matrix at $(2, 1)$ has trace $-5$
and determinant $1$. -/
example : (jacobian 1 1 1 2 2 1).trace = -5 ∧ (jacobian 1 1 1 2 2 1).det = 1 := by
  rw [jacobian_def, Matrix.trace_fin_two, Matrix.det_fin_two_of]
  norm_num

/-- For $k_0 = k_1 = k_{-1} = k_2 = 1$ and $e_T = 2$, the constant pair $s \equiv 2$,
$c \equiv 1$ is a solution of the open system. -/
example : IsSolution 1 1 1 1 2 (fun _ => 2) (fun _ => 1) where
  hasDerivAt_substrate t _ := by
    convert hasDerivAt_const t (2 : ℝ) using 1
    rw [openSubstrateRate_def]
    norm_num
  hasDerivAt_complex t _ := by
    convert hasDerivAt_const t (1 : ℝ) using 1
    simp only [complexRate]
    norm_num

/-- For $k_0 = k_1 = k_{-1} = k_2 = 1$ and $e_T = 2$, every solution with $s(0), c(0) \ge 0$
converges to $(2, 1)$. -/
example {s c : ℝ → ℝ} (h : IsSolution 1 1 1 1 2 s c) (hs : 0 ≤ s 0) (hc : 0 ≤ c 0) :
    Tendsto (fun t => (s t, c t)) atTop (𝓝 (2, 1)) := by
  have h₀ := h.tendsto_stationaryPoint zero_le_one one_pos zero_le_one one_pos (by norm_num) hs hc
  have hP : stationaryPoint 1 1 1 1 2 = (2, 1) := by
    rw [stationaryPoint_def]
    norm_num
  rwa [hP] at h₀

/-- For $e_T = 0$ and $k_0 = k_1 = k_{-1} = k_2 = 1$, there is a solution with $s(0) = c(0) = 1$,
and it has $c(t) > 0 = e_T$ at every $t \ge 0$. -/
example : ∃ s c : ℝ → ℝ, IsSolution 1 1 1 1 0 s c ∧ s 0 = 1 ∧ c 0 = 1 ∧
    ∀ t, 0 ≤ t → 0 < c t := by
  obtain ⟨s, c, h, hs, hc, -⟩ := exists_isSolution (k₀ := 1) (k₁ := 1) (kb := 1) (k₂ := 1)
    (eT := 0) zero_le_one zero_le_one zero_le_one zero_le_one le_rfl zero_le_one zero_le_one
  refine ⟨s, c, h, hs, hc, fun t ht => ?_⟩
  exact h.complex_pos_of_eT_eq_zero rfl (by rw [hc]; norm_num) ht

/-- At $k_1 = 0$, $k_{-1} = k_2 = 1$, $e_T = 2$ and $s = 3$, `qssValue` is $0$ while
`qssComplex` is $2 = e_T$. -/
example : qssValue 0 1 1 2 3 = 0 ∧ qssComplex 0 1 1 2 3 = 2 := by
  refine ⟨by rw [qssValue_def]; norm_num, ?_⟩
  simp only [qssComplex, michaelisConstant]
  norm_num

/-- For $k_1 = 1$, $k_{-1} = k_2 = 0$ and $e_T = 3$, the state $(5, 3)$ lies on the QSS curve. -/
example : ((5 : ℝ), (3 : ℝ)) ∈ qssCurve 1 0 0 3 := by
  rw [qssCurve_zero_zero one_pos]
  norm_num

/-- For $k_0 = k_1 = e_T = 1$ and $k_{-1} = k_2 = 0$, the zero set $\{(s, c) : (1 - c)s = 0\}$
(of `complexRate`) is not forward invariant. -/
example : ¬ IsForwardInvariant 1 1 0 0 1 {p | complexRate 1 0 0 p.1 p.2 (1 - p.2) = 0} :=
  (not_isForwardInvariant_zero_zero zero_le_one zero_le_one zero_le_one (by norm_num)).2

/-- For $e_T = 0$ and $k_0 = k_1 = k_{-1} = k_2 = 1$, the QSS curve is forward invariant. -/
example : IsForwardInvariant 1 1 1 1 0 (qssCurve 1 1 1 0) :=
  (isForwardInvariant_qssCurve_iff zero_le_one zero_le_one zero_le_one zero_le_one le_rfl).2
    (Or.inl rfl)

/-- For $k_0 = k_1 = k_{-1} = k_2 = 1$ and $e_T = 2$, the origin lies in the wedge $W_1$. -/
example : ((0 : ℝ), (0 : ℝ)) ∈ wedge 1 1 1 1 2 := by
  rw [mem_wedge_iff]
  norm_num

/-- For $k_0 = k_1 = 2$, $k_{-1} = k_2 = 1$ and $e_T = 4$, $\varepsilon^* = 4$. -/
example : epsStar 2 2 1 1 4 = 4 := by
  rw [epsStar_def]
  norm_num

end DomainsTest.Biology.Dynamics.OpenMichaelisMenten
