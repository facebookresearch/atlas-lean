/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.OperatorRiccatiComparison
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the comparison theorem for operator Riccati equations
-/

@[expose] public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace MathlibExtTest.Analysis.ODE.OperatorRiccatiComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A constant solution: `H = 1` solves `H' + H² + S = 0` with `S = -1`. -/
theorem riccati_const_one (t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ (1 : E →L[ℝ] E))
      (-((1 : E →L[ℝ] E) * 1) - (-1 : E →L[ℝ] E)) s t := by
  convert hasDerivWithinAt_const t s (1 : E →L[ℝ] E) using 1
  simp

omit [FiniteDimensional ℝ E] in
/-- The zero solution: `H₂ = 0` solves `H₂' + H₂² + S₂ = 0` with `S₂ = 0`. -/
theorem riccati_const_zero (t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ (0 : E →L[ℝ] E))
      (-((0 : E →L[ℝ] E) * 0) - (0 : E →L[ℝ] E)) s t := by
  convert hasDerivWithinAt_const t s (0 : E →L[ℝ] E) using 1
  simp

-- The comparison theorem for these constant solutions on `(0, 1]`: `0 ≤ 1`.
example (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) t ≤ (fun _ : ℝ ↦ (1 : E →L[ℝ] E)) t :=
  ContinuousLinearMap.riccati_comparison (S := fun _ ↦ -1) (S₂ := fun _ ↦ 0) (L := -1)
    (fun _ _ ↦ IsSelfAdjoint.one _) (fun _ _ ↦ IsSelfAdjoint.zero _)
    (fun t _ ↦ riccati_const_one t _) (fun t _ ↦ riccati_const_zero t _)
    continuousOn_const continuousOn_const
    (fun _ _ ↦ by rw [ContinuousLinearMap.le_def]; simp)
    (by simp)
    (by rw [ContinuousLinearMap.le_def]; simp) t ht

-- The strict form: here `S₂ - S = 1` is positive definite, so the comparison is strict.
example (x : E) (hx : x ≠ 0) :
    ⟪(0 : E →L[ℝ] E) x, x⟫ < ⟪(1 : E →L[ℝ] E) x, x⟫ :=
  ContinuousLinearMap.riccati_comparison_strict (H := fun _ ↦ 1) (H₂ := fun _ ↦ 0)
    (S := fun _ ↦ -1) (S₂ := fun _ ↦ 0) (L := -1) (a := 0) (b := 1)
    (fun _ _ ↦ IsSelfAdjoint.one _) (fun _ _ ↦ IsSelfAdjoint.zero _)
    (fun t _ ↦ riccati_const_one t _) (fun t _ ↦ riccati_const_zero t _)
    continuousOn_const continuousOn_const
    (fun _ _ ↦ by rw [ContinuousLinearMap.le_def]; simp)
    (by simp)
    (by rw [ContinuousLinearMap.le_def]; simp)
    (t₁ := 1) ⟨zero_lt_one, le_rfl⟩ (fun y hy ↦ by simp [hy]) x hx

omit [FiniteDimensional ℝ E] in
/-- `H t = t⁻¹ • 1` solves `H' + H² + S = 0` with `S = 0` on `(0, 1]`; when `E` is nontrivial, it
blows up at `0`. -/
theorem riccati_inv (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ s⁻¹ • (1 : E →L[ℝ] E))
      (-((t⁻¹ • (1 : E →L[ℝ] E)) * (t⁻¹ • 1)) - 0) (Ioc 0 1) t := by
  have h := (HasDerivAt.smul_const (hasDerivAt_inv ht.1.ne') (1 : E →L[ℝ] E)).hasDerivWithinAt
    (s := Ioc 0 1)
  convert h using 1
  rw [smul_mul_smul, mul_one, sub_zero, ← neg_smul]
  congr 1
  field_simp

omit [FiniteDimensional ℝ E] in
/-- `H₂ t = (t⁻¹ - t) • 1` solves `H₂' + H₂² + S₂ = 0` with `S₂ t = (3 - t²) • 1` on `(0, 1]`. -/
theorem riccati_inv_sub (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ (s⁻¹ - s) • (1 : E →L[ℝ] E))
      (-(((t⁻¹ - t) • (1 : E →L[ℝ] E)) * ((t⁻¹ - t) • 1)) - (3 - t ^ 2) • 1) (Ioc 0 1) t := by
  have h := (HasDerivAt.smul_const (HasDerivAt.sub (hasDerivAt_inv ht.1.ne') (hasDerivAt_id' t))
    (1 : E →L[ℝ] E)).hasDerivWithinAt (s := Ioc 0 1)
  convert h using 1
  rw [smul_mul_smul, mul_one, ← neg_smul, ← sub_smul]
  congr 1
  have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.1.ne'
  linear_combination 2 * h1

-- The main use case: when `E` is nontrivial, `H t = t⁻¹ • 1` blows up at `0`, while
-- `H₂ t - H t = -t • 1 → 0`. The comparison theorem gives `(t⁻¹ - t) • 1 ≤ t⁻¹ • 1` on `(0, 1]`.
example (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (t⁻¹ - t) • (1 : E →L[ℝ] E) ≤ t⁻¹ • 1 := by
  have hsa : ∀ s ∈ Ioc (0 : ℝ) 1, IsSelfAdjoint (s⁻¹ • (1 : E →L[ℝ] E)) :=
    fun _ _ ↦ IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _)
  have hsa₂ : ∀ s ∈ Ioc (0 : ℝ) 1, IsSelfAdjoint ((s⁻¹ - s) • (1 : E →L[ℝ] E)) :=
    fun _ _ ↦ IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _)
  have hS₂ : ContinuousOn (fun s : ℝ ↦ (3 - s ^ 2) • (1 : E →L[ℝ] E)) (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).smul continuous_const).continuousOn
  have hle : ∀ s ∈ Ioc (0 : ℝ) 1, (0 : E →L[ℝ] E) ≤ (3 - s ^ 2) • 1 := fun s hs ↦ by
    rw [ContinuousLinearMap.le_def, sub_zero]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (by nlinarith [hs.1, hs.2])
  have hlim : Tendsto (fun s : ℝ ↦ (s⁻¹ - s) • (1 : E →L[ℝ] E) - s⁻¹ • 1) (𝓝[>] 0) (𝓝 0) := by
    have hfun : (fun s : ℝ ↦ (s⁻¹ - s) • (1 : E →L[ℝ] E) - s⁻¹ • 1) = fun s ↦ (-s) • 1 := by
      funext s
      rw [← sub_smul]
      ring_nf
    rw [hfun]
    have : Tendsto (fun s : ℝ ↦ (-s) • (1 : E →L[ℝ] E)) (𝓝 0) (𝓝 ((-0 : ℝ) • 1)) :=
      (continuous_neg.smul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ContinuousLinearMap.riccati_comparison (S := fun _ ↦ 0) hsa hsa₂ riccati_inv
    riccati_inv_sub continuousOn_const hS₂ hle hlim le_rfl t ht

end MathlibExtTest.Analysis.ODE.OperatorRiccatiComparison
