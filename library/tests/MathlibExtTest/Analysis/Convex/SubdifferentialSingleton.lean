/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SubdifferentialSingleton
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for differentiability and singleton subdifferentials

The squared norm has a singleton subdifferential at every point. The absolute value at zero has two
subgradients. At a boundary point of the domain, the real part `fun y => (f y).toReal` can have a
derivative although `f` is not finite nearby.
-/

namespace MathlibExtTest.Analysis.Convex.SubdifferentialSingleton

open Filter MetaMathlibExt Set Topology
open scoped InnerProductSpace

-- The epigraph of a continuous convex real-valued function is closed and convex.
private theorem isClosed_and_convex_epigraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : Continuous g) (hconv : ConvexOn ℝ univ g) :
    IsClosed {p : E × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} ∧
      Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
  simp only [EReal.coe_le_coe_iff]
  exact ⟨isClosed_le (hg.comp continuous_fst) continuous_snd, by simpa using hconv.convex_epigraph⟩

-- The squared norm is differentiable, with gradient `2 x`, which is its only subgradient at `x`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) :
    {w : E | InnerProductSpace.toDual ℝ E w ∈
      convexSubdifferential (fun y : E => ((‖y‖ ^ 2 : ℝ) : EReal)) x} = {(2 : ℝ) • x} := by
  have h := isClosed_and_convex_epigraph (E := E) (g := fun y => ‖y‖ ^ 2) (by fun_prop)
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2)
  refine (differentiableAt_iff_existsUnique_mem_convexSubdifferential
    (fun _ => EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ h.1 h.2 x).2 _
    (Eventually.of_forall fun _ => EReal.coe_ne_top _) ?_
  simp only [EReal.toReal_coe]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext z
  simp

-- Both `1` and `-1` are subgradients of the absolute value at zero, so it has no derivative there.
example : ¬ DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
  have h := isClosed_and_convex_epigraph (g := fun y : ℝ => |y|) continuous_abs convexOn_univ_norm
  intro hd
  obtain ⟨v, -, hv⟩ := (differentiableAt_iff_existsUnique_mem_convexSubdifferential
    (fun _ => EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ h.1 h.2 0).1.1
    ⟨Eventually.of_forall fun _ => EReal.coe_ne_top _, by simpa only [EReal.toReal_coe] using hd⟩
  have h1 : (1 : ℝ) = v := hv 1 <| mem_convexSubdifferential_iff.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa using le_abs_self y⟩
  have h2 : (-1 : ℝ) = v := hv (-1) <| mem_convexSubdifferential_iff.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa using neg_le_abs y⟩
  linarith

-- The function that is `0` on the half-line `[0, ∞)` and `+∞` elsewhere.
private noncomputable def halfLine (y : ℝ) : EReal := if 0 ≤ y then 0 else ⊤

private theorem halfLine_toReal : (fun y => (halfLine y).toReal) = fun _ => 0 := by
  ext y
  by_cases hy : 0 ≤ y <;> simp [halfLine, hy]

private theorem halfLine_epigraph :
    {p : ℝ × ℝ | halfLine p.1 ≤ (p.2 : EReal)} = Ici 0 ×ˢ Ici 0 := by
  ext ⟨y, t⟩
  by_cases hy : 0 ≤ y <;> simp [halfLine, hy]

-- At the boundary point `0` of its domain, its real part has a derivative,
example : HasFDerivAt (fun y => (halfLine y).toReal) (0 : ℝ →L[ℝ] ℝ) 0 := by
  rw [halfLine_toReal]
  exact hasFDerivAt_const 0 0

-- but it takes the value `+∞` arbitrarily close to `0`, and its subdifferential is no singleton.
example : ¬ ∃! v : ℝ, InnerProductSpace.toDual ℝ ℝ v ∈ convexSubdifferential halfLine 0 := by
  have hbot (y : ℝ) : halfLine y ≠ ⊥ := by
    by_cases hy : 0 ≤ y <;> simp [halfLine, hy]
  rw [← (differentiableAt_iff_existsUnique_mem_convexSubdifferential hbot
    ⟨0, by simp [halfLine]⟩ (by rw [halfLine_epigraph]; exact isClosed_Ici.prod isClosed_Ici)
    (by rw [halfLine_epigraph]; exact (convex_Ici 0).prod (convex_Ici 0)) 0).1]
  rintro ⟨hnear, -⟩
  have h0 : Ici (0 : ℝ) ∈ 𝓝 0 := by
    filter_upwards [hnear] with y hy
    by_contra hneg
    exact hy (by simpa [halfLine] using hneg)
  simpa using mem_interior_iff_mem_nhds.2 h0

end MathlibExtTest.Analysis.Convex.SubdifferentialSingleton
