/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LimitingHodgeStructures
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith

/-!
# Opposed projections on the upper half-plane

Holomorphic local frames give constant ranks. Exhaustivity at one point and
opposition then give uniform bounds for the grading. The difference of successive
opposed projections takes values in a single Hodge component.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x : EuclideanSpace ℂ (Fin r)}

/-- Level `p` of the given variation at `z` in the prescribed complex coordinates. -/
def level (p : ℤ) (z : ℂ) : Submodule ℂ E := (H.F z p).map e.toLinearMap

/-- The image in complex coordinates of the conjugate of level `w + 1 - p`. -/
def opposite (p : ℤ) (z : ℂ) : Submodule ℂ E :=
  ((H.F z (w + 1 - p)).map C.conjugation.toLinearMap).map e.toLinearMap

/-- The Hodge subspace of bidegree `(p,w-p)` in complex coordinates. -/
def piece (p : ℤ) (z : ℂ) : Submodule ℂ E := level H p z ⊓ opposite H (p + 1) z

/-- The level membership test from `Submodule.map_equiv_eq_comap_symm`. -/
theorem mem_level : x ∈ level H p z ↔ e.symm x ∈ H.F z p := by
  unfold level
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl

/-- On the upper half-plane, levels decrease with the index. -/
theorem level_anti (hz : 0 < z.im) (h : p ≤ q) : level H q z ≤ level H p z := by
  obtain ⟨F, he⟩ := H.pure z hz
  unfold level
  rw [← he]
  exact Submodule.map_mono (F.antitone h)

/-- On the upper half-plane the opposite spaces increase with the index. -/
theorem opposite_mono (hz : 0 < z.im) (h : p ≤ q) : opposite H p z ≤ opposite H q z := by
  obtain ⟨F, he⟩ := H.pure z hz
  unfold opposite
  rw [← he]
  exact Submodule.map_mono (Submodule.map_mono (F.antitone (sub_le_sub_left h _)))

/-- The two subspaces are complementary on the upper half-plane by purity. -/
theorem opposed (hz : 0 < z.im) (p : ℤ) : IsCompl (level H p z) (opposite H p z) := by
  obtain ⟨F, he⟩ := H.pure z hz
  unfold level opposite
  rw [← he]
  exact (F.opposed p).map (Submodule.orderIsoMapComap e)

/-- The rank of a given level agrees at any two points of the upper half-plane.
Use `IsPreconnected.constant` on the locally constant frame size. -/
theorem level_rank {u : ℂ} (hz : 0 < z.im) (hu : 0 < u.im) (p : ℤ) :
    Module.finrank ℂ (level H p z) = Module.finrank ℂ (level H p u) := by
  apply (convex_halfSpace_im_gt 0).isPreconnected.constant
    (f := fun t => Module.finrank ℂ (level H p t)) _ hz hu
  intro t ht
  obtain ⟨ε, hε, -, n, s, -, hs⟩ := H.holomorphic t ht p
  have hr (v : ℂ) (hv : v ∈ Metric.ball t ε) : Module.finrank ℂ (level H p v) = n := by
    rw [level, (hs v hv).2, finrank_span_eq_card (hs v hv).1, Fintype.card_fin]
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.congr_of_eventuallyEq (f := fun _ => n) continuousAt_const
  filter_upwards [Metric.ball_mem_nhds t hε] with v hv using hr v hv

/-- Two fixed integer levels give the full and zero spaces, respectively, at every
point of the upper half-plane. -/
theorem level_bounds :
    ∃ a b : ℤ, a ≤ b ∧ ∀ z : ℂ, 0 < z.im → level H a z = ⊤ ∧ level H (b + 1) z = ⊥ := by
  have hi : 0 < Complex.I.im := by simp
  obtain ⟨F, he⟩ := H.pure Complex.I hi
  obtain ⟨a, ha⟩ := F.exhaustive
  have full (z : ℂ) (hz : 0 < z.im) : level H a z = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [level_rank H hz hi, level, ← he, ha, Submodule.map_top, LinearEquiv.range,
      finrank_top]
  refine ⟨a, max a (w - a), le_max_left _ _, fun z hz => ⟨full z hz, ?_⟩⟩
  have hf : H.F z a = ⊤ := by
    apply top_unique
    intro x _
    simpa using (mem_level H (x := e x) (p := a) (z := z)).mp
      (by rw [full z hz]; trivial)
  have h := opposed H hz (w - a + 1)
  have ho : opposite H (w - a + 1) z = ⊤ := by
    rw [opposite, show w + 1 - (w - a + 1) = a by omega, hf, Submodule.map_top,
      LinearEquiv.range, Submodule.map_top, LinearEquiv.range]
  have hn := h.inf_eq_bot
  rw [ho, inf_top_eq] at hn
  exact bot_unique ((level_anti H hz (show w - a + 1 ≤ max a (w - a) + 1 by omega)).trans hn.le)

/-- Projection onto a level along its opposed complement on the upper half-plane,
extended by zero elsewhere. -/
def project (p : ℤ) (z : ℂ) : E →L[ℂ] E :=
  if hz : 0 < z.im then
    ((level H p z).projection (opposite H p z) (opposed H hz p)).toContinuousLinearMap
  else 0

/-- The projected vector belongs to the specified level on the upper half-plane,
by `Submodule.projection_apply_mem`. -/
theorem project_mem (hz : 0 < z.im) (p : ℤ) (x : E) : project H p z x ∈ level H p z := by
  rw [project, dite_eq_left hz]
  exact Submodule.projection_apply_mem (opposed H hz p) x

/-- The residual belongs to the opposed subspace on the upper half-plane,
by `Submodule.sub_projection_mem`. -/
theorem residual_mem (hz : 0 < z.im) (p : ℤ) (x : E) : x - project H p z x ∈ opposite H p z := by
  rw [project, dite_eq_left hz]
  exact Submodule.sub_projection_mem (opposed H hz p) x

/-- The projection fixes vectors in its level on the upper half-plane,
by `Submodule.projection_apply_of_mem_left`. -/
theorem project_fix (hz : 0 < z.im) (hx : x ∈ level H p z) : project H p z x = x := by
  rw [project, dite_eq_left hz]
  exact Submodule.projection_apply_of_mem_left (opposed H hz p) hx

/-- The projection kills vectors in its opposed subspace on the upper half-plane,
by `Submodule.projection_apply_of_mem_right`. -/
theorem project_kill (hz : 0 < z.im) (hx : x ∈ opposite H p z) : project H p z x = 0 := by
  rw [project, dite_eq_left hz]
  exact Submodule.projection_apply_of_mem_right (opposed H hz p) hx

/-- The difference of adjacent projections onto levels `p` and `p+1`. -/
def component (p : ℤ) (z : ℂ) : E →L[ℂ] E := project H p z - project H (p + 1) z

/-- Each component lies in the corresponding Hodge piece on the upper half-plane. -/
theorem component_mem (hz : 0 < z.im) (p : ℤ) (x : E) : component H p z x ∈ piece H p z := by
  change project H p z x - project H (p + 1) z x ∈ _ ⊓ _
  refine ⟨(level H p z).sub_mem (project_mem H hz p x)
    (level_anti H hz (by omega : p ≤ p + 1) (project_mem H hz _ x)), ?_⟩
  rw [← sub_sub_sub_cancel_left (project H (p + 1) z x) (project H p z x) x]
  exact (opposite H (p + 1) z).sub_mem (residual_mem H hz _ x)
    (opposite_mono H hz (by omega : p ≤ p + 1) (residual_mem H hz _ x))

/-- On the upper half-plane a component vanishes on a piece of different index. -/
theorem component_other (hz : 0 < z.im) (hx : x ∈ piece H p z) (h : q ≠ p) :
    component H q z x = 0 := by
  change project H q z x - project H (q + 1) z x = 0
  rcases lt_or_gt_of_ne h with hq | hq
  · rw [project_fix H hz (level_anti H hz hq.le hx.1),
      project_fix H hz (level_anti H hz (by omega : q + 1 ≤ p) hx.1), sub_self]
  rw [project_kill H hz (opposite_mono H hz (by omega : p + 1 ≤ q) hx.2),
    project_kill H hz (opposite_mono H hz (by omega : p + 1 ≤ q + 1) hx.2), sub_self]

/-- A single finite set of components sums to the identity everywhere on the upper
half-plane by the telescoping formula `Finset.sum_Ico_int_sub`. -/
theorem finite_grading : ∃ s : Finset ℤ, ∀ z : ℂ, 0 < z.im → ∀ x : E,
    ∑ p ∈ s, component H p z x = x := by
  obtain ⟨a, b, -, hb⟩ := level_bounds H
  let n := a.natAbs + b.natAbs + 1
  refine ⟨Finset.Ico (-(n : ℤ)) n, fun z hz x => ?_⟩
  have h₁ : x ∈ level H (-(n : ℤ)) z :=
    level_anti H hz (show -(n : ℤ) ≤ a by unfold n; omega) (by rw [(hb z hz).1]; trivial)
  have h₂ : project H (n : ℤ) z x ∈ level H (b + 1) z :=
    level_anti H hz (show b + 1 ≤ (n : ℤ) by unfold n; omega) (project_mem H hz _ x)
  rw [(hb z hz).2, Submodule.mem_bot] at h₂
  change ∑ p ∈ Finset.Ico (-(n : ℤ)) n, (project H p z x - project H (p + 1) z x) = x
  rw [Finset.sum_Ico_int_sub n (fun i => project H i z x), h₂, sub_zero, project_fix H hz h₁]

/-- A fixed finite set of indices whose components sum to the identity in the upper
half-plane. It may include zero pieces. -/
def grades : Finset ℤ := (finite_grading H).choose

/-- At every point of the upper half-plane, any vector decomposes into its components over
the fixed finite index set. -/
theorem sum_components (hz : 0 < z.im) (x : E) :
    ∑ p ∈ grades H, component H p z x = x :=
  (finite_grading H).choose_spec z hz x

/-- The endomorphism acting by `c p` on the piece of index `p` in the upper half-plane. -/
def diagonal (c : ℤ → ℂ) (z : ℂ) : E →L[ℂ] E :=
  ∑ p ∈ grades H, c p • component H p z

/-- The action of the diagonal endomorphism on a single Hodge piece in the upper half-plane,
including indices outside the chosen finite set. -/
theorem diagonal_action (hz : 0 < z.im) (hx : x ∈ piece H p z) (c : ℤ → ℂ) :
    diagonal H c z x = c p • x := by
  calc
    _ = ∑ q ∈ grades H, c p • component H q z x := by
      rw [diagonal, sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : q = p
      · subst q
        rfl
      simp [component_other H hz hx h]
    _ = c p • x := by rw [← Finset.smul_sum, sum_components H hz]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
