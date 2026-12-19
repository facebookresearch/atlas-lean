/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RestrictionFibration
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Order.ProjIcc

/-! # Tests for lifting through restriction of compact-open mapping spaces -/

open Set Topology ContinuousMap ContinuousMap.Restriction
open scoped unitInterval
noncomputable section
namespace MathlibExtTest.RestrictionFibration

-- The bottom of the rational cylinder. Both X and A fall outside the locally compact
-- Hausdorff exponential law. Slide diagonally until reaching the bottom or the time-zero face.
private abbrev X := ℚ × I
private abbrev A : Set X := Prod.snd ⁻¹' {0}
private def atBottom (q : ℚ) : A := ⟨(q, 0), rfl⟩
private theorem bottom_hep : A.HasHomotopyExtensionProperty.{0, 0} := by
  intro T _ f h e
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  let F (p : I × X) := f (p.2.1, clamp ((p.2.2 : ℝ) - p.1))
  let G (p : I × X) := h (clamp ((p.1 : ℝ) - p.2.2), atBottom p.2.1)
  have cF : Continuous F := f.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_projIcc.comp (by fun_prop)))
  have ca : Continuous atBottom := (continuous_id.prodMk continuous_const).subtype_mk _
  have cG : Continuous G := h.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
    (ca.comp (continuous_fst.comp continuous_snd)))
  let H : C(I × X, T) := ⟨fun p ↦ if p.1 ≤ p.2.2 then F p else G p,
    cF.if_le cG continuous_fst (continuous_snd.comp continuous_snd) (by
      rintro ⟨t, q, r⟩ eq; change t = r at eq; subst t; simpa [F, G, clamp, atBottom] using
        (e (atBottom q)).symm)⟩
  refine ⟨H, ?_, ?_⟩
  · rintro ⟨q, r⟩; simp [H, F, clamp, show (0 : I) ≤ r from r.2.1, projIcc_val]
  · rintro t ⟨⟨q, r⟩, hr⟩; change r = 0 at hr; subst r
    by_cases ht : t = 0
    · subst t; simpa [H, F, clamp, atBottom] using (e (atBottom q)).symm
    · have ht' : ¬ t ≤ 0 := not_le_of_gt (lt_of_le_of_ne t.2.1 (Ne.symm ht))
      simp [H, G, clamp, ht', projIcc_val, atBottom]

-- Lift a whole varying family; agreement at time zero is required on every rational point
-- at every cylinder height. During the lift the bottom track has prescribed slope one.
example : ∃ L : C(I × ℝ, C(X, ℝ)),
    (∀ w q s, L (0, w) (q, s) = w * q) ∧ ∀ t w q, L (t, w) (q, 0) = w * q + t := by
  let f : C(ℝ, C(X, ℝ)) := (⟨fun (z : ℝ × X) ↦ z.1 * (z.2.1 : ℝ), by fun_prop⟩ : C(_, ℝ)).curry
  let h : C(I × ℝ, C(A, ℝ)) := (⟨fun (z : (I × ℝ) × A) ↦ z.1.2 * (z.2.val.1 : ℝ) + z.1.1,
    by fun_prop⟩ : C(_, ℝ)).curry
  obtain ⟨L, h₀, hL⟩ := exists_lift A bottom_hep f h (fun w ↦ ContinuousMap.ext fun a ↦ by
    change w * (a.val.1 : ℝ) + 0 = _; exact add_zero _)
  exact ⟨L, fun w q s ↦ DFunLike.congr_fun (h₀ w) (q, s), fun t w q ↦
    DFunLike.congr_fun (hL t w) (atBottom q)⟩

-- On the punctured line the path t/x starts at a restriction but ends at a map that
-- does not extend. Thus even path lifting can fail with no cofibration hypothesis.
private abbrev P : Set ℝ := {0}ᶜ
private def polePath : C(I, C(P, ℝ)) :=
  (⟨fun z : I × P ↦ (z.1 : ℝ) / z.2.val,
    (continuous_subtype_val.comp continuous_fst).div (continuous_subtype_val.comp continuous_snd)
      (fun z ↦ z.2.2)⟩ : C(_, ℝ)).curry
private theorem pole_obstruction : polePath 0 ∈ range (res P) ∧ polePath 1 ∉ range (res P) ∧
    Joined (polePath 0) (polePath 1) := by
  refine ⟨⟨.const _ 0, ContinuousMap.ext fun x ↦ (zero_div x.val).symm⟩, ?_, ⟨⟨polePath, rfl, rfl⟩⟩⟩
  rintro ⟨F, he⟩
  have eq : EqOn (fun x ↦ F x * x) (fun _ ↦ (1 : ℝ)) P := by
    intro x hx; have v := DFunLike.congr_fun he ⟨x, hx⟩
    change F x = 1 / x at v; change F x * x = 1; rw [v, div_mul_cancel₀ _ (show x ≠ 0 from hx)]
  have h := eq.closure (F.continuous.mul continuous_id) continuous_const
    (dense_compl_singleton (0 : ℝ) (0 : ℝ))
  simp at h

example : ¬ P.HasHomotopyExtensionProperty.{0, 0} := by
  intro hep
  obtain ⟨h₀, h₁, p⟩ := pole_obstruction
  exact h₁ ((mem_range_iff_of_joined P hep p).mp h₀)

private abbrev Ends : Set I := {0, 1}
private def splitEnds : C(Ends, Bool) := by
  classical
  have : DiscreteTopology Ends := isDiscrete_iff_discreteTopology.mp
    ((finite_singleton (1 : I)).insert 0).isDiscrete
  exact ⟨fun a ↦ decide (a.val = 1), continuous_of_discreteTopology⟩

-- The restriction to the two ends is not onto: no map of the connected interval
-- to Bool assigns different values to those ends. Nevertheless every Bool-valued
-- homotopy of restrictions lifts, for every parameter space.
example : (∀ (W : Type) [TopologicalSpace W] (f : C(W, C(I, Bool)))
    (h : C(I × W, C(Ends, Bool))), (∀ w, h (0, w) = (f w).restrict Ends) →
    ∃ L : C(I × W, C(I, Bool)), (∀ w, L (0, w) = f w) ∧
      ∀ t w, (L (t, w)).restrict Ends = h (t, w)) ∧
    splitEnds ∉ range (res (Y := Bool) Ends) := by
  constructor
  · intro W _ f h e
    refine ⟨f.comp ContinuousMap.snd, fun _ ↦ rfl, fun t w ↦ ?_⟩
    change (f w).restrict Ends = h (t, w)
    rw [← e w]; ext a
    let g : C(I, Bool) := ⟨fun s ↦ h (s, w) a, (continuous_eval_const a).comp
      (h.continuous.comp (continuous_id.prodMk continuous_const))⟩
    exact TotallyDisconnectedSpace.eq_of_continuous g g.continuous 0 t
  · rintro ⟨g, e⟩
    have e₀ := DFunLike.congr_fun e (⟨0, by simp [Ends]⟩ : Ends)
    have e₁ := DFunLike.congr_fun e (⟨1, by simp [Ends]⟩ : Ends)
    have eq := TotallyDisconnectedSpace.eq_of_continuous g g.continuous 0 1
    change g 0 = _ at e₀; change g 1 = _ at e₁
    rw [e₀, e₁] at eq; simp [splitEnds] at eq

end MathlibExtTest.RestrictionFibration
