/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Representation of monotone normalized sublinear functionals

Let `E` be a real vector space with a preorder compatible with addition and a distinguished
element `one`, and `p : E → ℝ` a monotone sublinear functional with `p (c • one) = c`. Then `p` is
the pointwise maximum of a nonempty set `Q` of monotone linear functionals with `f (c • one) = c`
(the representation theorem for sublinear expectations; via Hahn–Banach).

## Main declarations

* `exists_linearMap_set_eq_max_of_sublinear_monotone`
-/

@[expose] public section

open Set

/-- A monotone sublinear `p : E → ℝ` with `p (c • one) = c` is the pointwise maximum of a nonempty
set of monotone linear functionals `f` with `f (c • one) = c`. Here `E` carries any preorder
compatible with addition, and positive homogeneity `p (c • x) = c * p x` is assumed only for
`c > 0`; an ordered real vector space with homogeneity for `c ≥ 0` is the special case. -/
theorem exists_linearMap_set_eq_max_of_sublinear_monotone
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Preorder E] [AddLeftMono E]
    (p : E → ℝ)
    (hadd : ∀ x y, p (x + y) ≤ p x + p y)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ x, p (c • x) = c * p x)
    (hmono : Monotone p)
    (one : E)
    (hone : ∀ c : ℝ, p (c • one) = c) :
    ∃ Q : Set (E →ₗ[ℝ] ℝ),
      Q.Nonempty ∧
      (∀ f ∈ Q, Monotone f ∧ ∀ c : ℝ, f (c • one) = c) ∧
      ∀ x, (∀ f ∈ Q, f x ≤ p x) ∧ ∃ f ∈ Q, f x = p x := by
  have hp0 : p 0 = 0 := by simpa using hone 0
  have support : ∀ x : E, ∃ f : E →ₗ[ℝ] ℝ, (∀ y, f y ≤ p y) ∧ f x = p x := by
    intro x
    by_cases hx : x = 0
    · subst x
      let f0 : E →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
      obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear f0 p
        (fun c hc y => hsmul c hc y) hadd (by
          intro y
          have hy : (y : E) = 0 := y.property
          rw [hy, hp0]
          simp [f0])
      exact ⟨g, hg, by simp [hp0]⟩
    · let e : ℝ ≃ₗ[ℝ] (ℝ ∙ x) := LinearEquiv.toSpanNonzeroSingleton ℝ E x hx
      let m : ℝ →ₗ[ℝ] ℝ := LinearMap.toSpanSingleton ℝ ℝ (p x)
      let fs : (ℝ ∙ x) →ₗ[ℝ] ℝ := LinearMap.comp m e.symm.toLinearMap
      let fp : E →ₗ.[ℝ] ℝ := ⟨ℝ ∙ x, fs⟩
      have hscalar : ∀ c : ℝ, c * p x ≤ p (c • x) := by
        intro c
        by_cases hc : 0 < c
        · rw [hsmul c hc]
        · rcases (not_lt.mp hc).eq_or_lt with rfl | hc'
          · simp [hp0]
          have hsum : 0 ≤ p x + p (-x) := by
            have h := hadd x (-x)
            rw [add_neg_cancel, hp0] at h
            exact h
          have hprod : c * (p x + p (-x)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc'.le hsum
          calc
            c * p x ≤ -c * p (-x) := by nlinarith
            _ = p ((-c) • (-x)) := (hsmul (-c) (neg_pos.mpr hc') (-x)).symm
            _ = p (c • x) := by rw [neg_smul, smul_neg, neg_neg]
      have hfp : ∀ y : fp.domain, fp y ≤ p y := by
        intro y
        let c : ℝ := e.symm y
        have hy : y = e c := (e.apply_symm_apply y).symm
        rw [hy]
        change (e.symm (e c)) * p x ≤ p (c • x)
        rw [e.symm_apply_apply]
        exact hscalar c
      obtain ⟨g, hg, hdom⟩ := exists_extension_of_le_sublinear fp p
        (fun c hc y => hsmul c hc y) hadd hfp
      refine ⟨g, hdom, ?_⟩
      have hge := hg (e 1)
      change g x = p x
      have hcoord : (LinearEquiv.toSpanNonzeroSingleton ℝ E x hx).symm
          (⟨x, Submodule.mem_span_singleton_self x⟩ : ℝ ∙ x) = 1 :=
        LinearEquiv.coord_self ℝ E x hx
      convert hge using 1
      · simp [e, fp, fs, m]
      · simp [e, fp, fs, m, hcoord]
  let Q : Set (E →ₗ[ℝ] ℝ) := {f | ∀ y, f y ≤ p y}
  have hQ : ∀ x : E, ∃ f ∈ Q, f x = p x := by
    intro x
    obtain ⟨f, hf, hfx⟩ := support x
    exact ⟨f, hf, hfx⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, -⟩ := hQ 0
    exact ⟨f, hf⟩
  · intro f hf
    constructor
    · intro a b hab
      have hfab := hf (a - b)
      have hpab : p (a - b) ≤ p 0 := hmono (sub_nonpos.mpr hab)
      rw [f.map_sub] at hfab
      rw [hp0] at hpab
      linarith
    · intro c
      have hu := hf (c • one)
      have hl := hf (-(c • one))
      have hpneg : p (-(c • one)) = -c := by
        rw [← neg_smul, hone]
      rw [hone] at hu
      rw [f.map_neg, hpneg] at hl
      exact le_antisymm hu (neg_le_neg_iff.mp hl)
  · intro x
    exact ⟨fun f hf => hf x, hQ x⟩
