/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.NormalForm.Planar

/-!
# Curves in height normal form are isotopic to the standard circle

For a curve in height normal form there are at most two points at a height `-cos θ`, namely `ρ θ`
and `ρ (-θ)`; they coincide at the lowest and the highest point, where `sin θ = 0`. Removing the
even part of the horizontal component, turning the odd part `sin θ · W θ` to a fixed direction, and
moving the resulting circle to the standard one keeps every stage embedded.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

open NormalForm

/-- **Height normal form to the standard circle.** A curve in height normal form is isotopic,
through closed curves of class $C^1$, to the standard circle $t \mapsto (\cos t, \sin t, 0)$. -/
theorem IsHeightNormalForm.c1Isotopic_standardCircle {ρ : ℝ → Space} {e : Space}
    (h : IsHeightNormalForm ρ e) : C1Isotopic ρ standardCircle := by
  have he := h.norm_eq_one
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hρd : Differentiable ℝ ρ := h.contDiff.differentiable (by norm_num)
  -- The horizontal part `Hz`, its even part `E` and its odd part `O`.
  set Hz : ℝ → Space := fun t => ρ t + Real.cos t • e
  set E : ℝ → Space := fun t => (1 / 2 : ℝ) • (Hz t + Hz (-t))
  set O : ℝ → Space := fun t => Hz t - E t
  have hHzC : ContDiff ℝ 2 Hz := h.contDiff.add (Real.contDiff_cos.smul contDiff_const)
  have hEC : ContDiff ℝ 2 E := (hHzC.add (hHzC.comp contDiff_neg)).const_smul (1 / 2 : ℝ)
  have hOC : ContDiff ℝ 2 O := hHzC.sub hEC
  have hHzd : Differentiable ℝ Hz := hHzC.differentiable (by norm_num)
  have hEd : Differentiable ℝ E := hEC.differentiable (by norm_num)
  have hHzo : ∀ t, inner ℝ e (Hz t) = 0 := by
    intro t
    have := h.height_eq t
    simp only [height] at this
    simp only [Hz, inner_add_right, inner_smul_right, hee, this]
    ring
  have hEo : ∀ t, inner ℝ e (E t) = 0 := fun t => by
    simp [E, inner_smul_right, inner_add_right, hHzo]
  have hOo : ∀ t, inner ℝ e (O t) = 0 := fun t => by
    simp [O, inner_sub_right, hHzo, hEo]
  have hHzper : Function.Periodic Hz period := fun t => by
    simp only [Hz]
    rw [h.periodic t, show period = 2 * π from rfl, Real.cos_add_two_pi]
  have hEper : Function.Periodic E period := fun t => by
    simp only [E, hHzper t, neg_add, ← sub_eq_add_neg, hHzper.sub_eq]
  have hOper : Function.Periodic O period := fun t => by simp only [O, hHzper t, hEper t]
  have hEeven : ∀ t, E (-t) = E t := fun t => by simp only [E, neg_neg, add_comm]
  have hOodd : ∀ t, O (-t) = -O t := fun t => by
    simp only [O, E, neg_neg]
    module
  have hHzne : ∀ t, Real.sin t ≠ 0 → Hz t ≠ Hz (-t) := by
    intro t ht hEq
    have hρ : ρ t = ρ (-t) := by
      simp only [Hz, Real.cos_neg] at hEq
      exact add_right_cancel hEq
    obtain ⟨k, hk⟩ := exists_int_of_injOn h.periodic h.injOn hρ
    apply ht
    have : t = ((-k : ℤ) : ℝ) * π := by
      simp only [period] at hk
      push_cast
      linarith
    rw [this]
    exact Real.sin_int_mul_pi _
  have hOne : ∀ t, Real.sin t ≠ 0 → O t ≠ 0 := by
    intro t ht h0
    apply hHzne t ht
    have : O t = (1 / 2 : ℝ) • (Hz t - Hz (-t)) := by
      simp only [O, E]
      module
    rw [this] at h0
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (by norm_num))
  have hdHz : ∀ t, Real.sin t = 0 → deriv Hz t = deriv ρ t := by
    intro t ht
    have : deriv Hz t = deriv ρ t + (-Real.sin t) • e :=
      ((hρd t).hasDerivAt.add ((Real.hasDerivAt_cos t).smul_const e)).deriv
    rw [this, ht]
    simp
  have hdE : ∀ t, Real.sin t = 0 → deriv E t = 0 := fun t ht =>
    deriv_eq_zero_of_even_of_periodic hEeven hEper ht
  have hdO : ∀ t, Real.sin t = 0 → deriv O t = deriv ρ t := by
    intro t ht
    have : deriv O t = deriv Hz t - deriv E t := deriv_sub (hHzd t) (hEd t)
    rw [this, hdE t ht, hdHz t ht, sub_zero]
  -- Stage 1: remove the even part of the horizontal component.
  have h₁ : C1Isotopic ρ (fun t => Real.cos t • (-e) + O t) := by
    refine c1Isotopic_of_cos_smul_add (a := fun _ => -e) (g := fun t s => Hz t - s • E t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
        (((hHzC.of_le (by norm_num)).comp contDiff_fst).sub
          (contDiff_snd.smul ((hEC.of_le (by norm_num)).comp contDiff_fst)))
    · intro s _
      rw [neg_ne_zero, ← norm_ne_zero_iff, he]
      norm_num
    · intro s _ t
      simp [inner_sub_right, inner_smul_right, hHzo, hEo]
    · intro s _ t
      simp only [hHzper t, hEper t]
    · intro s _ t ht hEq
      apply hHzne t ht
      simp only [hEeven] at hEq
      exact sub_left_inj.1 hEq
    · intro s _ t ht
      have : deriv (fun t => Hz t - s • E t) t = deriv Hz t - s • deriv E t :=
        ((hHzd t).hasDerivAt.sub ((hEd t).hasDerivAt.const_smul s)).deriv
      rw [this, hdE t ht, smul_zero, sub_zero, hdHz t ht]
      exact h.regular t
    · intro t
      simp only [Hz, zero_smul, sub_zero, smul_neg]
      abel
    · intro t
      simp only [O, one_smul]
  -- Stage 3: the circle `cos t • (-e) + sin t • f₁` and the standard circle.
  obtain ⟨f₁, hf₁, hef₁, h₃⟩ := exists_c1Isotopic_standardCircle he
  -- Stage 2: turn the odd part into `sin t • f₁`.
  obtain ⟨f₂, hf₂, h12, he2, hspan⟩ := exists_orthonormal_completion he hf₁ hef₁
  have h₂ := c1Isotopic_circle_of_odd he hf₁ hf₂ h12 hef₁ he2 hspan hOC hOo hOodd hOper hOne
    (fun t ht => by rw [hdO t ht]; exact h.regular t)
  exact (h₁.trans h₂).trans h₃

end MathlibExt.Geometry.FaryMilnor
