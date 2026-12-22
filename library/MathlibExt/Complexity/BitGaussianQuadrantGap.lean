/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SheppardArcsine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real MeasureTheory ProbabilityTheory Set Matrix
open MathlibExt.Probability.Distributions.SheppardArcsine

/-- **A balanced one-bit dictator beats its Gaussian quadrant benchmark.**
Take a fair bit and a second bit of correlation $r$. The chance that both are true is
$(1+r)/4$. For every $0<r<1$ this exceeds the mass of the positive quadrant for a centered
Gaussian pair of unit variances and the same correlation. The excess equals
$r/4-\arcsin(r)/(2\pi)$ and is largest at the unique correlation $\sqrt{1-4/\pi^2}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.30(a), p. 377, which asks for a dictator counterexample to a
one-bit two-function Borell inequality, and Exercise 11.19(b), p. 374, which asks to verify the
balanced Gaussian quadrant formula. The exact gap and its maximizing interior correlation are
computed here. -/
theorem bit_gaussian_quadrant_gap :
    let bits := fun r : ℝ => ∑ z : Bool × Bool, (if z.1=z.2 then (1+r)/4 else (1-r)/4)*
      (if z.1 && z.2 then 1 else 0)
    let gauss := fun r : ℝ => (multivariateGaussian 0 (Matrix.of (fun i j : Fin 2 =>
      if i=j then (1:ℝ) else r))).real {x | 0 < x 0 ∧ 0 < x 1}
    let peak := sqrt (1-4/π^2)
    (∀ r ∈ Ioo (0:ℝ) 1, bits r - gauss r = r/4-arcsin r/(2*π) ∧ gauss r < bits r) ∧
      peak ∈ Ioo (0:ℝ) 1 ∧ ∀ r ∈ Ioo (0:ℝ) 1, r ≠ peak → bits r-gauss r < bits peak-gauss peak := by
  intro B G z; let gap x := x/4-arcsin x/(2*π)
  have val {r : ℝ} (h : r∈Ioo (0:ℝ) 1) : B r-G r=gap r := by
    have g := sheppard_quadrant_probability_arcsine r ⟨by linarith [h.1],h.2⟩
    dsimp only [G]; rw [g]; simp [B,gap,Fintype.sum_prod_type]; ring
  have pp := pi_pos; have pp3 := pi_gt_three
  have zp : 0<1-4/π^2 := by rw [sub_pos,div_lt_one (sq_pos_of_pos pp)]; nlinarith
  have zz : z^2=1-4/π^2 := sq_sqrt zp.le
  have zi : z∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr zp,by
    have h : 0<4/π^2 := by positivity
    nlinarith [sqrt_nonneg (1-4/π^2)]⟩
  have form {x : ℝ} (h : x∈Ioo (0:ℝ) 1) : deriv gap x=1/4-(sqrt (1-x^2))⁻¹/(2*π) := by
    have d := ((hasDerivAt_id x).div_const 4).sub
      ((hasDerivAt_arcsin (by linarith [h.1] : x≠ -1) h.2.ne).div_const (2*π))
    simpa [gap,Pi.sub_def] using d.deriv
  have sign {x : ℝ} (h : x∈Ioo (0:ℝ) 1) : (0<deriv gap x ↔ x<z) ∧ (deriv gap x<0 ↔ z<x) := by
    rw [form h]; let s := sqrt (1-x^2)
    have xx := mul_pos (sub_pos.mpr h.2) (by linarith [h.1] : 0 < 1 + x)
    have sp : 0 < s := sqrt_pos.mpr (by nlinarith only [xx])
    have ss : s^2=1-x^2 := sq_sqrt (by dsimp [s] at sp; exact (sqrt_pos.mp sp).le)
    have pivot : (2/π:ℝ)^2=1-z^2 := by rw [zz,div_pow]; ring
    have lo : 2/π<s ↔ x<z := by
      rw [← sq_lt_sq₀ (by positivity) sp.le,pivot,ss,sub_lt_sub_iff_left,
        sq_lt_sq₀ h.1.le zi.1.le]
    have hi : s<2/π ↔ z<x := by
      rw [← sq_lt_sq₀ sp.le (by positivity),pivot,ss,sub_lt_sub_iff_left,
        sq_lt_sq₀ zi.1.le h.1.le]
    change (0<1/4-s⁻¹/(2*π) ↔ _) ∧ (1/4-s⁻¹/(2*π)<0 ↔ _)
    rw [← lo, ← hi]; constructor <;> constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  refine ⟨?_,zi,?_⟩
  · intro r hr; refine ⟨val hr,?_⟩
    have a := mul_lt_sin (arcsin_pos.mpr hr.1) (arcsin_lt_pi_div_two.mpr hr.2)
    rw [sin_arcsin (by linarith [hr.1]) hr.2.le] at a; have eq := val hr; dsimp only [gap] at eq
    field_simp at eq a; nlinarith
  · intro r hr ne; rw [val hr,val zi]; have cont : Continuous gap := by dsimp [gap]; fun_prop
    rcases lt_or_gt_of_ne ne with l|l
    · apply strictMonoOn_of_deriv_pos (convex_Icc r z) cont.continuousOn (fun x hx => ?_)
        (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l
      rw [interior_Icc] at hx; exact (sign ⟨hr.1.trans hx.1,hx.2.trans zi.2⟩).1.mpr hx.2
    · apply strictAntiOn_of_deriv_neg (convex_Icc z r) cont.continuousOn (fun x hx => ?_)
        (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l
      rw [interior_Icc] at hx; exact (sign ⟨zi.1.trans hx.1,hx.2.trans hr.2⟩).2.mpr hx.1

end MathlibExt.Complexity
