/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnalyticCombinatorics.RealDirectionOfLogGradient
import Mathlib.Tactic.NormNum

open MvPolynomial

namespace MathlibExt.Combinatorics.AnalyticCombinatorics.RealDirectionOfLogGradient.Tests

/-- For `H(x, y) = x + y - 2` at `w = (1, 1)`, the logarithmic gradient `(1, 1)` is expressed as
`γ * v` with `γ ≠ 0`, `γ.im = 0`, and `v 0 = v 1 ≠ 0`. -/
example :
    ∃ γ : ℂ, γ ≠ 0 ∧ γ.im = 0 ∧ ∃ v : Fin 2 → ℝ, v 0 = v 1 ∧ v 0 ≠ 0 ∧
      ∀ j : Fin 2, (1 : ℂ) = γ * (v j : ℂ) := by
  let H : MvPolynomial (Fin 2) ℝ := X 0 + X 1 - C 2
  let w : Fin 2 → ℂ := fun _ => 1
  have hF : (H.map (algebraMap ℝ ℂ)) = X 0 + X 1 - C 2 := by
    simp [H]
  have hp0 : eval w (pderiv (0 : Fin 2) (H.map (algebraMap ℝ ℂ))) = 1 := by
    simp [hF, pderiv_X]
  have hp1 : eval w (pderiv (1 : Fin 2) (H.map (algebraMap ℝ ℂ))) = 1 := by
    simp [hF, pderiv_X]
  have hg : ∀ j : Fin 2, eval w (pderiv j (H.map (algebraMap ℝ ℂ))) = 1 := by
    intro j; fin_cases j <;> assumption
  have hg_ne : (fun j => eval w (pderiv j (H.map (algebraMap ℝ ℂ)))) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [hp0] at this
  have hspan :
      Submodule.span ℝ
        ((tangentSpacePoly (H.map (algebraMap ℝ ℂ)) w : Set (Fin 2 → ℂ)) ∪
          Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) =>
            Complex.I * (t j : ℂ) * w j) ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : Fin 2 => (1 : ℂ)) ∈
        Submodule.span ℝ
          ((tangentSpacePoly (H.map (algebraMap ℝ ℂ)) w : Set (Fin 2 → ℂ)) ∪
            Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) => Complex.I * (t j : ℂ) * w j) := by
      rw [htop]; trivial
    have hker : ∀ u ∈ Submodule.span ℝ
          ((tangentSpacePoly (H.map (algebraMap ℝ ℂ)) w : Set (Fin 2 → ℂ)) ∪
            Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) => Complex.I * (t j : ℂ) * w j),
        (u 0 + u 1).re = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro u (huK | ⟨t, rfl⟩)
        · change u ∈ tangentSpacePoly _ _ at huK
          rw [mem_tangentSpacePoly] at huK
          simp [totalDerivativeAt, Fin.sum_univ_two, hp0, hp1] at huK
          simp [huK]
        · simp [w]
      · simp
      · intro x y _ _ hx hy
        simp [show (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1) by ring, hx, hy]
      · intro r x _ hx
        simp only [Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [← mul_add]
        have hx' : (x 0).re + (x 1).re = 0 := by simpa using hx
        rw [hx', mul_zero]
    have hbad := hker _ hmem
    norm_num at hbad
  obtain ⟨γ, hγ, v, hv⟩ :=
    exists_real_direction_of_log_gradient 2 (by norm_num) H w
      (fun _ => one_ne_zero) (by simp [hF, w]; norm_num) hg_ne hspan
  have h0 : (1 : ℂ) = γ * (v 0 : ℂ) := by simpa [w, hp0] using hv 0
  have h1 : (1 : ℂ) = γ * (v 1 : ℂ) := by simpa [w, hp1] using hv 1
  have hv_eq : v 0 = v 1 := by
    have : (v 0 : ℂ) = (v 1 : ℂ) := mul_left_cancel₀ hγ (h0.symm.trans h1)
    exact_mod_cast this
  have hv0_ne : v 0 ≠ 0 := by
    intro hz
    simp [hz] at h0
  have hγ_im : γ.im = 0 := by
    have h := congr_arg Complex.im h0
    simp [Complex.mul_im] at h
    exact h.resolve_right hv0_ne
  exact ⟨γ, hγ, hγ_im, v, hv_eq, hv0_ne, fun j => by simpa [w, hg j] using hv j⟩

/-- For `H(x, y) = x - y` at the complex point `w = (i, i)`, the logarithmic gradient `(i, -i)` is
expressed as `γ * v` with `γ ≠ 0`, `γ.re = 0`, `v 0 = -v 1`, and `v 0 ≠ 0`. -/
example :
    ∃ γ : ℂ, γ ≠ 0 ∧ γ.re = 0 ∧ ∃ v : Fin 2 → ℝ, v 0 = -v 1 ∧ v 0 ≠ 0 ∧
      Complex.I = γ * (v 0 : ℂ) ∧ -Complex.I = γ * (v 1 : ℂ) := by
  let H : MvPolynomial (Fin 2) ℝ := X 0 - X 1
  let w : Fin 2 → ℂ := fun _ => Complex.I
  have hF : (H.map (algebraMap ℝ ℂ)) = X 0 - X 1 := by
    simp [H]
  have hp0 : eval w (pderiv (0 : Fin 2) (H.map (algebraMap ℝ ℂ))) = 1 := by
    simp [hF, pderiv_X]
  have hp1 : eval w (pderiv (1 : Fin 2) (H.map (algebraMap ℝ ℂ))) = -1 := by
    simp [hF, pderiv_X]
  have hg_ne : (fun j => eval w (pderiv j (H.map (algebraMap ℝ ℂ)))) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [hp0] at this
  have hspan :
      Submodule.span ℝ
        ((tangentSpacePoly (H.map (algebraMap ℝ ℂ)) w : Set (Fin 2 → ℂ)) ∪
          Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) =>
            Complex.I * (t j : ℂ) * w j) ≠ ⊤ := by
    intro htop
    have hmem : (fun j : Fin 2 => if j = 0 then Complex.I else 0) ∈
        Submodule.span ℝ
          ((tangentSpacePoly (H.map (algebraMap ℝ ℂ)) w : Set (Fin 2 → ℂ)) ∪
            Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) => Complex.I * (t j : ℂ) * w j) := by
      rw [htop]; trivial
    have hker : ∀ u ∈ Submodule.span ℝ
          ((tangentSpacePoly (H.map (algebraMap ℝ ℂ)) w : Set (Fin 2 → ℂ)) ∪
            Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) => Complex.I * (t j : ℂ) * w j),
        (u 0 - u 1).im = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro u (huK | ⟨t, rfl⟩)
        · change u ∈ tangentSpacePoly _ _ at huK
          rw [mem_tangentSpacePoly] at huK
          simp [totalDerivativeAt, Fin.sum_univ_two, hp0, hp1] at huK
          simp [sub_eq_add_neg, huK]
        · simp [w, mul_assoc, Complex.mul_im]
      · simp
      · intro x y _ _ hx hy
        simp [show (x 0 + y 0) - (x 1 + y 1) = (x 0 - x 1) + (y 0 - y 1) by ring, hx, hy]
      · intro r x _ hx
        simp only [Pi.smul_apply, Complex.real_smul, Complex.sub_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [← mul_sub]
        have hx' : (x 0).im - (x 1).im = 0 := by simpa using hx
        rw [hx', mul_zero]
    have hbad := hker _ hmem
    norm_num at hbad
  obtain ⟨γ, hγ, v, hv⟩ :=
    exists_real_direction_of_log_gradient 2 (by norm_num) H w
      (fun _ => Complex.I_ne_zero) (by simp [hF, w]) hg_ne hspan
  have h0 : Complex.I = γ * (v 0 : ℂ) := by simpa [w, hp0] using hv 0
  have h1 : -Complex.I = γ * (v 1 : ℂ) := by simpa [w, hp1] using hv 1
  have hv_eq : v 0 = -v 1 := by
    have : γ * (v 0 : ℂ) = γ * (-(v 1 : ℂ)) := by
      calc γ * (v 0 : ℂ) = Complex.I := h0.symm
        _ = -(-Complex.I) := by simp
        _ = -(γ * (v 1 : ℂ)) := by rw [h1]
        _ = γ * (-(v 1 : ℂ)) := by ring
    have := mul_left_cancel₀ hγ this
    exact_mod_cast this
  have hv0_ne : v 0 ≠ 0 := by
    intro hz
    simp [hz, Complex.I_ne_zero] at h0
  have hγ_re : γ.re = 0 := by
    have h := congr_arg Complex.re h0
    simp [Complex.mul_re] at h
    exact h.resolve_right hv0_ne
  exact ⟨γ, hγ, hγ_re, v, hv_eq, hv0_ne, h0, h1⟩

end MathlibExt.Combinatorics.AnalyticCombinatorics.RealDirectionOfLogGradient.Tests
