/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modular dilation rigidity

An integral period and a dilation symmetry give periods tending to zero. The identity
principle forces a holomorphic function with those periods to be constant. A lower
unipotent element of the level group then excludes a nonzero constant in positive weight.

## References

* A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 15, Lemma 15.2, p. 2,
  <https://math.mit.edu/classes/18.786/2024/LectureNotes15.pdf>.
-/

namespace ModularForm

open Filter UpperHalfPlane Matrix CongruenceSubgroup ModularFormClass
open scoped Topology MatrixGroups

private lemma constant_of_dilation (F : ℂ → ℂ) (h : ℝ) (hh : 1 < h) (c : ℂ)
    (hol : DifferentiableOn ℂ F {z : ℂ | 0<z.im})
    (per : ∀ z : ℂ, 0<z.im → F (z+1)=F z) (dil : ∀ z : ℂ, 0<z.im → F (z/h)=c*F z) :
    ∀ z : ℂ, 0<z.im → F z = F Complex.I := by
  let U := {z : ℂ | 0<z.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hn : 0<h := by linarith
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have P (n : ℕ) (z : ℂ) (hz : 0<z.im) : F (z+((h⁻¹^n:ℝ):ℂ))=F z := by
    induction n generalizing z with
    | zero => simpa using per z hz
    | succ n ih =>
      have h1 : 0 < ((h:ℂ)*z).im := by simpa using mul_pos hn hz
      have h2 : 0 < ((h:ℂ)*z+(h⁻¹^n:ℝ)).im := by
        simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using h1
      have he : ((h:ℂ)*z+(h⁻¹^n:ℝ))/h = z+(h⁻¹^(n+1):ℝ) := by
        push_cast; rw [pow_succ]; field_simp
      rw [← he,dil _ h2,ih _ h1,← dil _ h1,mul_comm (h:ℂ) z,mul_div_cancel_right₀ _ hc]
  let v (n : ℕ) := Complex.I + ((h⁻¹^n:ℝ):ℂ)
  have lim : Tendsto v atTop (𝓝 Complex.I) := by
    simpa [v] using tendsto_const_nhds (x := Complex.I) |>.add
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hn.le) (inv_lt_one_of_one_lt₀ hh)))
  have on : ∀ n, v n ∈ ({z : ℂ | F z = F Complex.I} \ {Complex.I}) := by
    intro n; refine ⟨P n _ (by simp),?_⟩; change v n ≠ Complex.I
    dsimp [v]; simpa using pow_ne_zero n (inv_ne_zero hn.ne')
  exact (hol.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
    (convex_halfSpace_im_gt (r := 0)).isPreconnected (by simp)
    (mem_closure_of_tendsto lim (Eventually.of_forall on))

/-- **A modular form of positive weight cannot be proportional to its dilation.**
Let $f$ be a holomorphic modular form of positive integral weight $k$ and level $\Gamma_0(N)$
with Dirichlet character $\chi$, where $N>0$. If $f(z/h)=c\,f(z)$ identically in the upper
half-plane for an integer $h>1$ and a complex constant $c$, then $f=0$.

Source: A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 15, Lemma 15.2, p. 2,
<https://math.mit.edu/classes/18.786/2024/LectureNotes15.pdf>. The source assumes $h$ prime to
$N$ and $c\ne0$; dropping both is derived here. -/
public theorem eq_zero_of_proportional_dilation {N k h : ℕ} [NeZero N] (hk : 0 < k) (hh : 1 < h)
    {χ : DirichletCharacter ℂ N} (f : ModularForm (Gamma1 N) (k : ℤ)) (hχ : f.HasNebentypus χ)
    {c : ℂ} (H : ∀ τ : ℍ, f (ofComplex ((τ:ℂ)/h)) = c*f τ) : f=0 := by
  let F := fun z : ℂ ↦ f (ofComplex z)
  have hpos : ∀ z : ℂ, 0<z.im → F (z+1)=F z := by
    intro z hz; let τ : ℍ := ⟨z,hz⟩
    have he := hχ ModularGroup.T (by simp [Gamma0_mem,ModularGroup.coe_T]) τ
    have ht : ofComplex (z+1) = ModularGroup.T • τ := by
      apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_T_smul]
      simp [ofComplex_apply_of_im_pos,τ,hz,add_comm]
    simpa [F,ht,ofComplex_apply_of_im_pos hz,ModularGroup.coe_T,τ] using he
  have hol := (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
  have C := constant_of_dilation F h (by exact_mod_cast hh) c hol hpos (fun z hz ↦ by
    simpa [F,ofComplex_apply_of_im_pos hz] using H ⟨z,hz⟩)
  let τ := UpperHalfPlane.I; let v := f τ
  have cv (z : ℍ) : f z = v := by
    change f z = f UpperHalfPlane.I
    simpa only [F,ofComplex_apply,show ofComplex Complex.I = UpperHalfPlane.I from
      ofComplex_apply UpperHalfPlane.I] using C z z.im_pos
  let γ : SL(2,ℤ) := .mk !![1,0;(N:ℤ),1] (by simp [det_fin_two])
  have he := hχ γ (by simp [γ,Gamma0_mem]) τ
  have h : v = ((N:ℂ)*Complex.I+1)^k*v := by simpa [γ,τ,cv] using he
  have hv : v = 0 := by
    by_contra hn
    have eq : ((N:ℂ)*Complex.I+1)^k = 1 := mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)
    have hnorm := congrArg Complex.normSq eq
    have hn' : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hsq : Complex.normSq ((N:ℂ)*Complex.I+1) = (N:ℝ)^2+1 := by
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
    rw [map_pow,hsq,map_one] at hnorm
    exact (ne_of_gt (one_lt_pow₀ (by nlinarith [sq_pos_of_pos hn']) hk.ne')) hnorm
  ext z; exact (cv z).trans hv

end ModularForm
