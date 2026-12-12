/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Unoriented face contrasts and negative skew separate input-flip orbits.**
For independent fair signs $x,y,z$ consider scores exactly of the form
$ayz+bxz+cxy+dxyz$ with $d≠0$. Suppose the global third moment is negative.
For each named axis retain
only the absolute difference of the second moments on its two faces (divided by four).
Two scores have the same three readings and third moment precisely when independent
relabelings of the signs on the three axes carry one score to the other.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 3.20, p. 76, introduces Fourier coefficients after
restricting cube coordinates. The sign-relabeling classification from unoriented face contrasts
and negative skew is proved here. -/
theorem unoriented_face_skew_orbit (a b c d A B C D : ℝ) (skew : a * b * c < 0) (live : d ≠ 0) :
    let f := fun a b c d x y z : ℝ => a*y*z+b*x*z+c*x*y+d*x*y*z
    let E := fun h : ℝ → ℝ => (h 1+h (-1))/2
    let obs := fun a b c d => let g := f a b c d
      let x := fun u => E fun j => E fun k => (g u j k)^2
      let y := fun u => E fun i => E fun k => (g i u k)^2
      let z := fun u => E fun i => E fun j => (g i j u)^2
      ((x 1-x (-1))/4,(y 1-y (-1))/4,(z 1-z (-1))/4,
        E fun i => E fun j => E fun k => (g i j k)^3)
    let fold := fun (a b c d : ℝ) => let (x,y,z,t) := obs a b c d
      (|x|,|y|,|z|,t)
    fold A B C D=fold a b c d ↔ ∃ i j k : ℝ,i^2=1 ∧ j^2=1 ∧ k^2=1 ∧
      A=a*j*k ∧ B=b*i*k ∧ C=c*i*j ∧ D=d*i*j*k := by
  intro f E obs fold
  have eval a b c d : fold a b c d=(|a*d|,|b*d|,|c*d|,6*a*b*c) := by
    have v : obs a b c d=(a*d,b*d,c*d,6*a*b*c) := by
      dsimp only [obs,E,f]; simp only [Prod.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
    dsimp only [fold]; rw [v]
  rw [eval,eval]; simp only [Prod.mk.injEq,abs_mul]
  have na : a≠0 := by rintro rfl; simp at skew
  have nb : b≠0 := by rintro rfl; simp at skew
  have nc : c≠0 := by rintro rfl; simp at skew
  constructor
  · rintro ⟨e,f,g,h⟩
    have prod : A*B*C=a*b*c := by linear_combination h/6
    have absP := congrArg abs prod; simp only [abs_mul] at absP
    have triple := congrArg₂ (· * ·) (congrArg₂ (· * ·) e f) g
    have gain : |D|=|d| := by
      apply (show Odd 3 by decide).pow_injective
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr na) (abs_ne_zero.mpr nb))
        (abs_ne_zero.mpr nc)); linear_combination triple-|D|^3*absP
    rw [gain] at e f g
    have square {u v : ℝ} (h : |u|=|v|) (nv : v≠0) : (u/v)^2=1 := by
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nv)]; rw [←sq_abs u,←sq_abs v,h]
    have ea := square (mul_right_cancel₀ (abs_ne_zero.mpr live) e) na
    have eb := square (mul_right_cancel₀ (abs_ne_zero.mpr live) f) nb
    have ec := square (mul_right_cancel₀ (abs_ne_zero.mpr live) g) nc
    have ed := square gain live
    let x := A/a; let y := B/b; let z := C/c; let w := D/d
    change x^2=1 at ea; change y^2=1 at eb; change z^2=1 at ec; change w^2=1 at ed
    have xyz : x*y*z=1 := by dsimp [x,y,z]; field_simp; exact prod
    have X : A=a*x := by dsimp [x]; field_simp
    have Y : B=b*y := by dsimp [y]; field_simp
    have Z : C=c*z := by dsimp [z]; field_simp
    have W : D=d*w := by dsimp [w]; field_simp
    refine ⟨w*x,w*y,w*z,by rw [mul_pow,ed,ea,one_mul],by rw [mul_pow,ed,eb,one_mul],
      by rw [mul_pow,ed,ec,one_mul],?_,?_,?_,?_⟩
    · rw [X]; linear_combination a*(-y*z*ed+y*z*ea-x*xyz)
    · rw [Y]; linear_combination b*(-x*z*ed+x*z*eb-y*xyz)
    · rw [Z]; linear_combination c*(-x*y*ed+x*y*ec-z*xyz)
    · rw [W]; linear_combination -d*w*(x*y*z*ed+xyz)
  · rintro ⟨i,j,k,ii,jj,kk,rfl,rfl,rfl,rfl⟩
    have ab {x : ℝ} (hx : x^2=1) : |x|=1 := by nlinarith only [sq_abs x,hx,abs_nonneg x]
    simp only [abs_mul,ab ii,ab jj,ab kk,mul_one,true_and]; linear_combination
      6*a*b*c*(j^2*k^2*ii+k^2*jj+kk)

end MathlibExt.Probability
