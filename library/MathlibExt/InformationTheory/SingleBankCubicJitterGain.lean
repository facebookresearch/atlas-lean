/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Joint mean and uncalibrated spread of a displaced polynomial word

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at field points. The two
real-key jitter locations, asymmetry and unknown scale on variance are imposed here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleBankCubicJitterGain

/-- **Mean and instrument-scaled variance of a displaced cubic evaluation.**
For the cubic $ax^3+bx^2+cx+d$, use offsets $-h,h$ with $h>0$ and $-h<m<h$.
Their probabilities are $(1-m/h)/2,(1+m/h)/2$, so $m$ is the signed mean
offset. The second channel multiplies the variance by $g$ and adds $f$.
The displayed polynomials use the even and odd parts in the displacement;
there is only one width and neither displaced evaluation is reported alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan encodes a polynomial by values at field keys. The
displaced real reads and the separate gain on dispersion are imposed here. -/
noncomputable def channels (a b c d h m g f x : ℝ) :=
  let s := h^2; let k := g*(s-m^2)
  (a*x^3+(b+3*a*m)*x^2+(c+2*b*m+3*a*s)*x+(d+c*m+b*s+a*m*s),
    k*(3*a*x^2+2*b*x+(c+a*s))^2+f)

private theorem coeff (a b c d e A B C D E : ℝ) :
    let val := fun a b c d e x : ℝ ↦ a*x^4+b*x^3+c*x^2+d*x+e
    (∀ x∈[(0:ℝ),1,-1,2,-2],val a b c d e x=val A B C D E x) →
      a=A ∧ b=B ∧ c=C ∧ d=D ∧ e=E := by
  intro v same; have h0 := same 0 (by simp); have h1 := same 1 (by simp)
  have h2 := same 2 (by simp); have h3 := same (-1) (by simp); have h4 := same (-2) (by simp)
  dsimp only [v] at h0 h1 h2 h3 h4
  exact ⟨by linear_combination (h2+h4-4*h1-4*h3+6*h0)/24,
    by linear_combination (h2-h4-2*h1+2*h3)/12,
    by linear_combination (16*h1+16*h3-h2-h4-30*h0)/24,
    by linear_combination (8*h1-8*h3-h2+h4)/12,by linear_combination h0⟩

/-- **Five keys separate cubic jitter from unknown variance gain; quadratic widths can drift.**
Both widths are strictly positive and each signed mean offset is strictly
between the two offset endpoints. Gains are positive, variance offsets are
arbitrary real constants, and the reference has nonzero cubic coefficient.
Equality of both channels at zero, plus and minus one, and plus and minus
two is equivalent to matching every parameter, including all coefficients.
For quadratics the explicitly centered family in the second clause keeps
both channels fixed at every real key while the positive width varies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan samples polynomial symbols. The extra dispersion
channel has unknown gain and offset; the mean channel is calibrated in the original symbol units.
-/
theorem recover (a b c d h m g f A B C D H M G F : ℝ) (deg : a ≠ 0)
    (live : 0 < h ∧ -h < m ∧ m < h ∧ 0 < g) (other : 0 < H ∧ -H < M ∧ M < H ∧ 0 < G) :
    ((∀ x∈[(0:ℝ),1,-1,2,-2],channels a b c d h m g f x=channels A B C D H M G F x) ↔
      a=A ∧ b=B ∧ c=C ∧ d=D ∧ h=H ∧ m=M ∧ g=G ∧ f=F) ∧ ∀ w>0,∀ x : ℝ,
        channels 0 1 0 (-w^2) w 0 (1/w^2) 0 x=(x^2,4*x^2) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs; let s := h^2; let S := H^2; let k := g*(s-m^2); let K := G*(S-M^2)
    have mu := coeff 0 a (b+3*a*m) (c+2*b*m+3*a*s) (d+c*m+b*s+a*m*s)
      0 A (B+3*A*M) (C+2*B*M+3*A*S) (D+C*M+B*S+A*M*S)
      (by
        intro x hx; have z := congrArg Prod.fst (obs x hx)
        dsimp [channels] at z; dsimp [s,S]; linear_combination z)
    obtain ⟨_,aa,bm,cm,dm⟩ := mu; subst A
    let z := c+a*s; let Z := C+a*S
    have var := coeff (9*k*a^2) (12*k*a*b) (k*(4*b^2+6*a*z)) (4*k*b*z) (k*z^2+f)
      (9*K*a^2) (12*K*a*B) (K*(4*B^2+6*a*Z)) (4*K*B*Z) (K*Z^2+F)
      (by
        intro x hx; have v := congrArg Prod.snd (obs x hx)
        dsimp only [channels] at v; dsimp only [z,Z,k,K,s,S]; linear_combination v)
    obtain ⟨eqK,eqB,eqZ,_,eqF⟩ := var
    have ps : 0<s-m^2 := by
      dsimp [s]
      nlinarith only [mul_pos (sub_pos.mpr live.2.2.1) (by linarith only [live.2.1] : 0<h+m)]
    have pk : 0<k := mul_pos live.2.2.2 ps
    have kk : k=K := by apply mul_right_cancel₀ (pow_ne_zero 2 deg); linear_combination eqK/9
    rw [←kk] at eqB eqZ eqF
    have bb : b=B := by
      apply mul_left_cancel₀ (mul_ne_zero pk.ne' deg)
      linear_combination eqB/12
    subst B; have mm : m=M := by apply mul_left_cancel₀ deg; linear_combination bm/3
    subst M
    have zz : z=Z := by
      apply mul_left_cancel₀ (mul_ne_zero pk.ne' deg)
      linear_combination eqZ/6
    dsimp only [z,Z] at zz
    have ss : s=S := by
      apply mul_left_cancel₀ deg
      linear_combination (cm-zz)/2
    have hh : h=H := by dsimp only [s,S] at ss; nlinarith only [ss,live.1,other.1]
    subst H; have cc : c=C := by rw [←ss] at zz; linarith only [zz]
    subst C; have dd : d=D := by rw [←ss] at dm; linarith only [dm]
    have gg : g=G := by apply mul_right_cancel₀ ps.ne'; exact kk
    exact ⟨rfl,rfl,rfl,dd,rfl,rfl,gg,by change k*z^2+f=k*z^2+F at eqF; linarith only [eqF]⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl
  · intro w pw x; dsimp [channels]; apply Prod.ext <;> field_simp [pw.ne'] <;> ring

end MathlibExt.InformationTheory.SingleBankCubicJitterGain
