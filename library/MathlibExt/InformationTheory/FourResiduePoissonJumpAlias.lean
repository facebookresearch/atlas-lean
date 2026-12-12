/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

namespace InformationTheory
open Complex

/-- **Aliasing of two exponential readings and four inverse Fourier bins.**
Independent Poisson streams with jumps of sizes one, two and three motivate the model;
no probability law is derived here. For real $a,b,c$, take the readings
$h=\exp(-2(a+c))$ and $z=\exp(-(a+c+2b)+(a-c)i)$. Define the four bins by
$(1+h+2\Re z,1-h+2\Im z,1+h-2\Re z,1-h-2\Im z)/4$.
Two triples have the same bins exactly when their readings agree, equivalently when
$a+c$ and $b$ agree and the imbalances $a-c$ agree modulo $2\pi$. Among triples with
$a,c\ge0$, the readings identify the triple if $a+c<\pi$. At the boundary the triples
$(\pi,b,0)$ and $(0,b,\pi)$ have the same readings.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, gives Poisson masses at a specified intensity.
Proved here: the precise alias class and its sharp injectivity boundary for residue readouts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_residue_poisson_jump_alias :
    let F := fun (a b c : ℝ) (z : ℂ) => cexp ((a:ℂ)*(z-1)+(b:ℂ)*(z^2-1)+(c:ℂ)*(z^3-1))
    let row := fun (a b c : ℝ) => (F a b c (-1),F a b c I)
    let bins := fun a b c =>
      let h := (F a b c (-1)).re; let z := F a b c I
      ((1+h+2*z.re)/4,(1-h+2*z.im)/4,(1+h-2*z.re)/4,(1-h-2*z.im)/4)
    (∀ a b c A B C,bins a b c=bins A B C ↔ row a b c=row A B C) ∧
    (∀ a b c A B C,row a b c=row A B C ↔ a+c=A+C ∧ b=B ∧
      ∃ k : ℤ,a-c=A-C+k*(2*Real.pi)) ∧
      (∀ a b c A B C : ℝ,0≤a → 0≤c → 0≤A → 0≤C → a+c<Real.pi →
        (row a b c=row A B C ↔ a=A ∧ b=B ∧ c=C)) ∧
      ∀ b : ℝ,row Real.pi b 0=row 0 b Real.pi := by
  intro F row bins
  have f₁ a b c : F a b c (-1)=((Real.exp (-2*(a+c)):ℝ):ℂ) := by
    dsimp only [F]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have f₂ a b c : F a b c I=cexp ((-(a+c+2*b):ℝ)+(a-c:ℝ)*I) := by
    dsimp only [F]; congr 1; push_cast; rw [show I^3= -I by rw [pow_succ,I_sq]; ring,I_sq]; ring
  have main a b c A B C : row a b c=row A B C ↔ a+c=A+C ∧ b=B ∧
      ∃ k : ℤ,a-c=A-C+k*(2*Real.pi) := by
    change (_,_) = (_,_) ↔ _; rw [Prod.mk.injEq,f₁,f₁,f₂,f₂]; constructor
    · rintro ⟨h,t⟩; have sr := Real.exp_injective (Complex.ofReal_injective h)
      have z := congrArg (fun x : ℂ => ‖x‖) t
      rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp] at z
      simp only [neg_add_rev, ofReal_add, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_sub,
        add_re, neg_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
        sub_re, I_re, sub_im, sub_self, I_im, mul_one, add_zero] at z
      obtain ⟨k,kd⟩ := Complex.exp_eq_exp_iff_exists_int.mp t
      have im := congrArg Complex.im kd
      simp only [neg_add_rev, ofReal_add, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_sub,
        add_im, neg_im, mul_im, re_ofNat, ofReal_im, mul_zero, im_ofNat, ofReal_re, zero_mul,
        add_zero, neg_zero, sub_re, I_im, mul_one, sub_im, sub_self, I_re, zero_add, intCast_re,
        mul_re, sub_zero, intCast_im] at im
      exact ⟨by linarith only [sr],by linarith only [z,sr],k,by linarith only [im]⟩
    · rintro ⟨sr,rfl,k,km⟩; rw [sr]; refine ⟨rfl,Complex.exp_eq_exp_iff_exists_int.mpr ⟨k,?_⟩⟩
      apply Complex.ext <;> simp [km]
  have four a b c A B C : bins a b c=bins A B C ↔ row a b c=row A B C := by
    dsimp only [bins,row]; simp only [Prod.mk.injEq]; constructor
    · rintro ⟨h₀,h₁,h₂,h₃⟩; constructor
      · rw [f₁,f₁]; rw [f₁,f₁] at h₀ h₂; simp only [ofReal_re] at h₀ h₂
        apply Complex.ofReal_inj.mpr; linarith only [h₀,h₂]
      · apply Complex.ext
        · linarith only [h₀,h₂]
        · linarith only [h₁,h₃]
    · rintro ⟨h,z⟩; rw [h,z]; exact ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨four,main,?_,?_⟩
  · intro a b c A B C ap cp Ap Cp small; rw [main]; constructor
    · rintro ⟨sr,rfl,k,eq⟩
      have lo : (-1:ℝ)<k := by nlinarith only [eq,sr,small,Real.pi_pos,ap,cp,Ap,Cp]
      have hi : (k:ℝ)<1 := by nlinarith only [eq,sr,small,Real.pi_pos,ap,cp,Ap,Cp]
      have l : (-1:ℤ)<k := by exact_mod_cast lo
      have h : k<(1:ℤ) := by exact_mod_cast hi
      have zz : k=0 := by omega
      rw [zz] at eq; push_cast at eq; exact ⟨by linarith only [sr,eq],rfl,by linarith only [sr,eq]⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,0,by norm_num⟩
  · intro b; rw [main]; exact ⟨by ring,rfl,1,by push_cast; ring⟩

end InformationTheory
