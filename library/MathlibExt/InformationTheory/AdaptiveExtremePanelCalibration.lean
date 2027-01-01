/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A depth chosen from two extrema-panel readouts avoids every fixed mixture's blind spot.**
At one fixed threshold the unknown parent CDF is $0<p<1/2$. At each depth $n$, take $n$
iid samples from the parent law. Independently of the samples, the panel reports their
maximum with the same probability $a$ at every depth and otherwise reports their minimum.
Its observed CDF at depth $n$ has an unknown positive gain and an unknown offset, common
to every depth. From readings at depths one through three,
choose a fourth read at depth four unless the first two readings agree; in that case use
depth five. Equal observations under this rule force equal parent probabilities. In contrast,
for every fixed convex mix of depths four and five, even two prescribed distinct parent
probabilities below one half can fit identical four readings with interior panel mixtures.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178, concerns order statistics.
Proved here: adaptive versus prescheduled depth calibration with an uncalibrated detector.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adaptive_extreme_panel_calibration (p P : ℝ) (pi : p ∈ Ioo (0 : ℝ) (1 / 2))
    (Pi : P ∈ Ioo (0 : ℝ) (1 / 2)) :
    let F := fun p a g b (n : ℕ) => b+g*(a*p^n+(1-a)*(1-(1-p)^n))
    let obs := fun (f : ℕ → ℝ) w => (f 1,f 2,f 3,(1-w)*f 4+w*f 5)
    let choose := fun (f : ℕ → ℝ) => if f 1=f 2 then (1:ℝ) else 0
    (∀ a A g G b B : ℝ,0<g → obs (F p a g b) (choose (F p a g b))=
        obs (F P A G B) (choose (F P A G B)) → p=P) ∧
      ∀ w∈Icc (0:ℝ) 1,∃ a∈Ioo (0:ℝ) 1,∃ A∈Ioo (0:ℝ) 1,∃ g>0,∃ G>0,∃ b B : ℝ,
        obs (F p a g b) w=obs (F P A G B) w := by
  intro F obs choose; let d := fun (f : ℕ → ℝ) n => f (n+1)-f n
  let C := fun p : ℝ => p*(1-p)
  have shift (p a g b : ℝ) (n : ℕ) :
      d (F p a g b) (n + 2) = d (F p a g b) (n + 1) - C p * d (F p a g b) n := by
    dsimp only [d,F,C]; simp only [pow_succ]; ring
  have notzero p (pt : p∈Ioo (0:ℝ) (1/2)) a g b (gp : 0<g) :
      d (F p a g b) 1≠0 ∨ d (F p a g b) 2≠0 := by
    have e : 2*d (F p a g b) 2-d (F p a g b) 1=g*C p*(1-2*p) := by dsimp only [d,F,C]; ring
    have pos : 0<g*C p*(1-2*p) := mul_pos (mul_pos gp (mul_pos pt.1 (by linarith only [pt.2])))
      (by linarith only [pt.2]); by_contra! z; rw [z.1,z.2] at e; linarith only [e,pos]
  constructor
  · intro a A g G b B gp data; let f := F p a g b; let h := F P A G B
    change obs f (choose f)=obs h (choose h) at data
    dsimp only [obs] at data; simp only [Prod.mk.injEq] at data; obtain ⟨u,v,w,t⟩ := data
    have e₁ : d f 1=d h 1 := by dsimp only [d]; rw [u,v]
    have e₂ : d f 2=d h 2 := by dsimp only [d]; rw [v,w]
    have r₁ := shift p a g b 1; have R₁ := shift P A G B 1
    have r₂ := shift p a g b 2; have R₂ := shift P A G B 2
    change d f 3=d f 2-C p*d f 1 at r₁; change d h 3=d h 2-C P*d h 1 at R₁
    change d f 4=d f 3-C p*d f 2 at r₂; change d h 4=d h 3-C P*d h 2 at R₂
    have eq : C p=C P := by
      by_cases z : f 1=f 2
      · have zz : h 1=h 2 := u ▸ v ▸ z
        simp only [choose,z,zz,ite_true,sub_self,zero_mul,one_mul,zero_add] at t
        have j : d f 1=0 := sub_eq_zero.mpr z.symm
        have nz := (notzero p pi a g b gp).resolve_left (not_not.mpr j)
        have d₃ : d f 3=d h 3 := by
          rw [←e₁,j,mul_zero,sub_zero] at R₁
          rw [j,mul_zero,sub_zero] at r₁; linarith only [r₁,R₁,e₂]
        have d₄ : d f 4=d h 4 := by
          change f 4-f 3=h 4-h 3 at d₃; change f 5-f 4=h 5-h 4; linarith only [t,w,d₃]
        apply (mul_right_cancel₀ nz); rw [←e₂] at R₂; linarith only [r₂,R₂,d₃,d₄]
      · have zz : h 1≠h 2 := by simpa only [u,v] using z
        simp only [choose,z,zz,ite_false,sub_zero,zero_mul,one_mul,add_zero] at t
        have d₃ : d f 3=d h 3 := by change f 4-f 3=h 4-h 3; rw [t,w]
        apply (mul_right_cancel₀ (show d f 1≠0 from sub_ne_zero.mpr (Ne.symm z)))
        rw [←e₁] at R₁; linarith only [r₁,R₁,e₂,d₃]
    dsimp only [C] at eq; apply sub_eq_zero.mp; apply (mul_right_cancel₀
      (by linarith only [pi.2,Pi.2] : 1-p-P≠0)); rw [zero_mul]; linear_combination eq
  · intro w wi
    have fit s (si : s∈Ioo (0:ℝ) (1/2)) : ∃ a∈Ioo (0:ℝ) 1,∃ g>0,∃ b : ℝ,
        obs (F s a g b) w=(0,-w,1,2+2*w+w^2) := by
      let a := (1+2*w-w*s)/(2+3*w); let g := (2+3*w)/(s*(1-s)*(1-2*s))
      have den : 0<2+3*w := by linarith only [wi.1]
      have su : 0<1-s := by linarith only [si.2]
      have k : 0<1-2*s := by linarith only [si.2]
      have dp := mul_pos (mul_pos si.1 su) k
      have ap : 0<a := div_pos (by nlinarith only [wi.1,mul_nonneg wi.1 su.le]) den
      have au : a<1 := (div_lt_one den).mpr (by nlinarith only [wi.1,mul_nonneg wi.1 si.1.le])
      refine ⟨a,⟨ap,au⟩,g,div_pos den dp, -(g*s),?_⟩
      let f := F s a g (-(g*s))
      have e₁ : f 1=0 := by dsimp only [f,F]; ring
      have ga : g*(s*(1-s)*(1-2*s))=2+3*w := div_mul_cancel₀ _ dp.ne'
      have aa : a*(2+3*w)=1+2*w-w*s := div_mul_cancel₀ _ den.ne'
      have a₁ : d f 1= -w := by
        apply (mul_right_cancel₀ den.ne'); dsimp only [f,d,F]; linear_combination
          -2*g*s*(1-s)*aa-w*ga
      have a₂ : d f 2=1+w := by
        apply (mul_right_cancel₀ den.ne'); dsimp only [f,d,F]; linear_combination
          -g*s*(1-s)*aa+(1+w)*ga
      have r₁ := shift s a g (-(g*s)) 1; have r₂ := shift s a g (-(g*s)) 2
      change d f 3=d f 2-C s*d f 1 at r₁; change d f 4=d f 3-C s*d f 2 at r₂
      rw [a₁,a₂] at r₁; rw [a₂,r₁] at r₂
      change f 2-f 1= -w at a₁; change f 3-f 2=1+w at a₂
      change f 4-f 3=_ at r₁; change f 5-f 4=_ at r₂
      change (f 1,f 2,f 3,(1-w)*f 4+w*f 5)=(0,-w,1,2+2*w+w^2)
      simp only [Prod.mk.injEq]; refine ⟨e₁,by linarith only [a₁,e₁],by linarith only [a₂,a₁,e₁],?_⟩
      linear_combination e₁+a₁+a₂+r₁+w*r₂
    obtain ⟨a,ai,g,gp,b,e⟩ := fit p pi; obtain ⟨A,Ai,G,Gp,B,h⟩ := fit P Pi
    exact ⟨a,ai,A,Ai,g,gp,G,Gp,b,B,e.trans h.symm⟩

end InformationTheory
