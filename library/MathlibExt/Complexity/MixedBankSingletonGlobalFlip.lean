/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Opposite triple compositions calibrate two sign banks even when the singleton probes vanish.**
There are two sign channels of positive effective mean $x$ and two of positive effective
mean $y$, with independent baseline signs. Independently of these signs, a disturbance flips
the whole word with chance $u>0$, flips each specified singleton with chance $s\ge0$, and
otherwise leaves it alone,
where $u+4s\le1$. These choices are disjoint. Observe one singleton per bank, one mixed
pair, and two triples, one repeating each bank. Parity means multiply by the channel means;
the algebra also allows positive gains above one. These five readings determine $u,s$.
They determine both gains unless $u=1/2,s=0$: then exactly their product is visible.
At a zero singleton signal with $s>0$, dropping just one triple can hide different
disturbance rates and gains, as witnessed by the regression using actual sign masks.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses sign noise stability by Fourier levels.
The five-reading calibration and its neutral case are derived here. -/
theorem mixed_bank_singleton_global_flip (u s x y U S X Y : ℝ)
    (h : 0 < u ∧ 0 ≤ s ∧ u + 4 * s ≤ 1) (H : 0 < U ∧ 0 ≤ S ∧ U + 4 * S ≤ 1)
    (p : 0 < x ∧ 0 < y ∧ 0 < X ∧ 0 < Y) :
    let a := fun u s : ℝ => 1-2*u-2*s
    let b := fun s : ℝ => 1-4*s
    let c := fun u s : ℝ => 1-2*u-6*s
    let read := fun u s x y =>
      (a u s*x,a u s*y,b s*x*y,c u s*x^2*y,c u s*x*y^2)
    (read u s x y=read U S X Y ↔ u=U ∧ s=S ∧
      ((x=X ∧ y=Y) ∨ (u=1/2 ∧ s=0 ∧ x*y=X*Y))) := by
  intro a b c read
  have B : 0<b s := by dsimp only [b]; linarith only [h.1,h.2.2]
  have cap : b S≤1 := by dsimp only [b]; linarith only [H.2.1]
  have lo : a u s<1 := by dsimp only [a]; linarith only [h.1,h.2.1]
  have law w z : c w z=a w z+b z-1 := by dsimp only [c,a,b]; ring
  constructor
  · intro fit; simp only [read,Prod.mk.injEq] at fit; obtain ⟨l,r,m,d,e⟩ := fit
    let k := X/x; let j := Y/y; have kpos : 0<k := div_pos p.2.2.1 p.1
    have jpos : 0<j := div_pos p.2.2.2 p.2.1
    have xx : k*x=X := div_mul_cancel₀ _ p.1.ne'; have yy : j*y=Y := div_mul_cancel₀ _ p.2.1.ne'
    rw [←xx] at l m d e; rw [←yy] at r m d e
    have A1 : a u s=k*a U S := by apply mul_right_cancel₀ p.1.ne'; linear_combination l
    have A2 : a u s=j*a U S := by apply mul_right_cancel₀ p.2.1.ne'; linear_combination r
    have B1 : b s=k*j*b S := by
      apply mul_right_cancel₀ (mul_pos p.1 p.2.1).ne'
      linear_combination m
    have C1 : c u s=k^2*j*c U S := by
      apply mul_right_cancel₀ (mul_pos (sq_pos_of_pos p.1) p.2.1).ne'; linear_combination d
    have C2 : c u s=k*j^2*c U S := by
      apply mul_right_cancel₀ (mul_pos p.1 (sq_pos_of_pos p.2.1)).ne'; linear_combination e
    by_cases split : k=j
    · rw [←split] at B1 C1 yy
      have cubic : (k-1)*(k^2+(1-a u s)*k-c u s)=0 := by
        linear_combination (k^3)*(law U S)-(law u s)-k^2*A1-k*B1+C1
      have unit : k=1 := by
        rcases mul_eq_zero.mp cubic with left|right; · exact sub_eq_zero.mp left
        have z := mul_le_mul_of_nonneg_left cap (sq_nonneg k)
        nlinarith only [right,B1,law u s,z,mul_pos (sub_pos.mpr lo) (add_pos kpos zero_lt_one)]
      rw [unit,one_mul] at A1; rw [unit,one_mul,one_mul] at B1
      rw [unit,one_mul] at xx yy; dsimp only [a] at A1; dsimp only [b] at B1
      exact ⟨by linarith only [A1,B1],by linarith only [B1],Or.inl ⟨xx,yy⟩⟩
    · have zA : a U S=0 := by
        have w : (k-j)*a U S=0 := by linear_combination A2-A1
        exact (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr split)
      have zC : c U S=0 := by
        have w : (k*j*(k-j))*c U S=0 := by linear_combination C2-C1
        exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero (mul_pos kpos jpos).ne'
          (sub_ne_zero.mpr split))
      rw [zA,mul_zero] at A1; rw [zC,mul_zero] at C1
      dsimp only [a] at A1 zA; dsimp only [c] at C1 zC
      have ss : s=0 := by linarith only [A1,C1]
      have SS : S=0 := by linarith only [zA,zC]
      have uu : u=1/2 := by linarith only [A1,ss]
      have UU : U=1/2 := by linarith only [zA,SS]
      refine ⟨uu.trans UU.symm,ss.trans SS.symm,Or.inr ⟨uu,ss,?_⟩⟩
      dsimp only [b] at B1; rw [ss,SS] at B1; ring_nf at B1
      rw [←xx,←yy]; linear_combination (x*y)*B1
  · rintro ⟨rfl,rfl,z⟩; rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl,eq⟩; · rfl
    norm_num [read,a,b,c,eq]

end MathlibExt.Probability
