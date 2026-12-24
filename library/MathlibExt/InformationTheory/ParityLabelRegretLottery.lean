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

/-- **A single four-level quantizer labelling is robustly optimal at one interior noise ratio.**
Four equally likely levels, spaced one unit apart, use a two-bit label. The bit error rates are
$a$ and $a(1+r)$, with $a>0$, $r>0$ and their sum at most one. Their joint error rate is
unknown. Normalize its range to $t$ in $[-1,1]$ so the parity-error rate is $a(1+r+t)$. Assign
the larger remaining squared contrast to the more reliable bit. The three choices of squared
parity contrast are $0,1/4,1$. In units of $4a$, after subtracting the first choice's common
loss, their losses are $0,t/4,t+3r/4$. Choose a lottery before the errors occur. Minimize worst
excess squared distortion over the best choice knowing $t$. Put $z=\max(1/4,1-3r/4)/2$. Every
optimal lottery has mean parity contrast squared $z$, and puts probability $\max(0,4z-1)/3$ on
the largest contrast. These requirements determine the whole lottery, and the worst excess
$z+3r\max(0,4z-1)/12$ is attained at $t=1$. A single choice can attain the optimum exactly at
$r=2/3$, and it then uses parity contrast squared $1/4$ rather than either extreme.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.1, p. 478, measures error of quantizing real values.
Proved here: the optimal robust labelling lottery and its isolated deterministic optimum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem parity_label_regret_lottery (r : ℝ) (rp : 0 < r) :
    let K:=max (1/4) (1-3*r/4); let z:=K/2; let Y:=max 0 (4*z-1)/3
    let V:=z+3*r*Y/4
    let R:=fun x y t : ℝ=>x*t/4+y*(t+3*r/4)-min 0 (min (t/4) (t+3*r/4))
    let win:=fun x y : ℝ=>0≤x ∧ 0≤y ∧ x+y≤1 ∧ ∀ t∈Icc (-1:ℝ) 1,R x y t≤V
    (∃ x y,win x y) ∧ (∀ x y,win x y ↔ 0≤x ∧ 0≤y ∧ x+y≤1 ∧ x/4+y=z ∧ y=Y) ∧
      ((win 0 0 ∨ win 1 0 ∨ win 0 1) ↔ r=2/3) ∧ ∀ x y,win x y → R x y 1=V := by
  intro K z Y V R win
  have kr : 1/4≤K := le_max_left ..; have kl : 1-3*r/4≤K := le_max_right ..
  have ku : K<1 := max_lt (by norm_num) (by linarith)
  have zz : 0<z ∧ z<1/2 := by dsimp only [z]; constructor <;> linarith
  have ends x y (xp : 0≤x) (yp : 0≤y) (sum : x+y≤1) :
      (∀ t∈Icc (-1:ℝ) 1,R x y t≤V) ↔ x/4+y+3*r*y/4≤V ∧ K-(x/4+y)+3*r*y/4≤V := by
    have h0 : min (0:ℝ) (min (1/4) (1+3*r/4))=0 := min_eq_left (le_min (by norm_num) (by linarith))
    have h1 : min (0:ℝ) (min (-1/4) (-1+3*r/4))= -K := by
      dsimp only [K]; rcases le_total (1/4:ℝ) (1-3*r/4) with h|h
      · have m : min (-1/4:ℝ) (-1+3*r/4)= -1+3*r/4 := min_eq_right (by linarith)
        rw [max_eq_right h,m,min_eq_right (by linarith)]; ring
      · have m : min (-1/4:ℝ) (-1+3*r/4)= -1/4 := min_eq_left (by linarith)
        rw [max_eq_left h,m,min_eq_right (by norm_num)]; ring
    constructor
    · intro h; have a:=h 1 ⟨by norm_num,le_rfl⟩; have b:=h (-1) ⟨le_rfl,by norm_num⟩
      dsimp only [R] at a b; rw [h0] at a; rw [h1] at b; constructor <;> linarith only [a,b]
    · rintro ⟨a,b⟩ t ht; dsimp only [R]; rw [sub_le_iff_le_add]
      rw [add_min,add_min,le_min_iff,le_min_iff]
      have u:=mul_le_mul_of_nonneg_left ht.2 (show 0≤x/4+y by linarith)
      have l:=mul_nonneg (show 0≤1-x/4-y by linarith) (show 0≤t+1 by linarith [ht.1])
      refine ⟨by nlinarith only [a,u],?_,by nlinarith only [b,l,kl]⟩
      rcases le_total (x/4+y) (1/4) with le|le
      · have m:=mul_nonneg (sub_nonneg.mpr le) (show 0≤t+1 by linarith [ht.1])
        nlinarith only [b,m,kr]
      · have m:=mul_nonneg (sub_nonneg.mpr le) (show 0≤1-t by linarith [ht.2])
        nlinarith only [a,m]
  have cls x y : win x y ↔ 0≤x ∧ 0≤y ∧ x+y≤1 ∧ x/4+y=z ∧ y=Y := by
    constructor
    · rintro ⟨xp,yp,sum,w⟩; obtain ⟨a,b⟩:=(ends _ _ xp yp sum).mp w
      dsimp only [V] at a b
      have kz : K=2*z := by dsimp only [z]; ring
      change K-_+_≤_ at b; rw [kz] at b
      have eq : Y≤y := by
        by_cases h : 4*z≤1
        · dsimp only [Y]; rw [max_eq_left (by linarith)]; linarith
        · have ys : Y=(4*z-1)/3 := by dsimp only [Y]; rw [max_eq_right (by linarith)]
          have low : r<2/3 := by dsimp only [z,K] at h; rw [max_def] at h; split at h <;> linarith
          by_contra! bad
          nlinarith only [b,sum,ys,mul_pos (sub_pos.mpr bad) (sub_pos.mpr (show r<1 by linarith))]
      have same : y=Y := by
        by_contra ne; nlinarith only [a,b,mul_pos rp (sub_pos.mpr (lt_of_le_of_ne eq (Ne.symm ne)))]
      exact ⟨xp,yp,sum,by rw [same] at a b; linarith,same⟩
    · rintro ⟨xp,yp,sum,mean,rfl⟩; refine ⟨xp,yp,sum,(ends _ _ xp yp sum).mpr ?_⟩
      rw [mean]; dsimp only [V,z]; constructor <;> linarith
  have yy : 0≤Y ∧ Y≤z ∧ 4*z-3*Y≤1 := by
    dsimp only [Y]; rcases le_total (0:ℝ) (4*z-1) with h|h
    · rw [max_eq_right h]; exact ⟨by linarith,by linarith [zz.2],by linarith⟩
    · rw [max_eq_left h]; exact ⟨by norm_num,by linarith [zz.1],by linarith⟩
  refine ⟨⟨4*(z-Y),Y,(cls _ _).mpr
    ⟨by linarith [yy.2.1],yy.1,by linarith [yy.2.2],by ring,rfl⟩⟩,cls,?_⟩
  constructor
  · constructor
    · rintro (w|w|w)
      · have h:=(cls _ _).mp w; linarith only [h.2.2.2.1,zz.1]
      · have h:=(cls _ _).mp w
        have half : K=1/2 := by dsimp only [z] at h; linarith only [h.2.2.2.1]
        dsimp only [K] at half; rw [max_def] at half; split at half <;> linarith
      · have h:=(cls _ _).mp w; linarith only [h.2.2.2.1,zz.2]
    · rintro rfl; apply Or.inr; left; apply (cls _ _).mpr; norm_num [K,z,Y]
  · intro x y w; have c:=(cls _ _).mp w
    dsimp only [R]; rw [min_eq_left (le_min (by norm_num) (by linarith : 0≤1+3*r/4))]
    dsimp only [V]; nlinarith only [c.2.2.2.1,congrArg (r*·) c.2.2.2.2]


end InformationTheory
