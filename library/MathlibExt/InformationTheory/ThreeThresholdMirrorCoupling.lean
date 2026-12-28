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

-- Reading: three bits with probabilities $p,q,r$ compare each probability with one shared
-- uniform number or its reflection, the reflection choices drawn with a joint law independent of
-- that number; $C$ below is then the pair covariance and $a+b$, $a+c$, $a+d$ the probabilities of
-- equal choices on the pairs $(p,q)$, $(p,r)$, $(q,r)$. This reading is not proved here.
/-- **The minimum of the largest of three explicit pair expressions over the simplex.**
Let $1/2\le p\le q\le r<1$ and $C(i,j,w)=wi+(1-w)(i+j-1)-ij$. For $a,b,c,d\ge0$ with
$a+b+c+d=1$ let $L=\max(|C(p,q,a+b)|,|C(p,r,a+c)|,|C(q,r,a+d)|)$. The minimum of $L$ is
$e=\max(0,2p+q-2)/(1/(1-q)+2/(1-r))$: it is attained, and $L=e$ exactly when
$a+b=1-p+e/(1-q)$, $a+c=1-p+e/(1-r)$ and $a+d=1-q+e/(1-r)$. Moreover $e=0$ exactly
when $2p+q\le2$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §24.1, pp. 477–479, for scalar quantization.
Proved here: the minimum of $L$ and its equality case.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_threshold_mirror_coupling {p q r : ℝ} (hp : 1 / 2 ≤ p) (pq : p ≤ q)
    (qr : q ≤ r) (ru : r < 1) :
    let ok := fun a b c d : ℝ => 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a+b+c+d=1
    let cov := fun i j w : ℝ => w*i+(1-w)*(i+j-1)-i*j
    let loss := fun a b c d : ℝ => max |cov p q (a+b)| (max |cov p r (a+c)| |cov q r (a+d)|)
    let e := max 0 (2*p+q-2)/(1/(1-q)+2/(1-r))
    (e=0 ↔ 2*p+q≤2) ∧ (∃ a b c d : ℝ, ok a b c d ∧ loss a b c d=e) ∧
      ∀ a b c d : ℝ, ok a b c d → e≤loss a b c d ∧ (loss a b c d=e ↔
        a+b=1-p+e/(1-q) ∧ a+c=1-p+e/(1-r) ∧ a+d=1-q+e/(1-r)) := by
  let u := 1-p; let v := 1-q; let w := 1-r
  have pv : 0<v := sub_pos.mpr (qr.trans_lt ru); have pw : 0<w := sub_pos.mpr ru
  have pu : 0<u := sub_pos.mpr (pq.trans_lt (qr.trans_lt ru))
  let H := 1/v+2/w; have ph : 0<H := by dsimp [H]; positivity
  let e := max 0 (2*p+q-2)/H
  have ep : 0≤e := div_nonneg (le_max_left _ _) ph.le
  let X := u+e/v; let Y := u+e/w; let Z := v+e/w
  let A := (X+Y+Z-1)/2
  have rem : X+Y+Z = 2*u+v+e*H := by dsimp [X,Y,Z,H]; ring
  have level : e*H=max 0 (2*p+q-2) := div_mul_cancel₀ _ ph.ne'
  have cross (i j z : ℝ) : z*i+(1-z)*(i+j-1)-i*j=(1-j)*(z-(1-i)) := by ring
  let L := fun a b c d : ℝ => max |v*(a+b-u)| (max |w*(a+c-u)| |w*(a+d-v)|)
  have val {a b c d : ℝ} (x : a+b=X) (y : a+c=Y) (z : a+d=Z) : L a b c d=e := by
    dsimp only [L]; rw [x,y,z]; dsimp only [X,Y,Z]; simp only [add_sub_cancel_left]
    rw [show v*(e/v)=e by field_simp,show w*(e/w)=e by field_simp,
      abs_of_nonneg ep,max_self,max_self]
  dsimp only; simp_rw [cross]
  refine ⟨?_,?_,?_⟩
  · change e=0 ↔ _; dsimp [e]; simp [ph.ne']
  · have bounds : 0≤A ∧ A≤X ∧ A≤Y ∧ A≤Z := by
      by_cases h : 0≤2*p+q-2
      · rw [max_eq_right h] at level
        have zero : A=0 := by dsimp [A]; rw [rem,level]; dsimp [u,v]; ring
        rw [zero]; dsimp [X,Y,Z]; exact ⟨le_rfl,by positivity,by positivity,by positivity⟩
      · have ze : e=0 := by dsimp [e]; rw [max_eq_left (le_of_not_ge h),zero_div]
        dsimp [A,X,Y,Z]; rw [ze]; simp only [zero_div,add_zero]; dsimp [u,v]
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    refine ⟨A,X-A,Y-A,Z-A,⟨bounds.1,sub_nonneg.mpr bounds.2.1,sub_nonneg.mpr bounds.2.2.1,
      sub_nonneg.mpr bounds.2.2.2,by dsimp [A]; ring⟩,val (by ring) (by ring) (by ring)⟩
  · intro a b c d h; rcases h with ⟨pa,_,_,_,sum⟩
    change e≤L a b c d ∧ (L a b c d=e ↔ a+b=X ∧ a+c=Y ∧ a+d=Z)
    let M := L a b c d
    have x : |v*(a+b-u)|≤M := le_max_left _ _
    have y : |w*(a+c-u)|≤M := (le_max_left _ _).trans (le_max_right _ _)
    have z : |w*(a+d-v)|≤M := (le_max_right _ _).trans (le_max_right _ _)
    have cap {s t base : ℝ} (pos : 0<s) (h : |s*(t-base)|≤M) : t≤base+M/s := by
      have g := (le_div_iff₀ pos).mpr (by linarith only [(abs_le.mp h).2] : (t-base)*s≤M)
      linarith only [g]
    have U := cap pv x; have V := cap pw y; have W := cap pw z
    have nn : 0≤M := (abs_nonneg _).trans x
    have spread : (2*p+q-2)≤M*H := by
      dsimp [u,v] at U V W; dsimp [H,v]; ring_nf at U V W ⊢; linarith only [U,V,W,pa,sum]
    have lower : e≤M := (div_le_iff₀ ph).mpr (max_le (mul_nonneg nn ph.le) spread)
    refine ⟨lower,⟨?_,fun ⟨i,j,k⟩ => val i j k⟩⟩
    intro eqn; change M=e at eqn; rw [eqn] at U V W x y z
    by_cases ze : e=0
    · rw [ze] at x y z; dsimp [X,Y,Z]; rw [ze]; simp only [zero_div,add_zero]
      have erase {a b c : ℝ} (p : 0<a) (h : |a*(b-c)|≤0) : b=c := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp h)).resolve_left p.ne')
      exact ⟨erase pv x,erase pw y,erase pw z⟩
    · have pos : 0<2*p+q-2 := by
        by_contra! h; exact ze (by dsimp [e]; rw [max_eq_left h,zero_div])
      rw [max_eq_right pos.le] at level
      have total : X+Y+Z=1 := by rw [rem,level]; dsimp [u,v]; ring
      change a+b≤X at U; change a+c≤Y at V; change a+d≤Z at W
      exact ⟨by linarith,by linarith,by linarith⟩

end InformationTheory
