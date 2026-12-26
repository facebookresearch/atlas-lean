/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Two panel sizes separate hidden threshold masses even when the reported rank is ambiguous.**
At one threshold a draw falls below it with probability $f$. Draw an independent panel and
report its minimum with probability $a$, otherwise its maximum. Do not report which rank was
used. Panels of sizes two and three have the same mixing probability, but a rival population
may use a different one. For $1/2\le s<1$, minimize the larger absolute difference
between the two below-threshold report frequencies over all $0\le f\le1-s$ and both mixing
probabilities in the closed unit interval. Put $L=(s^2+2s-1)/2$ and $M=(3s-s^3)/2$.
The sharp separation is $\max(L,(M+3sL)/(5+3s))$. At equality the squared displacement of
$f$ from $(1-s)/2$ is exactly $\max(0,(M-5L)/(10+6s))$: symmetric threshold masses are not
always the hardest pair to distinguish.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178, considers order statistics of independent samples.
Proved here: the sharp separation for the two and three draw reports with a missing rank tag.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem censored_rank_split_ambiguity (s : ℝ) (gap : s ∈ Ico (1 / 2 : ℝ) 1) :
    let F:=fun (n : ℕ) (p a : ℝ)=>a*(1-(1-p)^n)+(1-a)*p^n
    let cost:=fun f a b : ℝ=>max |F 2 (f+s) b-F 2 f a| |F 3 (f+s) b-F 3 f a|
    let L:=(s^2+2*s-1)/2; let M:=(3*s-s^3)/2; let W:=(M+3*s*L)/(5+3*s)
    let Q:=max 0 ((M-5*L)/(10+6*s)); let mid:=(1-s)/2
    (∃ f∈Icc 0 (1-s),∃ a∈Icc (0:ℝ) 1,∃ b∈Icc (0:ℝ) 1,cost f a b=max L W) ∧
      ∀ f∈Icc 0 (1-s),∀ a∈Icc (0:ℝ) 1,∀ b∈Icc (0:ℝ) 1,
        max L W≤cost f a b ∧ (cost f a b=max L W → (f-mid)^2=Q) := by
  intro F cost L M W Q mid; obtain ⟨sl,su⟩:=gap
  have sp : 0<s := by linarith
  have dp : 0<5+3*s := by linarith
  have d2 : 0<10+6*s := by linarith
  let B:=fun f : ℝ=>L+2*(f-mid)^2; let T:=fun f : ℝ=>M-6*s*(f-mid)^2
  have curve f a b : 3*(F 2 (f+s) b-F 2 f a)-2*(F 3 (f+s) b-F 3 f a)=T f := by
    dsimp [F,T,M,mid]; ring
  have localMin f (hf : f∈Icc 0 (1-s)) :
      (∀ a∈Icc (0:ℝ) 1,∀ b∈Icc (0:ℝ) 1,max (B f) (T f/5)≤cost f a b) ∧
        ∃ a∈Icc (0:ℝ) 1,∃ b∈Icc (0:ℝ) 1,cost f a b=max (B f) (T f/5) := by
    let x:=f+s
    have hx : x∈Icc (0:ℝ) 1 := ⟨by dsimp [x]; linarith [hf.1],by dsimp [x]; linarith [hf.2]⟩
    let A:=2*f*(1-f); let C:=2*x*(1-x)
    have ap : 0≤A := mul_nonneg (by linarith [hf.1]) (by linarith [hf.2])
    have cp : 0≤C := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    have e f a : F 2 f a=f^2+2*f*(1-f)*a := by dsimp only [F]; ring
    have id : B f=x^2-f^2-A := by dsimp [B,x,mid,L,A]; ring
    have affine a b : F 2 x b-F 2 f a=B f+C*b+A*(1-a) := by rw [e,e,id]; dsimp only [A,C]; ring
    have bound (a b : ℝ) (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :=
      show max (B f) (T f/5)≤cost f a b from by
        let y:=F 2 x b-F 2 f a; let z:=F 3 x b-F 3 f a
        have yy : y≤cost f a b := (le_abs_self _).trans (le_max_left ..)
        have zz : -z≤cost f a b := (neg_le_abs _).trans (le_max_right ..)
        have g:=curve f a b; change 3*y-2*z=T f at g; apply max_le
        · change _≤max |y| |z|; have key:=affine a b; change y=_ at key
          linarith only [key,yy,mul_nonneg cp hb.1,mul_nonneg ap (sub_nonneg.mpr ha.2)]
        · linarith only [yy,zz,g]
    refine ⟨fun a ha b hb=>bound a b ha hb,?_⟩
    let v:=max (B f) (T f/5)
    have ts : T f≤3*s/2 := by
      dsimp [T,M]
      nlinarith only [mul_nonneg sp.le (sq_nonneg (f-mid)),pow_pos sp 3]
    have tb : B f≤T f := by
      dsimp only [B,T,M,L,mid]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2))
          (by norm_num : (0:ℝ)≤2),
        mul_nonneg hf.1 (sq_nonneg (1-f)),show x=f+s from rfl,
        show x^2*(1-x)=(f+s)^2*(1-(f+s)) from rfl]
    have tn : 0≤T f := by
      have eq : T f=s*(f*(1-f)+x*(1-x)+f*(1-x)+x*(1-f)+f*(1-f)+x*(1-x)) := by
        dsimp only [T,x,M,mid]; ring
      rw [eq]; apply mul_nonneg sp.le; have uf : 0≤1-f := by linarith [hf.2]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hf.1 uf) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)))
        (mul_nonneg hf.1 (sub_nonneg.mpr hx.2))) (mul_nonneg hx.1 uf))
        (mul_nonneg hf.1 uf)) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    have range : s≤B f+(A+C) := by
      rw [id]; change s≤x^2-f^2-A+(A+2*x*(1-x))
      dsimp only [x] at hx ⊢
      nlinarith only [mul_nonneg hf.1 (by linarith [hf.2] : 0≤1-f),
        mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    have p : 0<A+C := by
      by_contra! bad; have h0 : C=0 := by linarith
      have x0 : 0<x := by dsimp [x]; linarith [hf.1]
      have x1 : x=1 := by
        by_contra ne; dsimp only [C] at h0
        nlinarith only [h0,mul_pos x0 (sub_pos.mpr (lt_of_le_of_ne hx.2 ne))]
      have f0 : 0<f := by dsimp only [x] at x1; linarith
      have af:=mul_pos (show 0<2*f by linarith) (show 0<1-f by linarith [hf.2])
      change 0<A at af; linarith
    let z:=(v-B f)/(A+C); have zv : z*(A+C)=v-B f := div_mul_cancel₀ _ p.ne'
    have z0 : 0≤z := div_nonneg (sub_nonneg.mpr (le_max_left ..)) p.le
    have z1 : z≤1 := (div_le_one p).mpr (by
      have q : v≤B f+(A+C) := max_le (by linarith) (by linarith); linarith)
    have one : F 2 x z-F 2 f (1-z)=v := by rw [affine]; linarith only [zv]
    let y:=F 3 x z-F 3 f (1-z); have id3:=curve f (1-z) z; change 3*(_-_)-2*y=_ at id3
    change 3*(F 2 x z-F 2 f (1-z))-2*y=_ at id3; rw [one] at id3
    have t5 : T f/5≤v := le_max_right ..; have vt : v≤T f := max_le tb (by linarith)
    have nv : 0≤v := by linarith
    refine ⟨1-z,⟨by linarith,by linarith⟩,z,⟨z0,z1⟩,?_⟩
    change max |F 2 x z-F 2 f (1-z)| |y|=v; rw [one,abs_of_nonneg nv,max_eq_left]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let z:=(M-5*L)/(10+6*s); have ze : z*(10+6*s)=M-5*L := div_mul_cancel₀ _ d2.ne'
  have we : W*(5+3*s)=M+3*s*L := div_mul_cancel₀ _ dp.ne'
  have cross : L+2*z=W := by apply mul_right_cancel₀ dp.ne'; linear_combination ze-we
  have also : M-6*s*z=5*W := by linear_combination -ze+5*cross
  have lower f : max L W≤max (B f) (T f/5) := by
    have left:=le_max_left (B f) (T f/5); have right:=le_max_right (B f) (T f/5)
    apply max_le (by dsimp [B] at left; linarith [sq_nonneg (f-mid)])
    apply (le_of_mul_le_mul_right _ dp); dsimp only [B] at left; dsimp only [T] at right
    nlinarith only [we,right,mul_le_mul_of_nonneg_right left (by linarith : 0≤3*s)]
  have mp : 0≤mid := by dsimp [mid]; linarith
  have zcap : z≤mid^2 := by
    apply (div_le_iff₀ d2).mpr; dsimp only [mid,M,L]; nlinarith only [sq_pos_of_pos sp,pow_pos sp 3]
  have qc : Q≤mid^2 := max_le (sq_nonneg _) zcap
  have qq : 0≤Q := le_max_left ..; let f:=mid+Real.sqrt Q
  have sqr:=Real.sq_sqrt qq; have sf : Real.sqrt Q≤mid := (Real.sqrt_le_iff).mpr ⟨mp,qc⟩
  have hf : f∈Icc (0:ℝ) (1-s) := ⟨by dsimp [f]; positivity,by dsimp only [f,mid] at *; linarith⟩
  have sqf : (f-mid)^2=Q := by dsimp only [f]; simpa using sqr
  have val : max (B f) (T f/5)=max L W := by
    apply le_antisymm _ (lower _); dsimp only [B,T]; rw [sqf]; rcases le_total z 0 with e|e
    · rw [show Q=0 from max_eq_left e]; apply max_le
      · linarith [le_max_left L W]
      · nlinarith only [also,mul_nonpos_of_nonneg_of_nonpos sp.le e,le_max_right L W]
    · rw [show Q=z from max_eq_right e,cross,also]; simp
  obtain ⟨a,ha,b,hb,eq⟩:=(localMin f hf).2; refine ⟨⟨f,hf,a,ha,b,hb,eq.trans val⟩,?_⟩
  intro x hx a ha b hb; have l:= (localMin _ hx).1 a ha b hb; refine ⟨(lower _).trans l,?_⟩
  intro win; rw [win] at l; have A:=(le_max_left (B x) (T x/5)).trans l
  have C:=(le_max_right (B x) (T x/5)).trans l; dsimp only [B] at A; dsimp only [T] at C
  rcases le_total z 0 with e|e
  · rw [show Q=0 from max_eq_left e]; rw [max_eq_left (by linarith only [cross,e])] at A
    linarith only [A,sq_nonneg (x-mid)]
  · rw [show Q=z from max_eq_right e]; rw [max_eq_right (by linarith only [cross,e])] at A C
    by_contra ne; rcases lt_or_gt_of_ne ne with lt|gt
    · nlinarith only [C,also,mul_pos sp (sub_pos.mpr lt)]
    · linarith only [A,cross,gt]

end InformationTheory
