/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem lowerContact {I : Type*} [Fintype I] (x w : I → ℝ)
    (o i j : I) (a : ℝ) (pa : 0 < a) (x0 : x o = 0) (x1 : x i = a) (x2 : x j = a + 1)
    (px : ∀ t, 0 ≤ x t) (gap : ∀ t, 0 ≤ (x t - a) * (x t - (a + 1))) (pw : ∀ t, 0 ≤ w t)
    (norm : ∑ t, w t = 1) :
    let m := ∑ t,w t*x t; let v := ∑ t,w t*(x t)^2
    let L := (2*a+1)*v-a*(a+1)*m
    a*m≤v → v≤(a+1)*m → ∃ z : I → ℝ,(∀ t,0≤z t) ∧ (∑ t,z t)=1 ∧ (∑ t,z t*x t)=m ∧
      (∑ t,z t*(x t)^2)=v ∧ (∑ t,z t*(x t)^3)=L ∧
      ∀ y : I → ℝ,(∀ t,0≤y t) → (∑ t,y t*x t)=m → (∑ t,y t*(x t)^2)=v → L≤∑ t,y t*(x t)^3 := by
  classical
  intro m v L lo hi; have pb : 0<a+1 := by positivity
  let b := ((a+1)*m-v)/a; let c := (v-a*m)/(a+1)
  have eb : b*a=(a+1)*m-v := div_mul_cancel₀ _ pa.ne'
  have ec : c*(a+1)=v-a*m := div_mul_cancel₀ _ pb.ne'
  have E := sum_nonneg (s := univ) fun t _ => mul_nonneg (pw t) (gap t)
  have id t : w t*((x t-a)*(x t-(a+1)))=w t*(x t)^2-(2*a+1)*(w t*x t)+(a*(a+1))*w t := by ring
  simp_rw [id] at E; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,norm] at E
  change 0≤v-(2*a+1)*m+a*(a+1)*1 at E
  have d : 0≤1-b-c := by
    apply nonneg_of_mul_nonneg_left (b := a*(a+1)) _ (mul_pos pa pb)
    nlinarith only [E,show (1-b-c)*(a*(a+1))=v-(2*a+1)*m+a*(a+1) by
      linear_combination -(a+1)*eb-a*ec]
  let z := fun t => (if o=t then 1-b-c else 0)+(if i=t then b else 0)+(if j=t then c else 0)
  have formula (f : I → ℝ) : (∑ t,z t*f t)=(1-b-c)*f o+b*f i+c*f j := by
    simp [z,add_mul,ite_mul,sum_add_distrib]
  have nonneg t : 0≤z t := by
    have bp : 0≤b := div_nonneg (sub_nonneg.mpr hi) pa.le
    have cp : 0≤c := div_nonneg (sub_nonneg.mpr lo) pb.le; dsimp only [z]; split_ifs <;> linarith
  refine ⟨z,nonneg,?_,?_,?_,?_,?_⟩
  · have f := formula (fun _ => 1); simp only [mul_one] at f; linarith only [f]
  · rw [formula,x0,x1,x2]; linear_combination eb+ec
  · rw [formula,x0,x1,x2]; linear_combination a*eb+(a+1)*ec
  · rw [formula,x0,x1,x2]; dsimp only [L]; linear_combination a^2*eb+(a+1)^2*ec
  · intro y py u h
    have g := sum_nonneg (s := univ) fun t _ => mul_nonneg (py t) (mul_nonneg (px t) (gap t))
    have eq t : y t*(x t*((x t-a)*(x t-(a+1))))=
        y t*(x t)^3-(2*a+1)*(y t*(x t)^2)+a*(a+1)*(y t*x t) := by ring
    simp_rw [eq] at g; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,u,h] at g
    dsimp only [L]; linarith only [g]

/-- **Finite exchangeable count laws have a sharp third-moment interval at fixed pair readings.**
On the integer grid from zero through $N$, keep the mean and second count moment of a
feasible law. Bracket the size-biased mean by two adjacent positive sites and do the
same for the reflected count. Assume both brackets are strict. The finite-grid lower
end exceeds the continuous moment bound, also for the reflection. The brackets bound the third
moment; every intermediate value is attained. For $N\ge 3$ exchangeable bits, the probability
that three distinct sampled bits are all successes is an affine function of this moment
when the lower moments are fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes uniform sampling within a Hamming
layer. The fixed finite-panel extension bounds, without assuming independent bits, are proved
here. -/
theorem finite_panel_third_moment_band (N : ℕ) (w : Fin (N + 1) → ℝ) (j k : Fin N)
    (pp : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) (pj : 0 < j.val) (pk : 0 < k.val) :
    let X := fun i : Fin (N+1) => (i.val:ℝ); let Y := fun i => (N:ℝ)-X i
    let M := fun (v : Fin (N+1) → ℝ) (f : Fin (N+1) → ℝ) => ∑ i,v i*f i
    let m := M w X; let v := M w (fun i => (X i)^2); let n := M w Y; let u := M w (fun i => (Y i)^2)
    let L := fun (a m v : ℝ) => (2*a+1)*v-a*(a+1)*m
    j.val*m<v → v<(j.val+1)*m → k.val*n<u → u<(k.val+1)*n →
      v^2<m*L j.val m v ∧ u^2<n*L k.val n u ∧ ∀ s : ℝ,
      (∃ q : Fin (N+1) → ℝ,(∀ i,0≤q i) ∧ (∑ i,q i)=1 ∧ M q X=m ∧ M q (fun i => (X i)^2)=v ∧
        M q (fun i => (X i)^3)=s) ↔ s∈Icc (L j.val m v) ((N:ℝ)^3-3*N^2*m+3*N*v-L k.val n u) := by
  intro X Y M m v n u L jl jh kl kh
  have skirt (i j : ℕ) : 0≤((i:ℝ)-j)*(i-(j+1)) := by
    rcases le_or_gt i j with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))
        (sub_nonpos.mpr (by exact_mod_cast (show i≤j+1 by omega)))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
        (sub_nonneg.mpr (by exact_mod_cast h))
  have rev i : Y i=X (Fin.rev i) := by
    dsimp only [Y,X,Fin.rev]; push_cast [Nat.cast_sub (by omega : i.val≤N)]; ring
  obtain ⟨l,pl,sl,ml,vl,tl,lower⟩ := lowerContact X w 0 j.castSucc j.succ j.val
    (by exact_mod_cast pj) (by simp [X]) rfl (by simp [X]) (by intro i; dsimp [X]; positivity)
    (fun i => skirt i.val j.val) pp norm jl.le jh.le
  obtain ⟨h,ph,sh,mh,vh,th,upper⟩ := lowerContact Y w (Fin.last N) k.castSucc.rev k.succ.rev k.val
    (by exact_mod_cast pk) (by simp [Y,X]) (by rw [rev,Fin.rev_rev]; rfl)
    (by rw [rev,Fin.rev_rev]; simp [X]) (fun i => by rw [rev]; dsimp [X]; positivity)
    (fun i => by rw [rev]; exact skirt _ _) pp norm kl.le kh.le
  have R (q : Fin (N+1) → ℝ) (s : ∑ i,q i=1) : M q Y=N-M q X ∧
      M q (fun i => (Y i)^2)=N^2-2*N*M q X+M q (fun i => (X i)^2) ∧
      M q (fun i => (Y i)^3)=N^3-3*N^2*M q X+3*N*M q (fun i => (X i)^2)-M q (fun i => (X i)^3) := by
    dsimp only [M,Y]
    constructor
    · simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,s,one_mul]
    · constructor
      · have e i : q i*((N:ℝ)-X i)^2=q i*N^2-2*N*(q i*X i)+q i*(X i)^2 := by ring
        simp_rw [e]; rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,s]; ring
      · have e i : q i*((N:ℝ)-X i)^3=
          q i*N^3-3*N^2*(q i*X i)+3*N*(q i*(X i)^2)-q i*(X i)^3 := by ring
        simp_rw [e]
        rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,←mul_sum,s]; ring
  have wh := R w norm; have rh := R h sh
  change M h Y=n at mh; change M h (fun i => (Y i)^2)=u at vh
  have hx : M h X=m := by linarith only [rh.1,wh.1,mh]
  have hv : M h (fun i => (X i)^2)=v := by rw [hx] at rh; linarith only [rh.2.1,wh.2.1,vh]
  let U := (N:ℝ)^3-3*N^2*m+3*N*v-L k.val n u
  have hu : M h (fun i => (X i)^3)=U := by
    dsimp only [U]; rw [hx,hv] at rh; linarith only [rh.2.2,th]
  have tighten (a m v : ℝ) (l : a*m<v) (h : v<(a+1)*m) : v^2<m*L a m v := by
    dsimp only [L]; nlinarith only [mul_pos (sub_pos.mpr l) (sub_pos.mpr h)]
  refine ⟨tighten _ _ _ jl jh,tighten _ _ _ kl kh,?_⟩; intro s; constructor
  · rintro ⟨q,pq,sq,mq,vq,eq⟩; have rq := R q sq; rw [mq,vq,eq] at rq
    have yq : M q Y=n := by linarith only [rq.1,wh.1]
    have yv : M q (fun i => (Y i)^2)=u := by linarith only [rq.2.1,wh.2.1]
    exact ⟨eq ▸ lower q pq mq vq,by linarith only [upper q pq yq yv,rq.2.2]⟩
  · intro e; let D := L j.val m v
    by_cases same : D=U
    · refine ⟨l,pl,sl,ml,vl,?_⟩; linarith only [tl,e.1,e.2,same]
    · have lt : D<U := lt_of_le_of_ne (e.1.trans e.2) same; let t := (s-D)/(U-D)
      have t0 : 0≤t := div_nonneg (sub_nonneg.mpr e.1) (sub_nonneg.mpr lt.le)
      have t1 : t≤1 := (div_le_one (sub_pos.mpr lt)).mpr (by linarith only [e.2])
      let q := fun i => (1-t)*l i+t*h i
      have mix f : M q f=(1-t)*M l f+t*M h f := by
        dsimp only [M,q]; simp_rw [add_mul,mul_assoc]; rw [sum_add_distrib,←mul_sum,←mul_sum]
      refine ⟨q,fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (pl i))
        (mul_nonneg t0 (ph i)),?_,?_,?_,?_⟩
      · dsimp only [q]; rw [sum_add_distrib,←mul_sum,←mul_sum,sl,sh]; ring
      · rw [mix,show M l X=m from ml,hx]; ring
      · rw [mix,show M l (fun i => (X i)^2)=v from vl,hv]; ring
      · rw [mix,show M l (fun i => (X i)^3)=D from tl,hu]
        have id := div_mul_cancel₀ (s-D) (sub_pos.mpr lt).ne'
        change t*(U-D)=s-D at id; linear_combination id

end MathlibExt.Probability
