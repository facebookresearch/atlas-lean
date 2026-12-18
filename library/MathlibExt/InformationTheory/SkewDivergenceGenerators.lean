/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Set MathlibExt.InformationTheory.FDivergence

/-- **Convex generators for skew and reversed divergences.**
Let $P,Q$ be strictly positive laws on a finite alphabet and let $0\le t\le1$. Put
$R=(1-t)Q+tP$. If $f$ is convex on positive reals and $f(1)=0$, the generators for
$D_f(R\Vert Q)$ and $D_f(P\Vert R)$ relative to the original pair $(P,Q)$ are respectively
$f(1-t+tx)$ and $(1-t+tx)f(x/(1-t+tx))$. They are convex on positive reals and vanish at
one. Reversing the laws gives the convex generator $x f(1/x)$. The divergence convention is
$D_f(P\Vert Q)=\sum_i Q_i f(P_i/Q_i)$. The identities also hold for unnormalized positive
weights.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1, Remark 7.3, p. 117, identifies both mixture divergences as
f-divergences and gives the reversed generator. This formalization exhibits the two mixture
generators and verifies their properties and all three identities for positive weights without
normalization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem skew_divergence_generators {X : Type*} [Fintype X] (P Q : X → ℝ)
    (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ioi 0) f)
    (f1 : f 1 = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let m := fun x : ℝ => 1-t+t*x
    let R := fun i => (1-t)*Q i+t*P i
    let a := fun x => f (m x)
    let b := fun x => m x*f (x/m x)
    let c := fun x => x*f (1/x)
    (ConvexOn ℝ (Ioi 0) a ∧ ConvexOn ℝ (Ioi 0) b ∧ ConvexOn ℝ (Ioi 0) c) ∧
      (a 1=0 ∧ b 1=0 ∧ c 1=0) ∧ fDiv f R Q = fDiv a P Q ∧
      fDiv f P R = fDiv b P Q ∧ fDiv f Q P = fDiv c P Q := by
  intro m R a b c
  have pos x (hx : 0<x) : 0<m x := by
    rcases lt_or_eq_of_le ht.2 with h|h
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg ht.1 hx.le)
    · simp [m,h,hx]
  have aff s u x y (ss : s+u=1) : m (s*x+u*y) = s*m x+u*m y := by
    dsimp [m]; linear_combination (t-1)*ss
  have perspective (k l : ℝ → ℝ) (kpos : ∀ x, 0<x → 0<k x) (lpos : ∀ x, 0<x → 0<l x)
      (ka : ∀ s u x y : ℝ, s+u=1 → k (s*x+u*y)=s*k x+u*k y)
      (la : ∀ s u x y : ℝ, s+u=1 → l (s*x+u*y)=s*l x+u*l y) :
      ConvexOn ℝ (Ioi (0:ℝ)) (fun x => k x*f (l x/k x)) := by
    refine ⟨convex_Ioi _,?_⟩; intro x hx y hy s u hs hu ss
    have z : 0<s*k x+u*k y := by
      by_cases q : s=0
      · have one : u=1 := by linarith
        simpa [q,one] using kpos y hy
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm q)) (kpos x hx))
          (mul_nonneg hu (kpos y hy).le)
    let d := s*k x+u*k y
    have uu : s*k x/d+u*k y/d=1 := by rw [← add_div]; exact div_self z.ne'
    have h := hf.2 (div_pos (lpos _ hx) (kpos _ hx)) (div_pos (lpos _ hy) (kpos _ hy))
      (div_nonneg (mul_nonneg hs (kpos _ hx).le) z.le)
      (div_nonneg (mul_nonneg hu (kpos _ hy).le) z.le) uu
    simp only [smul_eq_mul] at h ⊢; rw [ka _ _ _ _ ss,la _ _ _ _ ss]
    have eq : s*k x/d*(l x/k x)+u*k y/d*(l y/k y) = (s*l x+u*l y)/d := by
      field_simp [(kpos x hx).ne',(kpos y hy).ne',z.ne']
    rw [eq] at h; have h' := mul_le_mul_of_nonneg_left h z.le
    convert h' using 1; field_simp [show d ≠ 0 from z.ne']
  have ca : ConvexOn ℝ (Ioi 0) a := by
    refine ⟨convex_Ioi _,?_⟩; intro x hx y hy s u hs hu ss
    simpa only [a,smul_eq_mul,aff _ _ _ _ ss] using hf.2 (pos x hx) (pos y hy) hs hu ss
  have cb := perspective m id pos (fun _ hx => hx) aff (by intros; rfl)
  have cc := perspective id (fun _ => 1) (fun _ hx => hx) (by intros; norm_num) (by intros; rfl)
    (by intro s u x y ss; simpa using ss.symm)
  have rm i : R i = Q i*m (P i/Q i) := by dsimp [R,m]; field_simp [(hq i).ne']
  have mm i := pos _ (div_pos (hp i) (hq i))
  refine ⟨⟨ca,cb,cc⟩,by simp [a,b,c,m,f1],?_,?_,?_⟩
  · apply sum_congr rfl; intro i _; dsimp only [a]; rw [rm,mul_div_cancel_left₀ _ (hq i).ne']
  · apply sum_congr rfl; intro i _; dsimp only [b]; rw [rm,div_mul_eq_div_div]; ring
  · apply sum_congr rfl; intro i _; dsimp only [c]
    rw [← mul_assoc,mul_div_cancel₀ _ (hq i).ne']; simp [div_eq_mul_inv,mul_comm]

end InformationTheory
