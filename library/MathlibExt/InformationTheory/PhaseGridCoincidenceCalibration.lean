/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory Set

/-- **Doubling a randomly shifted time grid exposes a sharp blind range for coincidence data.**
A nonnegative separation is uniform on $[0,s]$. An independently available detector with
positive activity $p\le1$ records a coincidence if both times lie in the same grid bin. Its
phase is uniform within a bin and independent of the separation. The two coincidence
probabilities at widths one and two identify both the span and the activity when $0<s<2$.
For $s\ge2$ they depend only on $p/s$: all feasible spans at least two with that same ratio
give the same pair. Even here $s=2$, $p=1$ is uniquely identified: $q/t=1/2$, $t\ge2$ and
$q\le1$ force $t=2$, $q=1$. Shape and activity are held fixed between the two measurements.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a question about independent uniform
draws. Proved here: the exact two-grid ambiguity for uniformly separated event times.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem phase_grid_coincidence_calibration (s t p q : ℝ) (sp : 0 < s) (tp : 0 < t)
    (pp : 0 < p) :
    let F := fun a d w : ℝ => a/d*(∫ u in (0:ℝ)..(min d w),1-u/w)
    (F p s 1=F q t 1 ∧ F p s 2=F q t 2) ↔
      (s=t ∧ p=q) ∨ (2≤s ∧ 2≤t ∧ p/s=q/t) := by
  intro F
  let f := fun d w : ℝ => if d≤w then 1-d/(2*w) else w/(2*d)
  have form a d w (dp : 0<d) (wp : 0<w) : F a d w=a*f d w := by
    dsimp only [F,f]; simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun u : ℝ => u*w⁻¹)).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_id]
    by_cases h : d≤w
    · rw [min_eq_left h]; simp only [h,ite_true,sub_zero,zero_pow (by decide : 2≠0),smul_eq_mul]
      field_simp
    · rw [min_eq_right (le_of_not_ge h)]
      simp only [h,ite_false,sub_zero,zero_pow (by decide : 2≠0),smul_eq_mul]; field_simp; ring
  have pos d (dp : 0<d) : 0<f d 1 := by
    dsimp only [f]; split_ifs with h
    · linarith only [h]
    · positivity
  let A := fun d : ℝ => (4-d)/(4-2*d)
  let B := fun d : ℝ => 2*d-d^2/2
  let R := fun d => f d 2/f d 1
  have r₁ d (dp : 0<d) (hi : d≤1) : R d=A d := by
    dsimp only [R,A,f]; rw [ite_eq_left hi,ite_eq_left (by linarith only [hi] : d≤2)]
    have nz : 0<4-2*d := by linarith only [hi]
    have t : 0<1-d/(2*1) := by linarith only [hi]
    apply (div_eq_div_iff t.ne' nz.ne').mpr; ring
  have r₂ d (lo : 1≤d) (hi : d≤2) : R d=B d := by
    rcases lo.lt_or_eq with lt|eq
    · dsimp only [R,B,f]; rw [ite_eq_right lt.not_ge,ite_eq_left hi]
      have dp : 0<d := by linarith only [lo]
      field_simp
    · rw [←eq,r₁ 1 (by norm_num) le_rfl]; dsimp only [A,B]; norm_num
  have r₃ d (lo : 2≤d) : R d=2 := by
    rcases lo.lt_or_eq with lt|eq
    · dsimp only [R,f]; rw [ite_eq_right lt.not_ge,ite_eq_right (by linarith only [lt] : ¬d≤1)]
      have dp : 0<d := by linarith only [lo]
      field_simp
    · rw [←eq,r₂ 2 (by norm_num) le_rfl]; dsimp only [B]; norm_num
  have a₁ x y (xy : x<y) (yu : y≤1) : A x<A y := by
    dsimp only [A]; rw [div_lt_div_iff₀ (by linarith only [xy,yu]) (by linarith only [yu])]
    linarith only [xy]
  have a₂ x y (xy : x<y) (yu : y≤2) : B x<B y := by
    dsimp only [B]
    nlinarith only [mul_pos (sub_pos.mpr xy) (show 0<4-y-x by linarith only [xy,yu])]
  have rise x y (xp : 0<x) (xy : x<y) (cut : x<2) : R x<R y := by
    by_cases up : y≤1
    · rw [r₁ x xp (xy.le.trans up),r₁ y (xp.trans xy) up]; exact a₁ _ _ xy up
    have yl := lt_of_not_ge up
    have before (xl : x≤1) : R x≤B 1 := by
      rw [r₁ _ xp xl]; have e : A 1=B 1 := by dsimp only [A,B]; norm_num
      rcases xl.lt_or_eq with x₁|x₁
      · exact (a₁ _ _ x₁ le_rfl).le.trans_eq e
      · rw [x₁,e]
    by_cases top : y≤2
    · rw [r₂ y yl.le top]; rcases le_total x 1 with l|l
      · exact (before l).trans_lt (a₂ _ _ yl top)
      · rw [r₂ _ l cut.le]; exact a₂ _ _ xy top
    · rw [r₃ _ (le_of_not_ge top)]; have e : B 2=2 := by dsimp only [B]; norm_num
      rw [←e]; rcases le_total x 1 with l|l
      · exact (before l).trans_lt (a₂ _ _ (by norm_num) le_rfl)
      · rw [r₂ _ l cut.le]; exact a₂ _ _ cut le_rfl
  have long d (hi : 2≤d) : f d 1=1/(2*d) := by
    dsimp only [f]; rw [ite_eq_right (by linarith only [hi] : ¬d≤1)]
  rw [form _ _ _ sp zero_lt_one,form _ _ _ tp zero_lt_one,form _ _ _ sp (by norm_num),form _ _ _
    tp (by norm_num)]
  constructor
  · rintro ⟨one,two⟩; have ratio : R s=R t := by
      dsimp only [R]; apply (div_eq_div_iff (pos _ sp).ne' (pos _ tp).ne').mpr
      have a := congrArg (fun x : ℝ => x*f t 1) two; have b := congrArg (fun x : ℝ => x*f t 2) one
      apply (mul_left_cancel₀ pp.ne'); linarith only [a,b]
    by_cases eq : s=t
    · subst t; exact Or.inl ⟨rfl,mul_right_cancel₀ (pos _ sp).ne' one⟩
    · right; have eq' : 2≤s ∧ 2≤t := by
        rcases lt_or_gt_of_ne eq with lt|lt
        · have h : 2≤s := le_of_not_gt (fun c => (rise _ _ sp lt c).ne ratio)
          exact ⟨h,h.trans lt.le⟩
        · have h : 2≤t := le_of_not_gt (fun c => (rise _ _ tp lt c).ne ratio.symm)
          exact ⟨h.trans lt.le,h⟩
      refine ⟨eq'.1,eq'.2,?_⟩; rw [long _ eq'.1,long _ eq'.2] at one; field_simp at one ⊢
      linarith only [one]
  · rintro (⟨rfl,rfl⟩|⟨sl,tl,a⟩)
    · exact ⟨rfl,rfl⟩
    · have one : p*f s 1=q*f t 1 := by
        rw [long _ sl,long _ tl]; field_simp at a ⊢; linarith only [a]
      have b := (div_eq_iff (pos s sp).ne').mp (r₃ s sl)
      have c := (div_eq_iff (pos t tp).ne').mp (r₃ t tl)
      exact ⟨one,by rw [b,c]; linarith only [one]⟩

end InformationTheory
