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

/-- **Two thresholds identify hidden window length and retain-or-redraw persistence.**
Read a binary threshold indicator through consecutive length-$n+2$ windows of a stationary
retain-or-redraw chain. If the one-site below-threshold chance is $p$ and retention satisfies
$0\le r<1$, then another below-threshold site follows with chance $q=r+(1-r)p$. The window
maximum CDF and its joint CDF with the next window are $pq^{n+1}$ and $pq^{n+2}$. At two
levels with $0<p_0<p_1<1$ these pairs identify $n,r$ and both one-site chances.
One threshold can conceal a length change even when both readouts are given.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.26, p. 214, defines a retained-or-redrawn sample on a
finite alphabet. Joint identification of an unknown sliding-window length and single-site
retention from overlapping maxima is proved here. -/
theorem sticky_window_max_inverse (n : ℕ) (r : ℝ) (p : Bool → ℝ) (hr : r ∈ Set.Ico 0 1)
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (grow : p false < p true) :
    let q := fun u x : ℝ => u+(1-u)*x
    let obs := fun (n : ℕ) (r x : ℝ) => (x*(q r x)^(n+1),x*(q r x)^(n+1+1))
    (∀ m u x,u∈Set.Ico (0:ℝ) 1 → (∀ i,x i∈Set.Ioo (0:ℝ) 1) →
      ((∀ i,obs m u (x i)=obs n r (p i)) ↔ m=n ∧ u=r ∧ x=p)) ∧
      obs 0 (1/3) (1/4)=obs 1 0 (1/2) := by
  intro q obs
  have qb u x (hu : u∈Set.Ico (0:ℝ) 1) (hx : x∈Set.Ioo (0:ℝ) 1) : q u x∈Set.Ioo u 1 := by
    dsimp only [q]; constructor <;> nlinarith only [mul_pos (sub_pos.mpr hu.2) hx.1,
      mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hx.2)]
  have qt : q r (p false)<q r (p true) := by
    dsimp only [q]; linarith only [mul_lt_mul_of_pos_left grow (sub_pos.mpr hr.2)]
  have forbid (Q : Bool → ℝ) (a b : ℝ) (x y : Bool → ℝ) (k : ℕ) (pk : 0<k)
      (box : ∀ i,Q i∈Set.Ioo a 1) (pq : ∀ i,0<Q i) (inc : Q false<Q true) (ha : a<1) (hb : b<1)
      (qx : ∀ i,Q i=q a (x i)) (qy : ∀ i,Q i=q b (y i)) (m : ∀ i,y i=x i*(Q i)^k) : False := by
    let S := fun i => ∑ j∈range k,(Q i)^j
    have pos i : 0<S i := sum_pos (fun j _ => pow_pos (pq i) j) ⟨0,mem_range.mpr pk⟩
    have le : S false≤S true := sum_le_sum (fun j _ => pow_le_pow_left₀ (pq false).le inc.le j)
    have strong := mul_lt_mul_of_pos_right (sub_lt_sub_right inc a) (pos false)
    have weak := mul_le_mul_of_nonneg_left le (sub_pos.mpr (box true).1).le
    have eq i : (1-b)*(1+(Q i-a)*S i)=1-a := by
      have e := qx i; have f := qy i; dsimp only [q] at e f; rw [m] at f
      have geom : S i*(Q i-1)=(Q i)^k-1 := geom_sum_mul _ _
      apply mul_right_cancel₀ (sub_ne_zero.mpr (box i).2.ne)
      linear_combination (1-b)*(Q i-a)*geom + (1-b)*(Q i)^k*e - (1-a)*f
    have gap : (Q false-a)*S false<(Q true-a)*S true := strong.trans_le weak
    linarith only [eq false,eq true,mul_lt_mul_of_pos_left gap (sub_pos.mpr hb)]
  refine ⟨fun m u x hu hx => ⟨?_,?_⟩,by norm_num [obs,q]⟩
  · intro data; let Q := fun i => q r (p i)
    have b0 i : 0<Q i := hr.1.trans_lt (qb _ _ hr (hp i)).1
    have one i := congrArg Prod.fst (data i); have two i := congrArg Prod.snd (data i)
    change ∀ i,x i*(q u (x i))^(m+1)=p i*(Q i)^(n+1) at one
    change ∀ i,x i*(q u (x i))^(m+1+1)=p i*(Q i)^(n+1+1) at two
    have eql i : q u (x i)=Q i := by
      apply mul_left_cancel₀ (mul_pos (hp i).1 (pow_pos (b0 i) (n+1))).ne'
      have e := two i
      rw [pow_succ _ (m+1),pow_succ _ (n+1),←mul_assoc,←mul_assoc,one] at e; exact e
    have raw i := one i; simp_rw [eql] at raw
    have masses i : x i*(Q i)^m=p i*(Q i)^n := by
      apply mul_right_cancel₀ (b0 i).ne'
      simpa only [pow_succ,mul_assoc] using raw i
    have mn : m=n := by
      rcases lt_trichotomy m n with lt|eq|gt
      · exfalso; apply forbid Q r u p x (n-m) (by omega) (fun i => qb _ _ hr (hp i)) b0 qt hr.2 hu.2
          (fun _ => rfl) (fun i => (eql i).symm)
        intro i; apply mul_right_cancel₀ (pow_pos (b0 i) m).ne'; have e := masses i
        rw [show n=n-m+m by omega,pow_add] at e; linarith only [e]
      · exact eq
      · exfalso; apply forbid Q u r x p (m-n) (by omega)
          (fun i => eql i ▸ qb _ _ hu (hx i)) b0 qt hu.2 hr.2
          (fun i => (eql i).symm) (fun _ => rfl)
        intro i; apply mul_right_cancel₀ (pow_pos (b0 i) n).ne'; have e := masses i
        rw [show m=m-n+n by omega,pow_add] at e; linarith only [e]
    subst m; have xp : x=p := funext fun i => mul_right_cancel₀ (pow_pos (b0 i) n).ne' (masses i)
    subst x; have e := eql false; dsimp only [Q,q] at e
    have ur : u=r := by apply mul_right_cancel₀ (sub_pos.mpr (hp false).2).ne'; linear_combination e
    exact ⟨rfl,ur,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact fun _ => rfl

end MathlibExt.Probability
