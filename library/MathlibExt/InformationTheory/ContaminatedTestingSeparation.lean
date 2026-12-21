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

/-- **Full robust ROC for two Bernoulli rows under independent contamination budgets.**
A test rejects the null hypothesis with probabilities $x,y$ on zero and one. Each model
independently replaces a fixed fraction of its law by an arbitrary law on bits. Put $A=(1-e)p+e$
and $B=(1-f)q$, where $p<q$ are the clean one-probabilities. When $A<B$, the best guaranteed
power at worst-case size $s$ is the broken line through $(0,0),(A,B),(1,1)$. When $A\ge B$, it is
$s$ at every size. The stated worst-case size and power are attained by contaminating laws.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.31, p. 338 (robust binary testing).
Proved here: the contamination-specific operating curve and its attaining tests.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem contaminated_testing_separation (p q e f s : ℝ) (hp : 0 < p) (pq : p < q)
    (hq : q < 1) (he : e ∈ Set.Ico 0 1) (hf : f ∈ Set.Ico 0 1) (hs : s ∈ Set.Icc 0 1) :
    let m := fun (t x y : ℝ) => (1-t)*x+t*y
    let F := fun x y => (1-e)*m p x y+e*max x y
    let G := fun x y => (1-f)*m q x y+f*min x y
    let A := (1-e)*p+e
    let B := (1-f)*q
    let V := if B≤A then s else if s≤A then s*B/A else 1-(1-s)*(1-B)/(1-A)
    (∀ x y, IsGreatest ((fun u => (1-e)*m p x y+e*m u x y) '' Set.Icc (0:ℝ) 1) (F x y) ∧
      IsLeast ((fun u => (1-f)*m q x y+f*m u x y) '' Set.Icc (0:ℝ) 1) (G x y)) ∧
      IsGreatest {v | ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,F x y≤s ∧ G x y=v} V := by
  intro m F G A B V
  have mm t (ht : t ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) : min x y ≤ m t x y ∧ m t x y ≤ max x y := by
    dsimp only [m]; rcases le_total x y with h|h <;> simp [h] <;> constructor <;>
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  have extrem (x y : ℝ) :
      IsGreatest ((fun u => (1-e)*m p x y+e*m u x y) '' Set.Icc (0:ℝ) 1) (F x y) ∧
      IsLeast ((fun u => (1-f)*m q x y+f*m u x y) '' Set.Icc (0:ℝ) 1) (G x y) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rcases le_total x y with h|h
      · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [F,m,h]⟩
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [F,m,h]⟩
    · rintro _ ⟨t,ht,rfl⟩; exact add_le_add_right (mul_le_mul_of_nonneg_left (mm t ht x y).2 he.1) _
    · rcases le_total x y with h|h
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [G,m,h]⟩
      · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [G,m,h]⟩
    · rintro _ ⟨t,ht,rfl⟩; exact add_le_add_right (mul_le_mul_of_nonneg_left (mm t ht x y).1 hf.1) _
  have ap : 0<A := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he.2) hp) he.1
  have al : A<1 := by
    dsimp [A]; nlinarith only [mul_pos (sub_pos.mpr he.2) (sub_pos.mpr (pq.trans hq))]
  have bp : 0<B := mul_pos (sub_pos.mpr hf.2) (hp.trans pq)
  have bl : B<1 := by dsimp [B]; nlinarith only [hq,mul_nonneg hf.1 (hp.trans pq).le]
  have inc x y (h : x≤y) : F x y=x+A*(y-x) ∧ G x y=x+B*(y-x) := by
    dsimp [F,G,m,A,B]; rw [max_eq_right h,min_eq_left h]; constructor <;> ring
  have rev x y (h : y≤x) : G x y≤F x y := by
    dsimp [F,G,m]; rw [min_eq_right h,max_eq_left h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr pq.le) (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg he.1 hp.le) (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg hf.1 (sub_nonneg.mpr hq.le)) (sub_nonneg.mpr h)]
  refine ⟨extrem,?_⟩; by_cases flat : B≤A
  · rw [show V=s by simp [V,flat]]; refine ⟨⟨s,hs,s,hs,?_,?_⟩,?_⟩
    · rw [(inc s s le_rfl).1]; simp
    · rw [(inc s s le_rfl).2]; simp
    · rintro _ ⟨x,_,y,_,size,rfl⟩; apply le_trans _ size; rcases le_total x y with h|h
      · rw [(inc _ _ h).1,(inc _ _ h).2]
        exact add_le_add_right (mul_le_mul_of_nonneg_right flat (sub_nonneg.mpr h)) _
      · exact rev x y h
  · have ab := lt_of_not_ge flat; by_cases small : s≤A
    · rw [show V=s*B/A by simp [V,flat,small]]
      have y : s/A ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ap.le,(div_le_one ap).mpr small⟩
      refine ⟨⟨0,⟨le_rfl,zero_le_one⟩,s/A,y,?_,?_⟩,?_⟩
      · rw [(inc _ _ y.1).1]; field_simp; simp
      · rw [(inc _ _ y.1).2]; ring
      · rintro _ ⟨x,hx,y,_,size,rfl⟩; apply (le_div_iff₀ ap).mpr; rcases le_total x y with h|h
        · rw [(inc _ _ h).1] at size; rw [(inc _ _ h).2]
          nlinarith only [mul_le_mul_of_nonneg_right size bp.le,
            mul_nonneg hx.1 (sub_nonneg.mpr ab.le)]
        · exact (mul_le_mul_of_nonneg_right ((rev _ _ h).trans size) ap.le).trans
            (mul_le_mul_of_nonneg_left ab.le hs.1)
    · have den := sub_pos.mpr al; let x := (s-A)/(1-A)
      have xx : x ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge small)) den.le,
        (div_le_one den).mpr (by linarith only [hs.2])⟩
      rw [show V=1-(1-s)*(1-B)/(1-A) by simp [V,flat,small]]
      refine ⟨⟨x,xx,1,⟨zero_le_one,le_rfl⟩,?_,?_⟩,?_⟩
      · rw [(inc _ _ xx.2).1]; apply le_of_eq; dsimp only [x]; field_simp [den.ne']; ring
      · rw [(inc _ _ xx.2).2]; dsimp only [x]; field_simp [den.ne']; ring
      · rintro _ ⟨u,hu,v,hv,size,rfl⟩; rw [le_sub_comm,div_le_iff₀ den]
        rcases le_total u v with h|h
        · rw [(inc _ _ h).1] at size; rw [(inc _ _ h).2]
          nlinarith only [mul_le_mul_of_nonneg_right size (sub_pos.mpr bl).le,
            mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr ab.le)]
        · have le := (rev _ _ h).trans size
          nlinarith only [mul_le_mul_of_nonneg_right le den.le,
            mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ab.le)]

end InformationTheory
