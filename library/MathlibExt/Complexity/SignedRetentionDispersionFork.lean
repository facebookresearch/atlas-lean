/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three replicated parity dispersions leave two reflected noise-level fits or just one.**
A hidden bit-noise retention takes two real values $-1<a<0<b<1$. Replicates share the
retention with unknown probability in $(0,1]$ and otherwise draw it independently. Supply a
real mean $m$ for the retention and three strictly positive covariance readings $v,w,z$ at
parity degrees one, two and three. For each choice of sign of $s=\sqrt{w/v}$ the candidate
levels are the roots of $t^2-st+s^2-\sqrt{z/v}$. A pair with the stated ordering fits exactly
when $v\le(b-m)(m-a)$ and $a<m<b$. The sharing probability and the mixture weights then have
no residual freedom. Both reflected pairs may fit even at nonzero mean, but a reading above
the smaller variance ceiling excludes one orientation. Equal opposite levels, which give zero
second dispersion, are not included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the stability multiplier for a parity of a
given degree. The inference from three attenuated dispersions is proved here. -/
theorem signed_retention_dispersion_fork (m v w z : ℝ) (pv : 0 < v) (pw : 0 < w) (pz : 0 < z) :
    let fit := fun (a b p r : ℝ) => a∈Ioo (-1:ℝ) 0 ∧ b∈Ioo (0:ℝ) 1 ∧
      p∈Ioo (0:ℝ) 1 ∧ r∈Ioc (0:ℝ) 1 ∧ (1-p)*a+p*b=m ∧
        ∀ k : Fin 3,r*p*(1-p)*(b^(k.val+1)-a^(k.val+1))^2= (![v,w,z] k)
    let s := Real.sqrt (w/v); let t := Real.sqrt (z/v)
    (∀ a b p r : ℝ,fit a b p r ↔ a∈Ioo (-1:ℝ) 0 ∧ b∈Ioo (0:ℝ) 1 ∧
      (a+b=s ∨ a+b= -s) ∧ a*b=s^2-t ∧ m∈Ioo a b ∧ v≤(b-m)*(m-a) ∧
        p=(m-a)/(b-a) ∧ r=v/((b-m)*(m-a))) ∧
      ∀ a b p r A B P R : ℝ,fit a b p r → fit A B P R → a=A ∧ b=B ∨ a= -B ∧ b= -A := by
  intro fit s t
  have sq : s^2=w/v := Real.sq_sqrt (div_pos pw pv).le
  have tq : t^2=z/v := Real.sq_sqrt (div_pos pz pv).le
  have pos : 0<t := Real.sqrt_pos.mpr (div_pos pz pv)
  have one a b p r : fit a b p r ↔ a∈Ioo (-1:ℝ) 0 ∧ b∈Ioo (0:ℝ) 1 ∧
      (a+b=s ∨ a+b= -s) ∧ a*b=s^2-t ∧ m∈Ioo a b ∧ v≤(b-m)*(m-a) ∧
        p=(m-a)/(b-a) ∧ r=v/((b-m)*(m-a)) := by
    constructor
    · rintro ⟨ha,hb,hp,hr,mean,read⟩
      have gap := sub_pos.mpr (ha.2.trans hb.1); have d : p*(b-a)=m-a := by linear_combination mean
      have e : (1-p)*(b-a)=b-m := by linear_combination -mean
      have ma := (mul_pos hp.1 gap).trans_eq d
      have bm := (mul_pos (sub_pos.mpr hp.2) gap).trans_eq e
      have energy : p*(1-p)*(b-a)^2=(b-m)*(m-a) := by rw [←d,←e]; ring
      have f := read 0; have g := read 1; have h := read 2
      change r*p*(1-p)*(b^1-a^1)^2=v at f; rw [pow_one,pow_one] at f
      change r*p*(1-p)*(b^2-a^2)^2=w at g; change r*p*(1-p)*(b^3-a^3)^2=z at h
      have twice : (a+b)^2=w/v := (eq_div_iff pv.ne').mpr (by
        rw [←g,←f]; ring)
      let c := a^2+a*b+b^2
      have pc : 0<c := by
        dsimp only [c]; nlinarith only [sq_nonneg (a+b),sq_pos_of_neg ha.2,sq_pos_of_pos hb.1]
      have cub : c^2=z/v := (eq_div_iff pv.ne').mpr (by rw [←h,←f]; dsimp only [c]; ring)
      have ec := (sq_eq_sq₀ pc.le pos.le).mp (cub.trans tq.symm)
      have f' : r*((b-m)*(m-a))=v := by rw [←energy]; linear_combination f
      refine ⟨ha,hb,sq_eq_sq_iff_eq_or_eq_neg.mp (twice.trans sq.symm),?_,⟨sub_pos.mp ma,
        sub_pos.mp bm⟩,?_,
        (eq_div_iff gap.ne').mpr d,(eq_div_iff (mul_pos bm ma).ne').mpr f'⟩
      · rw [←twice.trans sq.symm,←ec]; dsimp only [c]; ring
      · rw [←f']; simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (mul_pos bm ma).le
    · rintro ⟨ha,hb,hs,prod,hm,less,ep,er⟩
      have gap := sub_pos.mpr (ha.2.trans hb.1); have ma := sub_pos.mpr hm.1
      have bm := sub_pos.mpr hm.2
      have pd := (eq_div_iff gap.ne').mp ep; have rd := (eq_div_iff (mul_pos bm ma).ne').mp er
      have cd : (1-p)*(b-a)=b-m := by linear_combination -pd
      have sq' : (a+b)^2=s^2 := (sq_eq_sq_iff_eq_or_eq_neg).mpr hs
      have third : a^2+a*b+b^2=t := by linear_combination sq'-prod
      have f : r*p*(1-p)*(b-a)^2=v := by rw [←rd,←pd,←cd]; ring
      refine ⟨ha,hb,⟨ep ▸ div_pos ma gap,ep ▸ (div_lt_one gap).mpr (by linarith only [hm.2])⟩,
        ⟨er ▸ div_pos pv (mul_pos bm ma),er ▸ (div_le_one (mul_pos bm ma)).mpr less⟩,
        by linear_combination pd,?_⟩
      intro k; fin_cases k
      · change r*p*(1-p)*(b^1-a^1)^2=v; simpa only [pow_one] using f
      · change r*p*(1-p)*(b^2-a^2)^2=w
        rw [show b^2-a^2=(b-a)*(a+b) by ring,mul_pow,←mul_assoc,f,sq',sq]; field_simp
      · change r*p*(1-p)*(b^3-a^3)^2=z
        rw [show b^3-a^3=(b-a)*(a^2+a*b+b^2) by ring,third,mul_pow,←mul_assoc,f,tq]; field_simp
  refine ⟨one,?_⟩; intro a b p r A B P R qa qb
  obtain ⟨ha,hb,h,eq,_⟩ := (one ..).mp qa; obtain ⟨hA,hB,H,eq',_⟩ := (one ..).mp qb
  have uniq (a b A B : ℝ) (l : a<0) (r : 0<B) (u : a+b=A+B) (v : a*b=A*B) : a=A ∧ b=B := by
    have z := (mul_eq_zero.mp (show (a-A)*(a-B)=0 by linear_combination a*u-v)).resolve_right
      (sub_ne_zero.mpr (l.trans r).ne)
    exact ⟨sub_eq_zero.mp z,by linarith only [u,z]⟩
  rcases h with l|l <;> rcases H with h|h
  · exact Or.inl (uniq _ _ _ _ ha.2 hB.1 (l.trans h.symm) (eq.trans eq'.symm))
  · exact Or.inr (uniq _ _ _ _ ha.2 (neg_pos.mpr hA.2) (by linarith only [l,h])
      (by nlinarith only [eq,eq']))
  · exact Or.inr (uniq _ _ _ _ ha.2 (neg_pos.mpr hA.2) (by linarith only [l,h])
      (by nlinarith only [eq,eq']))
  · exact Or.inl (uniq _ _ _ _ ha.2 hB.1 (l.trans h.symm) (eq.trans eq'.symm))

end MathlibExt.Probability
