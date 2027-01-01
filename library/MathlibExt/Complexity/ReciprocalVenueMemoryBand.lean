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
open Real Set

/-- **Balanced reciprocal schedules hide a full interval of positive venue memory.**
In the first contest the two hidden venues give win probabilities $0<a<b<1$; the reciprocal
contest uses $1-b,1-a$. Start each schedule in stationarity, with probability $0<w<1$ for
the more favorable venue and $1-w$ for the other. At each transition, independently retain
the venue with probability $0<r<1$ or redraw independently from this same stationary law.
Emissions are independent conditional on the venues. Read the two means, the adjacent
covariance $C$, and, in the first schedule, the expectation of the product of three consecutive
win indicators, each centred by its stationary mean.
Away from $w=1/2$ these
four numbers fix both rates, frequency, and memory. For complementary means $m,1-m$ with
$0<m<1$ and any $C>0$, possible memories range strictly between $C/\min(m,1-m)^2$ and one.
A mean reading with starting venue odds three to one strictly orders this entire blind interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite samples. The
inverse with hidden persistent venues is proved here. -/
theorem reciprocal_venue_memory_band :
    let ok := fun a b w r : ℝ => 0<a ∧ a<b ∧ b<1 ∧ w∈Ioo (0:ℝ) 1 ∧ r∈Ioo (0:ℝ) 1
    let cov := fun a b w r : ℝ => r*w*(1-w)*(b-a)^2
    let read := fun a b w r => (a+w*(b-a),1-b+w*(b-a),cov a b w r,
      cov a b w r*r*(1-2*w)*(b-a))
    (∀ a b w r A B W R,ok a b w r → ok A B W R → w≠1/2 →
      (read a b w r=read A B W R ↔ a=A ∧ b=B ∧ w=W ∧ r=R)) ∧
      ∀ m c : ℝ,m∈Ioo (0:ℝ) 1 → 0<c →
        let floor := c/(min m (1-m))^2
        (∀ r a b w : ℝ,(ok a b w r ∧ read a b w r=(m,1-m,c,0)) ↔
          r∈Ioo floor 1 ∧ a=m-sqrt (c/r) ∧ b=m+sqrt (c/r) ∧ w=1/2) ∧
            StrictAntiOn (fun r : ℝ => m+sqrt (c/r)/2) (Ioo floor 1) := by
  intro ok cov read
  have pc a b w r (h : ok a b w r) : 0<cov a b w r := by
    dsimp only [cov]; exact mul_pos (mul_pos (mul_pos h.2.2.2.2.1 h.2.2.2.1.1)
      (sub_pos.mpr h.2.2.2.1.2)) (sq_pos_of_pos (sub_pos.mpr h.2.1))
  constructor
  · intro a b w r A B W R h H ne; constructor
    · intro eq; simp only [read,Prod.mk.injEq] at eq
      obtain ⟨u,v,cc,tr⟩ := eq
      have skew : (1-2*w)*(b-a)=(1-2*W)*(B-A) := by linear_combination -u-v
      have non : (1-2*w)*(b-a)≠0 := mul_ne_zero (by intro z; apply ne; linarith only [z])
        (sub_pos.mpr h.2.1).ne'
      rw [←cc] at tr
      have e := mul_left_cancel₀ (pc _ _ _ _ h).ne' (show cov a b w r*(r*((1-2*w)*(b-a)))=
        cov a b w r*(R*((1-2*W)*(B-A))) by linear_combination tr)
      rw [←skew] at e; have er := mul_right_cancel₀ non e; subst R
      have size : (b-a)^2=(B-A)^2 := by
        apply mul_left_cancel₀ h.2.2.2.2.1.ne'; dsimp only [cov] at cc
        linear_combination 4*cc+r*((1-2*w)*(b-a)+(1-2*W)*(B-A))*skew
      have gap := (sq_eq_sq₀ (sub_pos.mpr h.2.1).le (sub_pos.mpr H.2.1).le).mp size
      rw [←gap] at skew; have same := mul_right_cancel₀ (sub_pos.mpr h.2.1).ne' skew
      have ew : w=W := by linarith only [same]
      subst W; rw [←gap] at u
      exact ⟨by linarith only [u],by linarith only [u,gap],rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl
  · intro m c hm hc floor; let t := min m (1-m)
    have pt : 0<t := lt_min hm.1 (sub_pos.mpr hm.2)
    have pf : 0<floor := div_pos hc (sq_pos_of_pos pt)
    have band r (pr : 0<r) : floor<r ↔ sqrt (c/r)<t := by
      change c/t^2<r ↔ _; rw [div_lt_iff₀ (sq_pos_of_pos pt), Real.sqrt_lt' pt,
        div_lt_iff₀ pr,mul_comm r]
    constructor
    · intro r a b w; constructor
      · rintro ⟨h,eq⟩; simp only [read,Prod.mk.injEq] at eq
        obtain ⟨u,v,cc,_⟩ := eq
        have z : (2*w-1)*(b-a)=0 := by linear_combination u+v
        have e := (mul_eq_zero.mp z).resolve_right (sub_pos.mpr h.2.1).ne'
        have ew : w=1/2 := by linarith only [e]
        subst w
        have half : sqrt (c/r)=(b-a)/2 := by
          have sq : c/r=((b-a)/2)^2 := (div_eq_iff h.2.2.2.2.1.ne').mpr (by
            dsimp only [cov] at cc; linear_combination -cc)
          rw [sq,Real.sqrt_sq (by linarith only [h.2.1])]
        have small : sqrt (c/r)<t := by
          rw [half]; exact lt_min (by linarith only [u,h.1]) (by linarith only [u,h.2.2.1])
        exact ⟨⟨(band _ h.2.2.2.2.1).mpr small,h.2.2.2.2.2⟩,by linarith only [u,half],
          by linarith only [u,half],rfl⟩
      · rintro ⟨hr,rfl,rfl,rfl⟩; have pr := pf.trans hr.1; have small := (band _ pr).mp hr.1
        have p := Real.sqrt_pos.mpr (div_pos hc pr); have sq := Real.sq_sqrt (div_pos hc pr).le
        have z := (eq_div_iff pr.ne').mp sq
        refine ⟨⟨sub_pos.mpr (small.trans_le (min_le_left ..)),by linarith only [p],?_,
          by constructor <;> norm_num,⟨pr,hr.2⟩⟩,?_⟩
        · linarith only [small.trans_le (min_le_right m (1-m))]
        · simp only [read,cov,Prod.mk.injEq]; refine ⟨by ring,by ring,?_,by ring⟩
          linear_combination z
    · intro x hx y hy xy; have px := pf.trans hx.1; have py := pf.trans hy.1
      have q := Real.sqrt_lt_sqrt (div_pos hc py).le
        ((div_lt_div_iff₀ py px).mpr (mul_lt_mul_of_pos_left xy hc))
      linarith only [q]

end MathlibExt.Probability
