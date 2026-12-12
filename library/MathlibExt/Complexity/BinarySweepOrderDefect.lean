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
open Filter Set
open scoped Topology

/-- **Binary conditional sweeps can have order-dependent equilibria but have common limiting
margins.** Suppose the probabilities of writing a one in the first bit are $a,b$ at second-bit
values zero and one, and those for writing the second bit are $c,d$ at first-bit values zero and
one. All four probabilities are interior. Represent a joint table by its two head margins and its
double-head mass. Each full sweep has a unique invariant table. The two orders have the same
limiting margins. Each sweep multiplies by $(b-a)(d-c)$ the error of the second margin from $v$ when
the first bit is written first, and the error of the first margin from $u$ when the second bit is
written first. The invariant double-head masses are $ud$ and $vb$, where $u,v$ are the limiting
margins. The laws coincide exactly when both conditional specifications hold in one table. In joint
cell masses their total variation distance is $2|ud-vb|$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.24, p. 49, gives the one-coordinate fair average. The
order-dependent invariant tables for prescribed binary resampling rules are proved here. -/
theorem binary_sweep_order_defect (a b c d : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1) :
    let A := fun y : ℝ => a+(b-a)*y; let B := fun x : ℝ => c+(d-c)*x
    let r := (b-a)*(d-c); let u := A c/(1-r); let v := B u
    let X := fun (s : ℝ × ℝ × ℝ) => (A s.2.1,s.2.1,b*s.2.1)
    let Y := fun (s : ℝ × ℝ × ℝ) => (s.1,B s.1,d*s.1)
    let xy := (u,v,d*u); let yx := (u,v,b*v)
    let tv := fun (s t : ℝ × ℝ × ℝ) => (|s.2.2-t.2.2|+
      |(s.1-s.2.2)-(t.1-t.2.2)|+|(s.2.1-s.2.2)-(t.2.1-t.2.2)|+
      |(1-s.1-s.2.1+s.2.2)-(1-t.1-t.2.1+t.2.2)|)/2
    u∈Ioo (0 : ℝ) 1 ∧ v∈Ioo (0 : ℝ) 1 ∧ (∀ s,(Y ∘ X) s=s ↔ s=xy) ∧
      (∀ s,(X ∘ Y) s=s ↔ s=yx) ∧ (∀ s k,((Y ∘ X)^[k] s).2.1-v=r^k*(s.2.1-v) ∧
        ((X ∘ Y)^[k] s).1-u=r^k*(s.1-u)) ∧ Tendsto (fun k : ℕ => r^k) atTop (𝓝 0) ∧
      (xy=yx ↔ ∃ s,X s=s ∧ Y s=s) ∧ tv xy yx=2*|d*u-b*v| := by
  intro A B r u v X Y xy yx tv
  have r0 : |r|<1 := by
    rw [show r=(b-a)*(d-c) from rfl,abs_mul]
    have p : |b-a|<1 := abs_lt.mpr ⟨by linarith only [hb.1,ha.2],by linarith only [hb.2,ha.1]⟩
    have q : |d-c|<1 := abs_lt.mpr ⟨by linarith only [hd.1,hc.2],by linarith only [hd.2,hc.1]⟩
    exact (mul_lt_mul_of_pos_right p (by norm_num : (0:ℝ)<1)).trans_le'
      (mul_le_mul_of_nonneg_left q.le (abs_nonneg _)) |>.trans_eq (one_mul _)
  have den := sub_pos.mpr ((le_abs_self r).trans_lt r0)
  have ufix : A (B u)=u := by
    have e : u*(1-r)=A c := div_mul_cancel₀ _ den.ne'
    dsimp only [A,B,r] at e ⊢; linarith only [e]
  have av : A v=u := ufix
  have convex (s t x : ℝ) (hs : s∈Ioo (0 : ℝ) 1) (ht : t∈Ioo (0 : ℝ) 1) (hx : x∈Ioo (0 : ℝ) 1) :
      s+(t-s)*x∈Ioo (0 : ℝ) 1 := by
    constructor
    · nlinarith only [mul_pos hs.1 (sub_pos.mpr hx.2),mul_pos ht.1 hx.1]
    · nlinarith only [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hx.2),mul_pos (sub_pos.mpr ht.2) hx.1]
  have uc : u∈Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (convex _ _ _ ha hb hc).1 den,(div_lt_one den).mpr ?_⟩
    have h := (convex _ _ _ ha hb hd).2; dsimp only [A,r]; linarith only [h]
  have vc : v∈Ioo (0 : ℝ) 1 := convex _ _ _ hc hd uc
  have eA x : A (B x)-u=r*(x-u) := by dsimp only [A,B,r] at ufix ⊢; linarith only [ufix]
  have eB y : B (A y)-v=r*(y-v) := by
    have e := congrArg B av; change B (A v)=v at e; dsimp only [A,B,r] at e ⊢; linarith only [e]
  have uniq (x m : ℝ) (h : x-m=r*(x-m)) : x=m := by
    have z : (1-r)*(x-m)=0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left den.ne')
  have fxy s : (Y ∘ X) s=s ↔ s=xy := by
    obtain ⟨i,j,k⟩ := s; change (A j,B (A j),d*(A j))=(i,j,k) ↔ (i,j,k)=(u,v,d*u)
    constructor
    · intro e; simp only [Prod.mk.injEq] at e; obtain ⟨a1,b1,c1⟩ := e
      have ej := uniq j v (by simpa only [b1] using eB j); subst j; rw [av] at a1 c1; simp [←a1,←c1]
    · rintro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl,rfl⟩ := e; rw [av]
  have fyx s : (X ∘ Y) s=s ↔ s=yx := by
    obtain ⟨i,j,k⟩ := s; change (A (B i),B i,b*(B i))=(i,j,k) ↔ (i,j,k)=(u,v,b*v)
    constructor
    · intro e; simp only [Prod.mk.injEq] at e; obtain ⟨a1,b1,c1⟩ := e
      have ei := uniq i u (by simpa only [a1] using eA i); subst i; simp [←b1,←c1,v]
    · intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl,rfl⟩ := e; rw [ufix]
  refine ⟨uc,vc,fxy,fyx,?_,tendsto_pow_atTop_nhds_zero_of_abs_lt_one r0,?_,?_⟩
  · intro s k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change B (A _)-v=_ ∧ A (B _)-u=_
      rw [eA,eB,ih.1,ih.2,pow_succ]; constructor <;> ring
  · constructor
    · intro eq; have k := congrArg (fun s : ℝ × ℝ × ℝ => s.2.2) eq; change d*u=b*v at k
      exact ⟨xy,by simp [X,xy,av,k],rfl⟩
    · rintro ⟨s,h,g⟩; have l := (fxy s).mp (by rw [Function.comp_apply,h,g])
      have r := (fyx s).mp (by rw [Function.comp_apply,g,h]); exact l.symm.trans r
  · dsimp only [tv,xy,yx]; rw [show (1-u-v+d*u)-(1-u-v+b*v)=d*u-b*v by ring]
    simp only [sub_sub_sub_cancel_left,abs_sub_comm (b*v) (d*u)]; ring

end MathlibExt.Probability
