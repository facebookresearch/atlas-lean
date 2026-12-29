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
open Set

/-- **A premium sensor survives robust effort allocation on a five-cycle but not on a four-cycle.**
Independent measurements contribute additive precision. Normalize the assigned precisions
to sum to one, allowing unused sites. A unit at one designated site costs $1+p$ for a known
premium $p>0$; elsewhere it costs one. Any adjacent pair on the ring may be lost. Maximize
the precision still available per unit cost in the worst outage. On four sites no optimum
buys any premium precision. On five, every optimum assigns it one fifth for $p<1$, zero
for $p>1$, and every share from zero to one fifth is optimal at equality. Below and above
that price the optimal guarantees are $3/(5+p)$ and $1/2$, respectively.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.37, p. 471, concerns an erasure channel.
Proved here: the complete optimal expensive-site shares under adjacent-pair loss on the two rings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem premium_ring_outage_allocation (p : ℝ) (premium : 0 < p) :
    let five := fun h v : ℝ => 0≤h ∧ ∃ a b c d : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ h+a+b+c+d=1 ∧
      let cap:=1-v*(1+p*h); h+a≤cap ∧ a+b≤cap ∧ b+c≤cap ∧ c+d≤cap ∧ d+h≤cap
    let four := fun h v : ℝ => 0≤h ∧ ∃ a b c : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ h+a+b+c=1 ∧
      let cap:=1-v*(1+p*h); h+a≤cap ∧ a+b≤cap ∧ b+c≤cap ∧ c+h≤cap
    let V:=max (1/2) (3/(5+p))
    IsGreatest {v | ∃ h,five h v} V ∧ IsGreatest {v | ∃ h,four h v} (1/2) ∧
      ∀ h : ℝ,(four h (1/2) ↔ h=0) ∧
        (five h V ↔ if p<1 then h=1/5 else if p=1 then h∈Icc 0 (1/5) else h=0) := by
  intro five four V
  have den : 0<5+p := by linarith
  have band h v (hit : five h v) : 0≤h ∧ 2*v*(1+p*h)≤1+h ∧ 5*v*(1+p*h)≤3 := by
    obtain ⟨hp,a,b,c,d,_,_,_,_,tot,l,m,n,o,q⟩ := hit
    exact ⟨hp,by linarith only [tot,m,o],by linarith only [tot,l,m,n,o,q]⟩
  have make h v (hp : 0≤h) (small : h≤1/5) (price : 2*v*(1+p*h)≤1+h) : five h v := by
    let a:=(1-h)/4; have pos : 0≤a := by dsimp [a]; linarith
    refine ⟨hp,a,a,a,a,pos,pos,pos,pos,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [a] <;>
      linarith only [price,small]
  have fband h v (hit : four h v) : 0≤h ∧ 2*v*(1+p*h)≤1 := by
    obtain ⟨hp,a,b,c,_,_,_,total,l,_,n,_⟩ := hit; exact ⟨hp,by linarith only [total,l,n]⟩
  have empty' : four 0 (1/2) := ⟨le_rfl,1/2,0,1/2,by norm_num,le_rfl,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num⟩
  have fourClass h : four h (1/2) ↔ h=0 := by
    constructor
    · intro hit; obtain ⟨hp,bound⟩ := fband _ _ hit; by_contra ne
      nlinarith only [bound,mul_pos premium (lt_of_le_of_ne hp (Ne.symm ne))]
    · rintro rfl; exact empty'
  have fee : (1/2:ℝ)≤3/(5+p) ↔ p≤1 := by rw [le_div_iff₀ den]; constructor <;> intro h <;> linarith
  have vpos : 0<V := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left ..)
  have price : 3/(5+p)*(5+p)=3 := div_mul_cancel₀ _ den.ne'
  have fiveClass h : five h V ↔ if p<1 then h=1/5 else if p=1 then h∈Icc 0 (1/5) else h=0 := by
    rcases lt_trichotomy p 1 with low|eq|high
    · simp only [low,ite_true]; have val : V=3/(5+p) := max_eq_right (fee.mpr low.le)
      constructor
      · intro hit; obtain ⟨_,l,r⟩:=band _ _ hit
        have e1 := mul_le_mul_of_nonneg_right l den.le
        have e2 := mul_le_mul_of_nonneg_right r den.le
        have norm : V*(5+p)=3 := val ▸ price
        have lo : 0≤(1-p)*(5*h-1) := by nlinarith only [e1,congrArg (fun x=>2*(1+p*h)*x) norm]
        have hi : 0≤p*(1-5*h) := by nlinarith only [e2,congrArg (fun x=>5*(1+p*h)*x) norm]
        linarith only [nonneg_of_mul_nonneg_right lo (sub_pos.mpr low),
          nonneg_of_mul_nonneg_right hi premium]
      · rintro rfl; apply make _ _ (by norm_num) le_rfl; rw [val]; linarith only [price]
    · subst p; norm_num [V] at *
      constructor
      · intro hit; obtain ⟨hp,_,r⟩:=band _ _ hit; exact ⟨hp,by linarith only [r]⟩
      · intro h; exact make _ _ h.1 h.2 (by linarith)
    · simp only [not_lt.mpr high.le,ite_false,high.ne']; have val : V=1/2 := max_eq_left
        (le_of_not_ge (fun k => (not_le.mpr high) (fee.mp k)))
      constructor
      · intro hit; obtain ⟨hp,l,_⟩:=band _ _ hit; rw [val] at l; by_contra ne
        nlinarith only [l,mul_pos (sub_pos.mpr high) (lt_of_le_of_ne hp (Ne.symm ne))]
      · rintro rfl; rw [val]; exact make 0 (1/2) le_rfl (by norm_num) (by norm_num)
  have down h v (hit : five h v) (more : V≤v) : five h V := by
    obtain ⟨hp,a,b,c,d,aa,bb,cc,dd,tot,l,j,k,m,n⟩ := hit
    have le:=mul_le_mul_of_nonneg_right more
      (show 0≤1+p*h by nlinarith only [mul_nonneg premium.le hp])
    exact ⟨hp,a,b,c,d,aa,bb,cc,dd,tot,by linarith only [l,le],by linarith only [j,le],
      by linarith only [k,le],by linarith only [m,le],by linarith only [n,le]⟩
  refine ⟨⟨?_,?_⟩,⟨⟨0,empty'⟩,?_⟩,fun h => ⟨fourClass h,fiveClass h⟩⟩
  · rcases lt_trichotomy p 1 with l|e|g
    · exact ⟨1/5,(fiveClass _).mpr (by simp [l])⟩
    · exact ⟨0,(fiveClass _).mpr (by simp [e])⟩
    · exact ⟨0,(fiveClass _).mpr (by simp [not_lt.mpr g.le,g.ne'])⟩
  · rintro v ⟨h,hit⟩; by_contra! gt; have eq := (fiveClass h).mp (down h v hit gt.le)
    obtain ⟨hp,l,r⟩ := band h v hit
    rcases lt_trichotomy p 1 with low|e|high
    · simp only [low,ite_true] at eq; subst h; have norm : V*(5+p)=3 := by
        rw [show V=3/(5+p) from max_eq_right (fee.mpr low.le),price]
      nlinarith only [r,norm,mul_pos (sub_pos.mpr gt) den]
    · subst p
      norm_num [V] at gt; nlinarith only [l,mul_pos (sub_pos.mpr gt) (show 0<1+h by linarith)]
    · simp only [not_lt.mpr high.le,high.ne',ite_false] at eq; subst h
      have bot := le_max_left (1/2:ℝ) (3/(5+p)); dsimp only [V] at gt; nlinarith only [l,bot,gt]
  · rintro v ⟨h,hit⟩; obtain ⟨hp,r⟩ := fband h v hit; by_contra! gt
    nlinarith only [r,gt,mul_nonneg (show 0≤v by linarith) (mul_nonneg premium.le hp)]

end InformationTheory
