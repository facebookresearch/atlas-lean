/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Shared zero-wait audits resolve a canceled geometric pause in an apparently ordinary lap.**
A lap sums two independent geometric counts on the nonnegative integers, with survival
parameters $a,b$ strictly between zero and one. An independent gate activates a third
geometric count of survival $q$ in the same open interval. This optional count is
independent of both base counts and the gate. Write $s$ for its numerator parameter:
$0<s<q$ corresponds to activation probability $(q-s)/(q(1-s))$. Suppose the observed lap
law is that of the sum of two independent geometric counts with known survivals $0<X<Y<1$.
Equality is expressed by clearing the generating-function denominators and reversing the
resulting polynomials, so that a survival parameter appears as a root.
The fit is possible precisely when the optional survival is one of these two, the other
is compulsory, and the remaining compulsory survival is $s$, in either compulsory order.
Normalize the conditional zero-wait chance by the marginal zero-wait chance. Its variance
under a shared activation decision is $s(q-s)/(1-q)$. Thus at fixed $q$, two fits yield the
same paired zero audit exactly at equal or complementary $s$ (complement in $q$). Adding the
third centered zero audit identifies the entire canceled fit up to compulsory order, even
when the candidate $q$ is unknown.
Fresh geometric counts on replicated laps are independent conditional on that decision.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The
cancellation and shared-gate zero-wait tests are derived here. -/
theorem hidden_pause_cancellation_audits (X Y : ℝ) (xy : 0 < X ∧ X < Y ∧ Y < 1) :
    let interior := fun z : ℝ => z ∈ Ioo (0 : ℝ) 1
    let matchLap := fun a b q s : ℝ => ∀ z : ℝ,(z-a)*(z-b)*(z-q)=(z-X)*(z-Y)*(z-s)
    let audit := fun q s : ℝ => let w := (q-s)/(q*(1-s)); let low := -s; let high := (q-s)/(1-q)
      (w*low^2+(1-w)*high^2,w*low^3+(1-w)*high^3)
    (∀ a b q s,interior a → interior b → interior q → s ∈ Ioo (0 : ℝ) q →
      (matchLap a b q s ↔ (q=X ∧ ((a=s ∧ b=Y) ∨ (a=Y ∧ b=s))) ∨
        (q=Y ∧ ((a=s ∧ b=X) ∨ (a=X ∧ b=s))))) ∧
    (∀ q s,interior q → s ∈ Ioo (0 : ℝ) q →
      (audit q s).1=s*(q-s)/(1-q) ∧ (audit q s).2=(audit q s).1*((q-s)/(1-q)-s)) ∧
    (∀ q s t,interior q → s ∈ Ioo (0 : ℝ) q → t ∈ Ioo (0 : ℝ) q →
      ((audit q s).1=(audit q t).1 ↔ s=t ∨ s+t=q)) ∧
    ∀ a b A B q s Q S,interior q → interior Q → s ∈ Ioo (0 : ℝ) q → S ∈ Ioo (0 : ℝ) Q →
      matchLap a b q s → matchLap A B Q S →
      (audit q s=audit Q S ↔ q=Q ∧ s=S ∧ ((a=A ∧ b=B) ∨ (a=B ∧ b=A))) := by
  intro interior matchLap audit
  have moments q s (pq : interior q) (ps : s ∈ Ioo (0 : ℝ) q) :
      (audit q s).1=s*(q-s)/(1-q) ∧ (audit q s).2=(audit q s).1*((q-s)/(1-q)-s) := by
    have den := (sub_pos.mpr pq.2).ne'; have nz := (sub_pos.mpr (ps.2.trans pq.2)).ne'
    dsimp only [audit]; constructor <;> field_simp [pq.1.ne',den,nz] <;> ring
  refine ⟨?_,moments,?_,?_⟩
  · intro a b q s pa pb pq ps; constructor
    · intro h; have e := h q; have v := h s; have g := h 1
      have qs : q-s≠0 := (sub_pos.mpr ps.2).ne'
      have choose : (q-X)*(q-Y)=0 := by
        apply mul_right_cancel₀ qs; linear_combination -e
      have cancel : (s-a)*(s-b)=0 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr ps.2.ne); linear_combination v
      have sn := (sub_pos.mpr (ps.2.trans pq.2)).ne'
      rcases mul_eq_zero.mp choose with hx|hy
      · have x := sub_eq_zero.mp hx; refine Or.inl ⟨x,?_⟩; rw [←x] at g
        have sum : (1-a)*(1-b)=(1-Y)*(1-s) := by
          apply mul_right_cancel₀ (sub_pos.mpr pq.2).ne'; linear_combination g
        rcases mul_eq_zero.mp cancel with l|r
        · have eq := (sub_eq_zero.mp l).symm; rw [eq] at sum
          have z := mul_left_cancel₀ sn (sum.trans (mul_comm ..))
          exact Or.inl ⟨eq,by linarith only [z]⟩
        · have eq := (sub_eq_zero.mp r).symm; rw [eq] at sum
          exact Or.inr ⟨by have z := mul_right_cancel₀ sn sum; linarith only [z],eq⟩
      · have y := sub_eq_zero.mp hy; refine Or.inr ⟨y,?_⟩; rw [←y] at g
        have sum : (1-a)*(1-b)=(1-X)*(1-s) := by
          apply mul_right_cancel₀ (sub_pos.mpr pq.2).ne'; linear_combination g
        rcases mul_eq_zero.mp cancel with l|r
        · have eq := (sub_eq_zero.mp l).symm; rw [eq] at sum
          have z := mul_left_cancel₀ sn (sum.trans (mul_comm ..))
          exact Or.inl ⟨eq,by linarith only [z]⟩
        · have eq := (sub_eq_zero.mp r).symm; rw [eq] at sum
          exact Or.inr ⟨by have z := mul_right_cancel₀ sn sum; linarith only [z],eq⟩
    · rintro (⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩) z <;> ring
  · intro q s t pq ps pt; rw [(moments _ _ pq ps).1,(moments _ _ pq pt).1]
    rw [div_left_inj₀ (sub_pos.mpr pq.2).ne']; constructor
    · intro e; have z : (s-t)*(s+t-q)=0 := by linear_combination -e
      exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl|e); · rfl
      linear_combination (s-t)*(-e)
  · intro a b A B q s Q S pq pQ ps pS lap lap'; constructor
    · intro e; have v := congrArg Prod.fst e; have t := congrArg Prod.snd e
      let h := (q-s)/(1-q); let H := (Q-S)/(1-Q)
      have ph : 0<h := div_pos (sub_pos.mpr ps.2) (sub_pos.mpr pq.2)
      have pH : 0<H := div_pos (sub_pos.mpr pS.2) (sub_pos.mpr pQ.2)
      have m := moments _ _ pq ps; have M := moments _ _ pQ pS
      have vv : s*h=S*H := by
        dsimp only [h,H]; rw [←mul_div_assoc,←mul_div_assoc,←m.1,←M.1]; exact v
      rw [m.2,M.2,←v] at t
      have pos : 0<(audit q s).1 := by rw [m.1]; positivity [ps.1,sub_pos.mpr ps.2,sub_pos.mpr pq.2]
      have tt : h-s=H-S := mul_left_cancel₀ pos.ne' t
      have z : (s-S)*(h+S)=0 := by linear_combination vv-S*tt
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (add_pos ph pS.1).ne')
      rw [eq] at tt; have he : h=H := by linarith only [tt]
      have aa : h*(1-q)=q-s := div_mul_cancel₀ _ (sub_pos.mpr pq.2).ne'
      have bb : H*(1-Q)=Q-S := div_mul_cancel₀ _ (sub_pos.mpr pQ.2).ne'
      rw [←he,←eq] at bb; have same : q=Q := by
        apply mul_left_cancel₀ (add_pos ph zero_lt_one).ne'; linear_combination bb-aa
      subst Q; subst S; refine ⟨rfl,rfl,?_⟩
      have sameLap (z : ℝ) := (lap z).trans (lap' z).symm
      have e0 := sameLap 0; have e1 := sameLap 1
      have prod : a*b=A*B := by apply mul_right_cancel₀ pq.1.ne'; linear_combination -e0
      have endEq := mul_right_cancel₀ (sub_pos.mpr pq.2).ne' e1
      have sum : a+b=A+B := by linear_combination prod-endEq
      have elim : (a-A)*(a-B)=0 := by linear_combination a*sum-prod
      rcases mul_eq_zero.mp elim with e|e
      · exact Or.inl ⟨sub_eq_zero.mp e,by linarith only [e,sum]⟩
      · exact Or.inr ⟨sub_eq_zero.mp e,by linarith only [e,sum]⟩
    · rintro ⟨rfl,rfl,_⟩; rfl

end MathlibExt.Probability
