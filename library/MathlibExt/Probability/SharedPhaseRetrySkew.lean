/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Intermittently shared phase in alternating retry cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition of randomized decisions, pp. 22–23. Vadhan discusses repeating randomized
decisions. Alternating failure rates and intermittent phase sharing across restarts are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedPhaseRetrySkew

/-- **Survival and cohort registers for an alternating retry policy.** A restart
starts in the first phase with probability $p$ and fails there with probability $a$;
its other phase fails with probability $b$. With probability $r$ a cohort is in the
shared regime: one Bernoulli($p$) draw decides the initial phase of all its
restarts. Otherwise the initial phases are iid Bernoulli($p$) draws. All trial coins
are independent conditional on the phases. The registers are one- and two-step
survival and simultaneous first failures of two and three restarts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition of randomized decisions, pp. 22–23. Vadhan studies repetition to reduce error.
Alternating phases and intermittent sharing between restarts are introduced here. -/
def reads (a b p r : ℝ) :=
  let m := p*a+(1-p)*b
  (m,a*b,r*(p*a^2+(1-p)*b^2)+(1-r)*m^2,r*(p*a^3+(1-p)*b^3)+(1-r)*m^3)

/-- **A third restart separates phase heterogeneity from intermittent sharing.**
The rates differ, both starting phases occur, and sharing has positive probability.
The four registers fix all parameters up to simultaneously exchanging the rates
and complementing the initial phase law. The sharing probability itself is
identified. In the explicit example at the end the first three registers agree
at two interior parameter settings with different rates, but the fourth differs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition of randomized decisions, pp. 22–23. Vadhan analyzes independent repetitions.
This inverse for an occasionally shared starting phase uses both a within-restart survival and
cross-restart moments. -/
theorem identify (a b p r A B P R : ℝ) (distinct : a ≠ b)
    (mix : p ∈ Set.Ioo (0 : ℝ) 1) (share : 0 < r) :
    (reads a b p r=reads A B P R ↔ R=r ∧ ((A=a ∧ B=b ∧ P=p) ∨ (A=b ∧ B=a ∧ P=1-p))) ∧
      (let x := reads (1/4) (3/4) (1/2) (1/5)
       let y := reads (3/10) (5/8) (5/13) (1/2)
       x.1=y.1 ∧ x.2.1=y.2.1 ∧ x.2.2.1=y.2.2.1 ∧ x.2.2.2≠y.2.2.2) := by
  constructor
  · constructor
    · intro obs; dsimp only [reads] at obs; simp only [Prod.mk.injEq] at obs
      obtain ⟨h,k,l,t⟩ := obs
      let m := p*a+(1-p)*b; let v := p*(1-p)*(a-b)^2
      have pv : 0<v :=
        mul_pos (mul_pos mix.1 (sub_pos.mpr mix.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr distinct))
      have key (a b p r : ℝ) (u : ℝ) (e : p*a+(1-p)*b=u) :
          r*(p*a^3+(1-p)*b^3)+(1-r)*u^3-u^3=(a+b+u)*(r*(p*a^2+(1-p)*b^2)+(1-r)*u^2-u^2) := by
        subst u; ring
      change m=P*A+(1-P)*B at h; change _+(1-r)*m^2=_ at l; change _+(1-r)*m^3=_ at t
      rw [←h] at l t
      have prod : r*v=r*(p*a^2+(1-p)*b^2)+(1-r)*m^2-m^2 := by dsimp only [m,v]; ring
      have sum : a+b=A+B := by
        apply mul_right_cancel₀ (mul_pos share pv).ne'; rw [prod]
        linear_combination -(key a b p r m rfl)+t+key A B P R m h.symm-(A+B+m)*l
      have roots : (A-a)*(A-b)=0 := by linear_combination k-A*sum
      rcases mul_eq_zero.mp roots with e|e
      · have ea := sub_eq_zero.mp e; subst A; have eb : B=b := by linarith only [sum]
        subst B; have ep : P=p := by
          apply mul_right_cancel₀ (sub_ne_zero.mpr distinct)
          dsimp only [m] at h; linear_combination -h
        subst P; have er : R=r := by
          apply mul_right_cancel₀ pv.ne'; dsimp only [m,v] at l ⊢; linear_combination -l
        exact ⟨er,.inl ⟨rfl,rfl,rfl⟩⟩
      · have eb := sub_eq_zero.mp e; subst A; have ea : B=a := by linarith only [sum]
        subst B; have ep : P=1-p := by
          apply mul_right_cancel₀ (sub_ne_zero.mpr distinct)
          dsimp only [m] at h; linear_combination h
        subst P; have er : R=r := by
          apply mul_right_cancel₀ pv.ne'; dsimp only [m,v] at l ⊢; linear_combination -l
        exact ⟨er,.inr ⟨rfl,rfl,rfl⟩⟩
    · rintro ⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
      · rfl
      · dsimp [reads]; congr 1 <;> ring_nf
  · norm_num [reads]

end MathlibExt.Probability.SharedPhaseRetrySkew
