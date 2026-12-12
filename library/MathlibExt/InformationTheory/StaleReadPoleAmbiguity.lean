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

private noncomputable def lag (r t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => t*lag r t k+(1-t)^2*r^(k+1)/(1-r*t)

private theorem secondOrder (r t : ℝ) (n : ℕ) :
    lag r t (n+2)=(r+t)*lag r t (n+1)-r*t*lag r t n := by
  change t*lag r t (n+1)+(1-t)^2*r^(n+2)/(1-r*t)=_
  rw [show lag r t (n+1)=t*lag r t n+(1-t)^2*r^(n+1)/(1-r*t) from rfl,pow_succ r (n+1)]; ring

/-- **A stale binary readout cannot distinguish source persistence from retention.**
Let $0\le r,t<1$. Take a stationary centred sign process $X$ with $E[X_sX_{s+j}]=r^j$ for every $j$
and independent identically distributed hold coins, independent of the whole process, each showing
hold with probability $t$. At each step the readout keeps its old sign on a hold and otherwise
copies the current sign of $X$; take the readout stationary. Its source–readout correlation is
$(1-t)/(1-rt)$. Let $c_j$ be the resulting readout correlations; what is proved here is the
algebraic recurrence for them and its inverse. The first two recover $rt=(c_1^2-c_2)/(1-c_1)^2$
and $r+t=c_1+(2-c_1)rt$. No later lag resolves which root belongs to the source: two
parameter pairs give the same whole correlation sequence exactly when they agree up to swap.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.12, p. 464 (a stationary binary Markov noise model).
Proved here: the stale-read correlation ambiguity and the two-lag inverse.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stale_read_pole_ambiguity (r t : ℝ) (hr : r ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    let C : ℝ → ℝ → ℕ → ℝ := fun a b => Nat.rec (1:ℝ) (fun k z => b*z+(1-b)^2*a^(k+1)/(1-a*b))
    let x := C r t 1; let y := C r t 2
    (∀ u : ℝ,u=1-t+t*r*u ↔ u=(1-t)/(1-r*t)) ∧
      (x^2-y)/(1-x)^2=r*t ∧ x+(2-x)*(r*t)=r+t ∧ ∀ a b : ℝ,
        a∈Set.Ico 0 1 → b∈Set.Ico 0 1 → ((∀ k,C a b k=C r t k) ↔
          (a=r ∧ b=t) ∨ (a=t ∧ b=r)) := by
  intro C x y
  have eq a b k : C a b k=lag a b k := by induction k with
                                          | zero => rfl
                                          | succ k ih => change b*C a b k+_=b*lag a b k+_; rw [ih]
  have facts a b (ha : a∈Set.Ico (0:ℝ) 1) (hb : b∈Set.Ico (0:ℝ) 1) :
      let x := lag a b 1; let y := lag a b 2
      x<1 ∧ (x^2-y)/(1-x)^2=a*b ∧ x+(2-x)*(a*b)=a+b := by
    intro x y
    have pos : 0<1-a*b := by nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr hb.2.le),ha.2]
    have one : x=(a+b-2*a*b)/(1-a*b) := by
      change b*1+(1-b)^2*a^1/(1-a*b)=_; apply (eq_div_iff pos.ne').mpr
      rw [add_mul,div_mul_cancel₀ _ pos.ne']; ring
    have xlt : x<1 := by
      rw [one,div_lt_one pos]; nlinarith only [mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
    have p : x+(2-x)*(a*b)=a+b := by rw [one]; field_simp; ring
    have yy : y=(a+b)*x-a*b := by
      change lag a b 2=(a+b)*lag a b 1-a*b
      rw [secondOrder a b 0]; rw [show lag a b 0=1 from rfl,mul_one]
    refine ⟨xlt,(div_eq_iff (pow_ne_zero 2 (sub_pos.mpr xlt).ne')).mpr ?_,p⟩
    rw [yy,←p]; ring
  have pos : 0<1-r*t := by nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr ht.2.le),hr.2]
  have f := facts r t hr ht; dsimp only [x,y]; simp_rw [eq]
  refine ⟨fun u => ?_,f.2.1,f.2.2,?_⟩
  · rw [eq_div_iff pos.ne']; constructor <;> intro h <;> linarith only [h]
  · intro a b ha hb; constructor
    · intro same; have g := facts a b ha hb; rw [same 1,same 2] at g
      have prod : a*b=r*t := g.2.1.symm.trans f.2.1
      have sum : a+b=r+t := by rw [←g.2.2,prod,f.2.2]
      have z : (a-r)*(a-t)=0 := by linear_combination a*sum-prod
      rcases mul_eq_zero.mp z with e|e
      · left; exact ⟨sub_eq_zero.mp e,by linarith only [sum,e]⟩
      · right; exact ⟨sub_eq_zero.mp e,by linarith only [sum,e]⟩
    · rintro (⟨ea,eb⟩|⟨ea,eb⟩)
      · rw [ea,eb]; exact fun _ => rfl
      · rw [ea,eb]; intro k; induction k using Nat.twoStepInduction with
        | zero => rfl
        | one => change r*1+(1-r)^2*t^1/(1-t*r)=t*1+(1-t)^2*r^1/(1-r*t)
                 rw [mul_comm t r]; field_simp [pos.ne']; ring
        | more k ih jh => rw [secondOrder,secondOrder r t k,ih,jh,add_comm t r,mul_comm t r]

end InformationTheory
