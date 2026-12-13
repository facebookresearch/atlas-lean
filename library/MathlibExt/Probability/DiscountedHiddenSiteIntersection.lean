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
# Normalized return curves through one hidden site

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan studies transitions along a walk. We discount visits to an unobserved site
and discard the missing row mass.
-/

@[expose] public section
namespace MathlibExt.Probability.DiscountedHiddenSiteIntersection

/-- **Conditional destination share with a discount for each hidden visit.**
For the walk interpretation take $0≤q<1$, $d≥-q$ and $0≤t≤1$. The hidden state holds
with probability $q$. Write the entry probability from this origin as $(d+q)/(1+d)$,
and write $a,w$ for the direct and hidden-exit
shares of this destination. At discount $t$ the surviving hidden contribution
to the normalized row has weight $t(d+q)/(1+td)$. A discount of zero therefore
shows the direct row, not its total mass before conditioning.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan models walks by transition probabilities. Discounting visits to an
unobserved site and separately normalizing each origin are introduced here. -/
noncomputable def row (q d a w t : ℝ) := a + t*(d+q)*(w-a)/(1+t*d)

private theorem slope (d D b B : ℝ) (pd : -1 < d) (pD : -1 < D) (nb : b ≠ 0)
    (h : b / (2 + d) = B / (2 + D)) (k : b / (1 + d) = B / (1 + D)) : d = D ∧ b = B := by
  have p := (div_eq_div_iff (by linarith : 2+d≠0) (by linarith : 2+D≠0)).mp h
  have v := (div_eq_div_iff (by linarith : 1+d≠0) (by linarith : 1+D≠0)).mp k
  have e : b=B := by linear_combination p-v
  subst B; refine ⟨?_,rfl⟩; apply mul_left_cancel₀ nb; linear_combination -v

/-- **Three normalized tables expose the only way a different holding loop can fit.**
Use any named origin and destination sets; if there is no origin the data
comparison is vacuous. Both holding probabilities are in
$(0,1)$ and each row parameter exceeds minus its own holding probability. At
every reference origin some direct share differs from its hidden-exit share.
The algebra allows real rows; for transition laws the direct and exit rows
are probability vectors. The discounts zero, one half and one determine the
direct rows and the row parameters. Either the holding and exit laws agree,
or changing the holding probability to $Q$ requires every direct-minus-exit
row to be $d_i+Q$ times one common vector. This condition with the displayed
exit-law change suffices at every discount. Two different holding values can
work even with two different, strictly interior binary direct rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan analyzes endpoint probabilities from walk transitions. The missing
normalizers and the shared hidden exit law govern this inverse problem. -/
theorem fits {I J : Type*} (q Q : ℝ) (d D : I → ℝ) (a A : I → J → ℝ) (w W : J → ℝ)
    (holds : q ∈ Set.Ioo (0 : ℝ) 1 ∧ Q ∈ Set.Ioo (0 : ℝ) 1)
    (openRows : ∀ i, 0 < d i + q ∧ 0 < D i + Q)
    (visible : ∀ i, ∃ j, a i j ≠ w j) :
    let obs := fun t ↦ ∀ i j,row q (d i) (a i j) (w j) t=row Q (D i) (A i j) (W j) t
    ((obs 0 ∧ obs (1/2) ∧ obs 1) ↔ a=A ∧ d=D ∧
      ((q=Q ∧ w=W) ∨ ∃ v : J → ℝ,(∀ j,W j=w j+(Q-q)*v j) ∧
        ∀ i j,a i j=w j+(d i+Q)*v j) ∨ (IsEmpty I)) ∧
    ((obs 0 ∧ obs (1/2) ∧ obs 1) → ∀ t,obs t) ∧
    (∀ i j : Bool,∀ t : ℝ,let d := if i then (1/2:ℝ) else 0
      let z := if i then (1/2:ℝ) else 2/5; let p := fun s : ℝ ↦ if j then s else 1-s
      row (1/4) d (p z) (p (3/10)) t=row (1/2) d (p z) (p (7/20)) t) := by
  intro obs
  have param (same : obs 0 ∧ obs (1/2) ∧ obs 1) :
      a=A ∧ d=D ∧ ∀ i j,(d i+q)*(w j-a i j)=(D i+Q)*(W j-A i j) := by
    have direct : a=A := funext fun i ↦ funext fun j ↦ by simpa [row] using same.1 i j
    have pair i j :
        ((d i+q)*(w j-a i j))/(2+d i)=((D i+Q)*(W j-A i j))/(2+D i) ∧
        ((d i+q)*(w j-a i j))/(1+d i)=((D i+Q)*(W j-A i j))/(1+D i) := by
      have h := same.2.1 i j; have k := same.2.2 i j; dsimp only [row] at h k
      have base : a i j=A i j := by rw [direct]
      have small := (openRows i); have hq := holds.1.2; have hQ := holds.2.2
      rw [base,add_right_inj] at h k; rw [base]
      constructor
      · field_simp [show 2+d i≠0 by linarith,show 2+D i≠0 by linarith] at h ⊢; linarith only [h]
      · simpa only [one_mul] using k
    have den : d=D := funext fun i ↦ by
      obtain ⟨j,ne⟩ := visible i; have e := pair i j; have z := openRows i
      exact (slope _ _ _ _ (by linarith [holds.1.2]) (by linarith [holds.2.2])
        (mul_ne_zero z.1.ne' (sub_ne_zero.mpr ne.symm)) e.1 e.2).1
    refine ⟨direct,den,fun i j ↦ ?_⟩
    have e := (pair i j).2; rw [←den] at e ⊢
    exact (div_left_inj₀ (show 1+d i≠0 by have h := (openRows i).1; linarith [holds.1.2])).mp e
  have all (same : obs 0 ∧ obs (1/2) ∧ obs 1) (t : ℝ) : obs t := by
    obtain ⟨ea,ed,b⟩ := param same; intro i j; dsimp [row]; rw [mul_assoc,b i j,ea,ed,mul_assoc]
  refine ⟨⟨?_,?_⟩,all,?_⟩
  · intro same; cases isEmpty_or_nonempty I with
    | inl h => exact Or.inr h
    | inr h =>
      obtain ⟨o⟩ := h; obtain ⟨ea,ed,b⟩ := param same; subst A; subst D
      left; refine ⟨rfl,rfl,?_⟩; by_cases eq : q=Q
      · left; refine ⟨eq,funext fun j ↦ ?_⟩; rw [←eq] at b
        have z := mul_left_cancel₀ (openRows o).1.ne' (b o j); linarith only [z]
      · right; let v := fun j ↦ (W j-w j)/(Q-q)
        have val j : (Q-q)*v j=W j-w j := by dsimp [v]; field_simp [sub_ne_zero.mpr (Ne.symm eq)]
        exact ⟨v,fun j ↦ by linarith only [val j],fun i j ↦ by
          apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm eq))
          linear_combination b i j-(d i+Q)*(val j)⟩
  · intro fit; have e (t : ℝ) : obs t := by
      intro i j; rcases fit with ⟨rfl,rfl,⟨rfl,rfl⟩|⟨v,h,k⟩⟩|empty
      · rfl
      · dsimp [row]; rw [h j,k i j]; ring
      · exact (empty.false i).elim
    exact ⟨e _,e _,e _⟩
  · intro i j t; cases i <;> cases j <;> norm_num [row] <;> ring

end MathlibExt.Probability.DiscountedHiddenSiteIntersection
