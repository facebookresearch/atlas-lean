/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationary residual times of a countdown walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. Vadhan describes finite random-walk transition rows.
The stationary countdown and inverse reset identities are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CountdownStationaryInversion
open Finset

/-- **Incoming mass at a countdown position.** Number the residual states from
longest to shortest, with $m$ the zero-residual state. Every earlier state advances one
position. At zero a new position is sampled from $p$, possibly zero residual again.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. Vadhan describes walks by finite transition
probabilities. This reset rule and its indexing are specified here. -/
def incoming (m : ℕ) (p r : ℕ → ℝ) (i : ℕ) := r m*p i+if i=0 then 0 else r (i-1)

/-- **Stationary countdown law and inverse residual profile.** Take a nonnegative
reset law on positions zero through $m$. The unique normalized stationary mass at any
position is the prefix mass of the reset law divided by the sum of all its prefix masses.
Conversely consecutive differences of a stationary profile, divided by the mass of the
zero-residual state, give the original reset probabilities, including any atom there.
All assertions concern the displayed finite range; values outside it are immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. Vadhan describes finite walks and their probability
evolution. The stationary and inverse formulas for this renewal countdown are proved here. -/
theorem stationary (m : ℕ) (p : ℕ → ℝ) (hn : ∀ i ≤ m, 0 ≤ p i)
    (one : ∑ i ∈ range (m + 1), p i = 1) :
    let F := fun i ↦ ∑ j ∈ range (i+1),p j; let Z := ∑ i ∈ range (m+1),F i
    let pi := fun i ↦ F i/Z
    0<Z ∧ (∀ i ≤ m,0 ≤ pi i) ∧ (∑ i ∈ range (m+1),pi i)=1 ∧
      (∀ r : ℕ → ℝ,(∀ i ≤ m,r i=incoming m p r i) ∧ (∑ i ∈ range (m+1),r i)=1 ↔
        ∀ i ≤ m,r i=pi i) ∧
      ∀ i ≤ m,p i=(pi i-(if i=0 then 0 else pi (i-1)))/pi m := by
  intro F Z pi
  have fm : F m=1 := one
  have fn i (hi : i≤m) : 0 ≤ F i := sum_nonneg (fun j hj ↦ hn j (by have := mem_range.mp hj; omega))
  have pos : 0<Z := sum_pos' (fun i hi ↦ fn i (by simpa using hi)) ⟨m,by simp,by rw [fm]; norm_num⟩
  have pm : pi m=1/Z := by dsimp only [pi]; rw [fm]
  have pn : (∑ i ∈ range (m+1),pi i)=1 := by dsimp only [pi]; rw [← sum_div,div_self pos.ne']
  have inc i : pi i=incoming m p pi i := by
    cases i with
    | zero => simp [incoming,pi,F,fm]; ring
    | succ i => dsimp only [pi,F,incoming]; rw [sum_range_succ (f := p) (i+1),one]; simp; ring
  refine ⟨pos,fun i hi ↦ div_nonneg (fn i hi) pos.le,pn,?_,?_⟩
  · intro r; constructor
    · rintro ⟨bal,total⟩; have recur i (hi : i≤m) : r i=r m*F i := by
        cases i with
        | zero => simpa [incoming,F] using bal 0 (by omega)
        | succ j =>
          induction j with
          | zero => rw [bal 1 hi]; simp only [incoming,one_ne_zero,ite_false,Nat.sub_self]
                    have z := bal 0 (by omega); simp [incoming] at z
                    dsimp [F]; rw [sum_range_succ (f := p) 1]; simp [z]; ring
          | succ j ih => rw [bal (j+2) hi]; dsimp [incoming]; rw [ih (by omega)]
                         dsimp [F]; rw [sum_range_succ (f := p) (j+2)]; ring
      have mass : r m*Z=1 := by
        rw [show Z=(∑ i ∈ range (m+1),F i) from rfl,mul_sum,← total]
        apply sum_congr rfl; intro i hi; exact (recur i (by simpa using hi)).symm
      intro i hi; rw [recur i hi]; dsimp only [pi]; field_simp; nlinarith [congrArg (·*F i) mass]
    · intro eq; refine ⟨?_,?_⟩
      · intro i hi; rw [eq i hi,inc]; dsimp [incoming]; rw [eq m le_rfl,eq (i-1) (by omega)]
      · exact (sum_congr rfl (fun i hi ↦ eq i (by simpa using hi))).trans pn
  · intro i hi; have e := inc i; dsimp [incoming] at e
    apply (eq_div_iff (show pi m ≠ 0 by rw [pm]; positivity)).mpr; linarith

/-- **Realizable stationary residual profiles.** In the longest-to-shortest ordering,
a normalized nonnegative profile can be stationary for some normalized nonnegative reset
law exactly when it is nondecreasing on the finite state range. Only neighboring
inequalities within the range are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. The finite walk model is from Vadhan. The
attainability characterization is proved here. -/
theorem realizable (m : ℕ) (r : ℕ → ℝ) (non : ∀ i ≤ m, 0 ≤ r i)
    (norm : ∑ i ∈ range (m + 1), r i = 1) :
    (∃ p : ℕ → ℝ,(∀ i ≤ m,0 ≤ p i) ∧ (∑ i ∈ range (m+1),p i)=1 ∧
      ∀ i ≤ m,r i=incoming m p r i) ↔ ∀ i < m,r i ≤ r (i+1) := by
  constructor
  · rintro ⟨p,nn,_,bal⟩ i hi; have e := bal (i+1) hi
    simp only [incoming,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel] at e
    linarith [mul_nonneg (non m le_rfl) (nn (i+1) hi)]
  · intro mono; have bound i (hi : i≤m) : r i ≤ r m := by
      have step j (hj : j≤m) (ij : i≤j) : r i ≤ r j := by
        induction j,ij using Nat.le_induction with
        | base => rfl
        | succ k ik ih => exact (ih (by omega)).trans (mono k (by omega))
      exact step m le_rfl hi
    have pos : 0<r m := by
      by_contra! h; have z i (hi : i ∈ range (m+1)) : r i=0 := by
        have lim : i≤m := by simpa using hi
        linarith [non i lim,bound i lim]
      linarith [sum_eq_zero z]
    let d : ℕ → ℝ := fun i ↦ r i-if i=0 then 0 else r (i-1)
    have partialSum k : (∑ i ∈ range (k+1),d i)=r k := by
      induction k with
      | zero => simp [d]
      | succ k ih => rw [sum_range_succ,ih]; simp [d]
    refine ⟨fun i ↦ d i/r m,?_,?_,?_⟩
    · intro i hi; apply div_nonneg _ pos.le; cases i with
      | zero => simpa [d] using non 0 hi
      | succ k => simpa [d] using sub_nonneg.mpr (mono k (by omega))
    · rw [← sum_div,partialSum,div_self pos.ne']
    · intro i _; dsimp [incoming,d]; field_simp; ring

end MathlibExt.Probability.CountdownStationaryInversion
