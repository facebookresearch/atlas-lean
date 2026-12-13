/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Discounted first hits and an unidentified clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting times, pp. 35–37. Vadhan uses finite transition tables to analyze
hitting times. This inverse from target-stopped discounted readings is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DiscountedHitClockGauge
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **First-step fit to a target-stopped discounted hit table.** A start at the target
receives one without a transition. For every other start, average the target column over
one transition and discount once. The diagonal first-step equation is not imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting times, pp. 35–37. Vadhan studies hitting times in finite walks.
This discounted target-stopping observation model is defined here. -/
def fits (P H : Matrix I I ℝ) (z : ℝ) := (∀ j,H j j=1) ∧
  ∀ i j,i≠j → H i j=z*(P*H) i j

/-- **The only discounted first-hit ambiguity is a common change of holding clock.**
On a finite state set, suppose the observed entries are at most one and fit a nonnegative
stochastic reference at a discount strictly between zero and one. At a second discount also
strictly between zero and one, a stochastic table fits precisely when its discounted
identity-minus-transition matrix agrees with the reference after normalization by one minus
its respective discount. At a known discount this identifies
the whole transition table. No irreducibility or invertibility of the original walk is needed;
the observed hit table itself is invertible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting times, pp. 35–37. Vadhan describes finite transition tables and
target hitting. The complete clock ambiguity of a discounted first-hit table is derived here. -/
theorem gauge (P Q H : Matrix I I ℝ) (z u : ℝ) (hz : 0 < z ∧ z < 1)
    (bound : ∀ i j, H i j ≤ 1) (np : ∀ i j, 0 ≤ P i j)
    (rp : ∀ i, (∑ j, P i j) = 1) (rq : ∀ i, (∑ j, Q i j) = 1) (ref : fits P H z) :
    let G := fun (K : Matrix I I ℝ) (t : ℝ) ↦ (1 : Matrix I I ℝ)-t • K
    IsUnit H.det ∧ (fits Q H u ↔ (1-z) • G Q u=(1-u) • G P z) := by
  classical
  intro G
  let D := fun (K : Matrix I I ℝ) t i ↦ 1-t*(K*H) i i
  have id (K : Matrix I I ℝ) (t : ℝ) (f : fits K H t) : G K t*H=diagonal (D K t) := by
    ext i j; simp only [G,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,diagonal_apply]; split_ifs with e
    · subst j; rw [f.1]
    · exact sub_eq_zero.mpr (f.2 i j e)
  have pos i : 0<D P z i := by
    have b : (P*H) i i ≤ 1 := by
      rw [Matrix.mul_apply,← rp i]; apply sum_le_sum; intro j _
      exact mul_le_of_le_one_right (np i j) (bound j i)
    have le := mul_le_mul_of_nonneg_left b hz.1.le; dsimp [D]; linarith [hz.2]
  have det := congrArg Matrix.det (id P z ref); rw [det_mul,det_diagonal] at det
  have inv : IsUnit H.det := isUnit_iff_ne_zero.mpr (fun h ↦ by
    rw [h,mul_zero] at det; exact (prod_pos (fun i _ ↦ pos i)).ne' det.symm)
  have form K t (f : fits K H t) i j : G K t i j=D K t i*H⁻¹ i j := by
    have eq := congrArg (· * H⁻¹) (id K t f)
    rw [Matrix.mul_assoc,mul_nonsing_inv H inv,Matrix.mul_one] at eq
    rw [eq,diagonal_mul]
  have total K t (r : ∀ i,(∑ j,K i j)=1) i : (∑ j,G K t i j)=1-t := by
    simp [G,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,sum_sub_distrib,← mul_sum,r]
  refine ⟨inv,?_⟩; constructor
  · intro cmp; ext i j; change (1-z)*G Q u i j=(1-u)*G P z i j
    rw [← total P z rp i,← total Q u rq i]; simp_rw [form P z ref i,form Q u cmp i]
    rw [← mul_sum,← mul_sum]; ring
  · intro h; refine ⟨ref.1,?_⟩; intro i j ne
    have eq := congrArg (· * H) h; rw [Matrix.smul_mul,Matrix.smul_mul,id P z ref] at eq
    have atij := congrFun (congrFun eq i) j
    simp only [Matrix.smul_apply,smul_eq_mul,diagonal_apply_ne _ ne,mul_zero,G,Matrix.sub_mul,
      Matrix.one_mul,Matrix.smul_mul,Matrix.sub_apply] at atij
    exact sub_eq_zero.mp ((mul_eq_zero.mp atij).resolve_left (sub_pos.mpr hz.2).ne')

end MathlibExt.Probability.DiscountedHitClockGauge
