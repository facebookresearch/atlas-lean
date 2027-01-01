/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The low- and high-rate branches of an earnings notch -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NotchRevenuePartner

/-- **Receipts and lost surplus at a population bunching width.** A unit mass of workers
has normalized excess earning potential $s$ uniformly distributed on $[0,1]$, with
actual monetary scale $A>0$. The model takes the response to width $x∈[0,1]$ as given:
workers below $x$ bunch at the exempt threshold, losing real surplus $(As)^2/2$; those
above it retain their earnings and pay a fixed charge $(Ax)^2/2$. The threshold tie has
zero mass. Tax payments are transfers rather than real losses. The pair gives receipts
and total forgone surplus in the same units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, measures surplus.
The population accounts conditional on the stated bunching rule are defined here. -/
def accounts (A x : ℝ) := ((∫ _ in x..(1 : ℝ), (A * x) ^ 2 / 2),∫ s in (0 : ℝ)..x, (A * s) ^ 2 / 2)

/-- **Two notch widths with equal revenue and their welfare ranking.** Let $A>0$. On $[0,1]$ the
width paired with $x$ is $j=(1-x+\sqrt{(1-x)(1+3x)})/2$. A width yields the same receipts
exactly if it is $x$ or $j$. The branches meet only at $2/3$, the unique maximizer of
receipts, where revenue is $2A^2/27$. At zero and one the other endpoint is the partner.
The two policies' surplus losses are ordered strictly by their widths: at equal revenue
the narrower notch is better unless the branches meet. None of these conclusions
identifies a width from receipts alone away from their maximum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns aggregate
surplus. The equal-revenue ambiguity and strict loss comparison are proved here. -/
theorem partners (A : ℝ) (scale : 0 < A) :
    let R := fun x => (accounts A x).1; let W := fun x => (accounts A x).2
    let J := fun x : ℝ => (1 - x + Real.sqrt ((1 - x) * (1 + 3 * x))) / 2
    R (2 / 3)=2 * A ^ 2 / 27 ∧ J 0=1 ∧ J 1=0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      J x ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ y ∈ Set.Icc (0 : ℝ) 1, R y=R x ↔ y=x ∨ y=J x) ∧
      (J x=x ↔ x=2 / 3) ∧ R x ≤ R (2 / 3) ∧ (R x=R (2 / 3) ↔ x=2 / 3) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, W x < W y ↔ x < y := by
  intro R W J
  have revenue x : R x=A ^ 2 / 2 * (x ^ 2 * (1 - x)) := by
    dsimp [R, accounts]; rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have loss x : W x=A ^ 2 * x ^ 3 / 6 := by
    dsimp [W, accounts]; have eq s : (A * s) ^ 2 / 2=A ^ 2 / 2 * s ^ 2 := by ring
    simp_rw [eq]; rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have coeff : 0 < A ^ 2 / 2 := by positivity
  refine ⟨by rw [revenue]; ring, by norm_num [J], by norm_num [J], ?_⟩; intro x hx
  let r := Real.sqrt ((1 - x) * (1 + 3 * x)); have n := sub_nonneg.mpr hx.2
  have sq : r ^ 2=(1 - x) * (1 + 3 * x) := Real.sq_sqrt (mul_nonneg n (by linarith [hx.1]))
  have nn : 0 ≤ r := Real.sqrt_nonneg _; have left := hx.1; have right := hx.2
  have form : J x=(1 - x + r) / 2 := rfl
  have lo : 1 - x ≤ r := by nlinarith only [sq, nn, n, mul_nonneg n left]
  have hi : r ≤ 1 + x := by nlinarith only [sq, left, nn, sq_nonneg x]
  have poly : (J x) ^ 2 + (x - 1) * J x + x ^ 2 - x=0 := by rw [form]; linear_combination sq / 4
  have inj y : R y=R x ↔ y ^ 2 * (1 - y)=x ^ 2 * (1 - x) := by
    rw [revenue, revenue]; exact mul_right_inj' coeff.ne'
  have refineRoots (y : ℝ) (ny : 0 ≤ y) (eq : y ^ 2 + (x - 1) * y + x ^ 2 - x=0) : y=x ∨ y=J x := by
    have fact : (y - J x) * (y - (1 - x - r) / 2)=0 := by rw [form]; linear_combination eq - sq / 4
    rcases mul_eq_zero.mp fact with u|u
    · exact Or.inr (sub_eq_zero.mp u)
    · have yz : y=0 := by linarith only [u, ny, lo]
      rw [yz] at eq; have f : x * (x - 1)=0 := by linarith only [eq]
      rcases mul_eq_zero.mp f with z|one
      · exact Or.inl (yz.trans z.symm)
      · have ox : x=1 := by linarith
        rw [ox, yz]; right; norm_num [J]
  have same y :
      y ^ 2 * (1 - y)=x ^ 2 * (1 - x) ↔ (y - x) * (y ^ 2 + (x - 1) * y + x ^ 2 - x)=0 := by
    constructor <;> intro z <;> linarith only [z]
  have gap : R (2 / 3) - R x=A ^ 2 / 2 * (x - 2 / 3) ^ 2 * (x + 1 / 3) := by
    rw [revenue, revenue]; ring
  have factor : 0 < x + 1 / 3 := by linarith
  refine ⟨⟨by rw [form]; linarith, by rw [form]; linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; rw [inj, same, mul_eq_zero, sub_eq_zero]; constructor
    · rintro (eq|eq)
      · exact Or.inl eq
      · exact refineRoots y hy.1 eq
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr poly
  · constructor
    · intro eq; rw [eq] at poly; have s : x * (3 * x - 2)=0 := by linarith only [poly]
      rcases mul_eq_zero.mp s with z|e
      · rw [z] at eq; norm_num [J] at eq
      · linarith
    · intro eq; rw [eq]; norm_num [J, show (1 - (2 / 3 : ℝ)) * (1 + 3 * (2 / 3))=1 by norm_num]
  · linarith only [gap, mul_nonneg (mul_nonneg coeff.le (sq_nonneg (x - 2 / 3))) factor.le]
  · constructor
    · intro eq; by_contra ne; linarith only [eq, gap,
        mul_pos (mul_pos coeff (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) factor]
    · rintro rfl; rfl
  · intro y hy; rw [loss, loss]; have z := sq_pos_of_pos scale
    constructor
    · intro h; by_contra! no
      nlinarith only [h, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 no 3) z.le]
    · intro lt
      nlinarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt hx.1 (by decide : 3 ≠ 0)) z]

end MathlibExt.GameTheory.NotchRevenuePartner
