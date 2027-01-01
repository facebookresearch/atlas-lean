/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Changing selector odds across polynomial evaluation addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan forms codewords by evaluating polynomials over finite
fields. The real two-word selector and its moment observations are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AffineSelectorCrossingWord
open Polynomial

/-- **Mean and variance of a word read through an increasing affine selector.**
On the interval from $a$ to $b>a$ the probability of the upper-indexed head
is $(x-a)/(b-a)$. The first symbol is $p(x)$ and the second is
$p(x)+(b-a)d(x)$; they need not be ordered by value. The polynomial readout
formulas extend to all real addresses, without a probability interpretation
outside the interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes messages by polynomial evaluation. The real
two-head moment channel with an address-dependent selector is defined here. -/
noncomputable def readout (a b : ℝ) (p d : ℝ[X]) (x : ℝ) :=
  (p.eval x+(x-a)*d.eval x,(x-a)*(b-x)*(d.eval x)^2)

private theorem parity (x a b : ℝ) (p : ℝ[X]) (nz : p ≠ 0) :
    rootMultiplicity x ((X-C a)*(X-C b)*p^2)=
      (if x=a then 1 else 0)+(if x=b then 1 else 0)+2*rootMultiplicity x p := by
  have live := mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)
  rw [pow_two,rootMultiplicity_mul (mul_ne_zero live (mul_ne_zero nz nz)),
    rootMultiplicity_mul live,rootMultiplicity_mul (mul_ne_zero nz nz),
    rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]; omega

/-- **Crossings do not conceal selector endpoints, but spare degree permits a second fit.**
Both selector intervals have strictly ordered endpoints. The base and contrast
words of both models have degree at most $k$, and the reference contrast is
nonzero. Suppose the two meters have identical readouts at more than $2k+2$ distinct real
addresses.
Then both endpoints agree. Either the two base and contrast words agree, or
the contrast changes sign and the base absorbs twice its selector-weighted
shift. This second fit exists exactly when the contrast has degree below $k$.
No hypothesis requires the two symbols to differ at either endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes over finite
fields. Recovery of the selector interval and the remaining degree-dependent sign ambiguity are
proved here. -/
theorem fibers (S : Finset ℝ) (k : ℕ) (p d P D : ℝ[X]) (a b A B : ℝ)
    (ab : a < b) (AB : A < B) (nz : d ≠ 0)
    (bound : p.natDegree ≤ k ∧ d.natDegree ≤ k ∧ P.natDegree ≤ k ∧ D.natDegree ≤ k)
    (many : 2 * k + 2 < S.card) :
    let other := p+2*((X-C a)*d)
    ((∀ x∈S,readout a b p d x=readout A B P D x) ↔ a=A ∧ b=B ∧
      ((p=P ∧ d=D) ∨ (d.natDegree<k ∧ P=other ∧ D= -d))) ∧
      (other.natDegree≤k ↔ d.natDegree<k) ∧
      ∀ x,readout a b other (-d) x=readout a b p d x := by
  classical
  intro other
  let m := fun (a : ℝ) (p d : ℝ[X]) ↦ p+(X-C a)*d
  let v := fun (a b : ℝ) (d : ℝ[X]) ↦ (X-C a)*(X-C b)*d^2
  have md a (p d : ℝ[X]) (bp : p.natDegree≤k) (bd : d.natDegree≤k) : (m a p d).natDegree≤k+1 := by
    apply (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    have h := natDegree_mul_le (p:=X-C a) (q:=d); rw [natDegree_X_sub_C] at h; omega
  have vd a b (d : ℝ[X]) (bd : d.natDegree≤k) : (v a b d).natDegree≤2*k+2 := by
    have h := natDegree_mul_le (p:=(X-C a : ℝ[X])) (q:=X-C b); simp only [natDegree_X_sub_C] at h
    have t := natDegree_mul_le (p:=(X-C a)*(X-C b)) (q:=d^2)
    have z : (d^2).natDegree≤2*d.natDegree := natDegree_pow_le
    dsimp only [v]; omega
  have grow : (2*((X-C a)*d)).natDegree=d.natDegree+1 := by
    change (C (2:ℝ)*((X-C a)*d)).natDegree=_
    rw [natDegree_C_mul (by norm_num),natDegree_mul (X_sub_C_ne_zero _) nz,
      natDegree_X_sub_C,Nat.add_comm]
  have limit : other.natDegree≤k ↔ d.natDegree<k := by
    constructor
    · intro h; have z := natDegree_sub_le other p
      rw [show other-p=2*((X-C a)*d) by dsimp only [other]; ring,grow] at z
      have t := max_le h bound.1; omega
    · intro h; exact (natDegree_add_le _ _).trans (max_le bound.1 (by rw [grow]; omega))
  have refl x : readout a b other (-d) x=readout a b p d x := by
    dsimp only [other,readout]; simp; ring
  refine ⟨⟨?_,?_⟩,limit,refl⟩
  · intro obs; have mean : m a p d=m A P D := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
      · intro x hx; simpa [m,readout] using congrArg Prod.fst (obs x hx)
      · have h := max_le (md a p d bound.1 bound.2.1) (md A P D bound.2.2.1 bound.2.2.2); omega
    have var : v a b d=v A B D := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
      · intro x hx; have e := congrArg Prod.snd (obs x hx); dsimp only [readout] at e
        simp [v]; linear_combination -e
      · exact (max_le (vd a b d bound.2.1) (vd A B D bound.2.2.2)).trans_lt many
    have NZ : D≠0 := by
      intro zero
      have h : v a b d≠0 :=
         mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) (pow_ne_zero 2 nz)
      exact h (var.trans (by simp [v,zero]))
    have roots x (hx : x=a ∨ x=b) : x=A ∨ x=B := by
      have e := congrArg (rootMultiplicity x) var; dsimp only [v] at e
      rw [parity _ _ _ _ nz,parity _ _ _ _ NZ] at e
      by_contra! h; rcases hx with rfl|rfl <;> simp [h.1,h.2,ab.ne,Ne.symm ab.ne] at e <;> omega
    rcases roots a (Or.inl rfl) with ha|ha <;> rcases roots b (Or.inr rfl) with hb|hb
    all_goals try (exfalso; linarith only [ab,AB,ha,hb])
    subst A; subst B; refine ⟨rfl,rfl,?_⟩
    have squares := mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) var
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with same|opp
    · left; rw [same] at mean; exact ⟨add_right_cancel mean,same⟩
    · right; have opposite : D= -d := by rw [opp,neg_neg]
      have eq : P=other := by
        dsimp only [m] at mean; rw [opposite] at mean
        dsimp only [other]; linear_combination -mean
      exact ⟨limit.mp (eq ▸ bound.2.2.1),eq,opposite⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨_,rfl,rfl⟩⟩ x _
    · rfl
    · exact (refl x).symm

end MathlibExt.InformationTheory.AffineSelectorCrossingWord
