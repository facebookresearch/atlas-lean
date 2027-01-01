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
# Noisy readouts of one survivor per ticket pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models a flat source by uniform tickets on a set. The random
paired support and mixed-cumulant detector inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PairedKeeperMixedSkewRigidity

/-- **Mixed cumulant registers for exactly one keeper per disjoint ticket pair.**
Read covariance and the third cumulant with the first index repeated. Different
pairs are independent. For partners, their centered indicators are negatives of
each other; the centered Bernoulli third moment equals its variance times $1-2p$.
For distinct detectors measuring gain times the keeper indicator, additive errors with
finite third absolute moments, mutually independent and independent of the indicators,
contribute no mixed cumulant. No marginal variance or marginal skew is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan treats a flat law as uniform tickets from a support. The
paired support and the mixed-register observation model are defined here. -/
noncomputable def registers {I : Type*} [DecidableEq I] (m : I → I) (p g : I → ℝ) (i j : I) :=
  let c := if m i=j then -(g i*g j)*(p i*(1-p i)) else 0
  (c,c*(g i*(1-2*p i)))

private theorem separate (p q a b A B : ℝ) (pg : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B)
    (v : a * b * (p * (1 - p)) = A * B * (q * (1 - q)))
    (s : a * (1 - 2 * p) = A * (1 - 2 * q))
    (t : b * (1 - 2 * p) = B * (1 - 2 * q)) : p = q ∧ a * b = A * B ∧ (2 * p ≠ 1 → a = A) := by
  have sq : a*b*(1-2*p)^2=A*B*(1-2*q)^2 := by linear_combination b*(1-2*p)*s+A*(1-2*q)*t
  have prod : a*b=A*B := by linear_combination sq+4*v
  rw [←prod] at sq; have e := mul_left_cancel₀ (mul_pos pg.1 pg.2.1).ne' sq
  have fact : (p-q)*(p+q-1)=0 := by linear_combination e/4
  have same : p=q := by
    rcases mul_eq_zero.mp fact with l|r
    · exact sub_eq_zero.mp l
    · have h : (a+A)*(p-q)=0 := by linear_combination -s+(A-a)*r
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (add_pos pg.1 pg.2.2.1).ne')
  subst q; exact ⟨rfl,prod,fun ne ↦ mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm ne)) s⟩

/-- **Mixed readings recover the partners, weights, and exactly the observable gains.**
For disjoint pairs the partner maps are fixed-point-free involutions. The algebraic equivalence
below holds more generally for fixed-point-free maps. With complementary interior retention
weights and positive detector gains, equal off-diagonal registers force the same partner and
retention weight at every site. For a biased pair each gain is fixed; for a fair pair exactly the
gain product is fixed. These conditions are also sufficient without any cross-pair calibration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan defines flat sources by their finite support. The
hidden-pair classification from covariance and oriented mixed skew, including the fair-pair
gauge, is derived here. -/
theorem identify {I : Type*} [DecidableEq I] (m M : I → I) (p q g G : I → ℝ)
    (free : ∀ i, m i ≠ i ∧ M i ≠ i)
    (pos : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ q i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < g i ∧ 0 < G i)
    (comp : ∀ i, p (m i) = 1 - p i ∧ q (M i) = 1 - q i) :
    (∀ i j,i≠j → registers m p g i j=registers M q G i j) ↔
      m=M ∧ p=q ∧ ∀ i,g i*g (m i)=G i*G (m i) ∧ (2*p i≠1 → g i=G i) := by
  constructor
  · intro obs
    have nz i : -(g i*g (m i))*(p i*(1-p i))≠0 :=
      mul_ne_zero (neg_ne_zero.mpr (mul_pos (pos i).2.2.1 (pos _).2.2.1).ne')
        (mul_pos (pos i).1.1 (sub_pos.mpr (pos i).1.2)).ne'
    have mates : m=M := by
      funext i; by_contra ne; have h := congrArg Prod.fst (obs i (m i) (free i).1.symm)
      simp only [registers,ite_true,ite_eq_right (Ne.symm ne)] at h; exact nz i h
    subst M
    have vv i := congrArg Prod.fst (obs i (m i) (free i).1.symm)
    have ss i := congrArg Prod.snd (obs i (m i) (free i).1.symm)
    simp only [registers,ite_true] at vv ss
    have ratio i : g i*(1-2*p i)=G i*(1-2*q i) := by
      apply mul_left_cancel₀ (nz i); rw [vv i]; exact (vv i) ▸ ss i
    have data i := separate (p i) (q i) (g i) (g (m i)) (G i) (G (m i))
      ⟨(pos i).2.2.1,(pos _).2.2.1,(pos i).2.2.2,(pos _).2.2.2⟩
      (by linear_combination -(vv i)) (ratio i) (by
        have h := ratio (m i); rw [(comp i).1,(comp i).2] at h; linear_combination -h)
    exact ⟨rfl,funext (fun i ↦ (data i).1),fun i ↦ (data i).2⟩
  · rintro ⟨rfl,rfl,h⟩ i j _; by_cases hit : m i=j
    · subst j; dsimp only [registers]; simp only [ite_true,(h i).1]
      by_cases fair : 2*p i=1
      · simp [fair]
      · rw [(h i).2 fair]
    · simp [registers,hit]

end MathlibExt.InformationTheory.PairedKeeperMixedSkewRigidity
