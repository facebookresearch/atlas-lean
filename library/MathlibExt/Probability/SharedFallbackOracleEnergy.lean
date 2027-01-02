/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Self-consistent shared fallback oracle readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for a population mean from oracle queries.
The hidden score and shared-donor routing inverse is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedFallbackOracleEnergy
open Finset

/-- **Mean and paired-repeat covariance under shared-donor fallback.**
The population is finite. The true score is $m+s z$, with $z$ centered and of unit variance
under the population law. Fix the queried address. One common donor is drawn from that same
standardizing population law, and two iid Bernoulli($b$) switches independent of that donor
decide whether the query and its paired repeat fall back to the donor's score. The covariance of
the two replies is $b^2s^2$ (equal to $bs^2$ at $b=0,1$).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers an oracle average. Shared fallback,
heterogeneous routing rates and the resulting paired measurements are defined here. -/
def registers (m s z b : ℝ) := (m+(1-b)*s*z,(b*s)^2)

/-- **Population consistency resolves the shared donor's unknown location and scale.**
Take a known positive distribution on finitely many addresses. Two standardized score profiles
have mean zero and second moment one. For identification both scales are strictly positive and
all fallback rates lie in $[0,1)$. Even if only the covariance registers agree, the mean
differences satisfy an exact weighted energy identity. If the mean registers also agree, all
standardized scores, population parameters and fallback rates agree. At certain fallback each
profile produces constant readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates population averages. This energy
certificate uses two repeats sharing a draw from the very population being recovered. -/
theorem identify {I : Type*} [Fintype I] (p z Z b B : I → ℝ) (m s M S : ℝ)
    (pp : ∀ i, 0 < p i) (unit : (∑ i, p i) = 1) (spread : 0 < s ∧ 0 < S)
    (rate : ∀ i, b i ∈ Set.Ico (0 : ℝ) 1 ∧ B i ∈ Set.Ico (0 : ℝ) 1)
    (center : (∑ i, p i * z i) = 0 ∧ (∑ i, p i * Z i) = 0)
    (energy : (∑ i, p i * (z i) ^ 2) = 1 ∧ (∑ i, p i * (Z i) ^ 2) = 1) :
    let a := fun i ↦ registers m s (z i) (b i); let A := fun i ↦ registers M S (Z i) (B i)
    ((∀ i,(a i).2=(A i).2) → (∑ i,p i*((a i).1-(A i).1)*(z i-Z i))=
      ∑ i,p i*((s+S)/2-b i*s)*(z i-Z i)^2) ∧
      ((∀ i,a i=A i) ↔ m=M ∧ s=S ∧ z=Z ∧ b=B) ∧
      ∀ i,registers m s (z i) 1=registers m s (Z i) 1 := by
  classical
  intro a A
  have bs i (e : (a i).2=(A i).2) : b i*s=B i*S := by
    change (b i*s)^2=(B i*S)^2 at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact h
    · linarith only [h,mul_nonneg (rate i).1.1 spread.1.le,mul_nonneg (rate i).2.1 spread.2.le]
  have identity (cov : ∀ i,(a i).2=(A i).2) := by
    have each i : p i*((a i).1-(A i).1)*(z i-Z i)=p i*((s+S)/2-b i*s)*(z i-Z i)^2+
        (m-M)*(p i*z i-p i*Z i)+(s-S)/2*(p i*(z i)^2-p i*(Z i)^2) := by
      dsimp only [a,A,registers]; linear_combination -p i*Z i*(z i-Z i)*bs i (cov i)
    have t := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ each i)
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,center.1,center.2,energy.1,energy.2,
      sub_self,mul_zero,add_zero] at t; exact t
  refine ⟨identity,⟨?_,?_⟩,by intro i; simp [registers]⟩
  · intro obs; have cov i := congrArg Prod.snd (obs i); have h := identity cov
    have positive i : 0<(s+S)/2-b i*s := by
      linarith only [bs i (cov i),mul_pos (sub_pos.mpr (rate i).1.2) spread.1,
        mul_pos (sub_pos.mpr (rate i).2.2) spread.2]
    have zero i : p i*((a i).1-(A i).1)*(z i-Z i)=0 := by rw [obs]; ring
    simp only [zero,sum_const_zero] at h
    have parts i := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg
      (mul_pos (pp i) (positive i)).le (sq_nonneg (z i-Z i)))).mp
        h.symm i (mem_univ _)
    have same i : z i=Z i := by
      have t := (mul_eq_zero.mp (parts i)).resolve_left (mul_pos (pp i) (positive i)).ne'
      nlinarith only [t]
    have line i : (m-M)+(s-S)*z i=0 := by
      have e := congrArg Prod.fst (obs i); dsimp only [a,A,registers] at e; rw [←same] at e
      linear_combination e+z i*bs i (cov i)
    have t := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦
      show (m-M)*p i+(s-S)*(p i*z i)=0 by linear_combination p i*line i)
    simp only [sum_add_distrib,←mul_sum,unit,center.1,mul_one,mul_zero,add_zero,sum_const_zero] at t
    have mm := sub_eq_zero.mp t; subst M
    have u := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦
      show (s-S)*(p i*(z i)^2)=0 by linear_combination p i*z i*line i)
    simp only [←mul_sum,energy.1,mul_one,sum_const_zero] at u
    have ss := sub_eq_zero.mp u; subst S
    exact ⟨rfl,rfl,funext same,funext fun i ↦ mul_right_cancel₀ spread.1.ne' (bs i (cov i))⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; intro; rfl

end MathlibExt.Probability.SharedFallbackOracleEnergy
