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
# Binary walk clocks seen through shared-horizon replicas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan squares
finite walk transitions. The common-horizon replicated slope experiment and its inverse are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedShortClockReplicaSlopes

/-- **Slope moments of walks run on a common hidden clock.** A binary transition maps
an initial one-probability $x$ to $b+ax$, so that the two-step slope is $a^2$. Replicas
are independent given an exogenous one- or two-step clock, with the same transition
kernel conditional on either horizon. With one-step probability $t$, the product of $n$
endpoint contrasts averages to the mixture of these two slope powers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan
composes ordinary walk transitions. This replicated clock response is defined here. -/
def moment (a t : ℝ) (n : ℕ) := t*a^n+(1-t)*(a^2)^n

/-- **Three slope moments and one intercept identify a nondegenerate short clock.**
Both candidate one-step slopes are nonzero and strictly between minus one and one; both
clock probabilities are interior. Equality of the first three slope moments determines
the signed one-step slope and the one-step probability. The pooled intercept from a zero
initial one-probability then uniquely fixes the one-step intercept. The affine coefficients
need no additional probability restrictions for this inverse.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan gives
transition powers for two steps. The hidden-clock identifiability result for replicated binary
transitions is proved here. -/
theorem identify (a b t A B u : ℝ) (ha : -1 < a ∧ a < 1 ∧ a ≠ 0)
    (hA : -1 < A ∧ A < 1 ∧ A ≠ 0) (ht : 0 < t ∧ t < 1) (hu : 0 < u ∧ u < 1) :
    let intercept := fun a b t : ℝ ↦ t*b+(1-t)*(b+a*b)
    ((∀ i : Fin 3,moment a t (i.val+1)=moment A u (i.val+1)) ∧
      intercept a b t=intercept A B u) ↔ a=A ∧ b=B ∧ t=u := by
  intro intercept; constructor
  · rintro ⟨obs,base⟩
    have one : moment a t 1=moment A u 1 := obs 0
    have two : moment a t 2=moment A u 2 := obs 1
    have three : moment a t 3=moment A u 3 := obs 2
    have sep : a-a^2≠0 := by
      intro h; have z : a*(1-a)=0 := by linear_combination h
      exact mul_ne_zero ha.2.2 (sub_ne_zero.mpr ha.2.1.ne') z
    have var : moment a t 2-(moment a t 1)^2≠0 := by
      have eq : moment a t 2-(moment a t 1)^2=t*(1-t)*(a-a^2)^2 := by unfold moment; ring
      rw [eq]; exact mul_ne_zero (mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne') (pow_ne_zero 2 sep)
    have id (x p : ℝ) : moment x p 2=(x+x^2)*moment x p 1-x^3 ∧
        moment x p 3=(x+x^2)*moment x p 2-x^3*moment x p 1 := by unfold moment; constructor <;> ring
    obtain ⟨l,h⟩ := id a t; obtain ⟨L,H⟩ := id A u
    rw [← one,← two] at L; rw [← one,← two,← three] at H
    have sums : a+a^2=A+A^2 := by
      apply mul_right_cancel₀ var; linear_combination H-h+moment a t 1*(l-L)
    have cube : a^3=A^3 := by linear_combination l-L+moment a t 1*sums
    have product : (a-A)*(a^2+a*A+A^2)=0 := by linear_combination cube
    have factor : 0 < a^2+a*A+A^2 := by nlinarith only [sq_nonneg (a+2*A),sq_pos_of_ne_zero ha.2.2]
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right factor.ne')
    subst A; have rate : t=u := by
      apply mul_right_cancel₀ sep; dsimp [moment] at one; linear_combination one
    subst u; have nz : 0 < t+(1-t)*(1+a) :=
      add_pos ht.1 (mul_pos (sub_pos.mpr ht.2) (by linarith [ha.1]))
    refine ⟨rfl,?_,rfl⟩; apply mul_right_cancel₀ nz.ne'
    dsimp [intercept] at base; linear_combination base
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨fun _ ↦ rfl,rfl⟩

end MathlibExt.Probability.SharedShortClockReplicaSlopes
