/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The root of discarded Fourier energy is stable under score perturbations.**
Fix the frequencies to retain for real functions on the uniform bit cube. The absolute
change in the square root of the energy outside that set is bounded by the root mean
square of the score change. A tail of size at most $a$ and a perturbation of squared size
at most $b$ therefore give a new tail at most $(\sqrt a+\sqrt b)^2$. Equality is possible
for every nonnegative pair $a,b$ if even a single frequency is discarded.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.17, p. 87, which asks to transfer spectral concentration to a
second score close in squared mean distance with factor two. The sharper root-energy estimate
and its sharpness are proved here. -/
theorem spectral_tail_perturbation {n : ℕ} (keep : Finset (Finset (Fin n))) :
    let E := fun h : BoolCube n → ℝ => ∑ S ∈ keepᶜ, boolFourierCoeff n h S ^ 2
    (∀ f g, |sqrt (E f) - sqrt (E g)| ≤ sqrt (𝔼 x, (f x-g x)^2)) ∧
      (∀ f g a b, E f ≤ a → (𝔼 x, (f x-g x)^2) ≤ b → E g ≤ (sqrt a+sqrt b)^2) ∧
        ∀ S ∉ keep, ∀ a ≥ (0:ℝ), ∀ b ≥ (0:ℝ), ∃ f g,
          E f = a ∧ (𝔼 x, (f x-g x)^2) = b ∧ E g = (sqrt a+sqrt b)^2 := by
  intro E
  let v (f : BoolCube n → ℝ) : EuclideanSpace ℝ (Finset (Fin n)) :=
    WithLp.toLp 2 (fun S => if S ∈ keep then 0 else boolFourierCoeff n f S)
  have norm f : ‖v f‖ = sqrt (E f) := by
    rw [EuclideanSpace.norm_eq]; dsimp only [v,E]; apply congrArg sqrt
    rw [show keepᶜ = univ.filter (fun S => S ∉ keep) by ext S; simp,sum_filter]
    exact sum_congr rfl fun S _ => by by_cases h : S ∈ keep <;> simp [h,Real.norm_eq_abs]
  have diff f g : v f-v g = v (fun x => f x-g x) := by
    ext S; simp only [v,WithLp.ofLp_sub,Pi.sub_apply,boolFourierCoeff_sub]
    split_ifs <;> simp
  have le f g : |sqrt (E f)-sqrt (E g)| ≤ sqrt (𝔼 x,(f x-g x)^2) := by
    rw [← norm,← norm]; apply (abs_norm_sub_norm_le ..).trans
    rw [diff,norm,expect_sq_eq_sum_boolFourierCoeff_sq]; apply sqrt_le_sqrt
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _); intros; positivity
  refine ⟨le,?_,?_⟩
  · intro f g a b ha hb; have h := (abs_le.mp (le f g)).1
    have step : sqrt (E g) ≤ sqrt a+sqrt b := by linarith [sqrt_le_sqrt ha,sqrt_le_sqrt hb]
    rw [← sq_sqrt (show 0 ≤ E g from sum_nonneg fun _ _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) step 2
  · intro S hS a ha b hb; let w t (x : BoolCube n) := t*cubeChi n S x
    have energy t : E (w t)=t^2 := by
      dsimp only [E,w]; simp_rw [boolFourierCoeff_const_mul,boolFourierCoeff_cubeChi]
      simp [hS,eq_comm]
    refine ⟨w (sqrt a),w (sqrt a+sqrt b),(energy _).trans (sq_sqrt ha),?_,energy _⟩
    have point x : (w (sqrt a) x-w (sqrt a+sqrt b) x)^2=b := by
      dsimp [w]; linear_combination (sqrt b)^2*(cubeChi_mul_self n S x) + sq_sqrt hb
    simp_rw [point]; simp

end BooleanCube
