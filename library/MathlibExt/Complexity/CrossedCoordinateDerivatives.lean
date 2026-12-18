/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Function
open scoped BigOperators

/-- **A signed product expectation equals a pairing of crossed coordinate derivatives.**
On the uniform bit cube let $f$ be unchanged by flipping $i$, and let $g$ be unchanged by
flipping a different position $j$. Write $D_k u$ for half the value with bit $k$ set to true
minus half the value with that bit set to false. Then weighting $fg$ by the two bit signs
has the same expectation as multiplying $D_j f$ by $D_i g$. Both scores may be real-valued.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.19, p. 62, which asks for an identity between a signed
product and a product of crossed derivatives for two tests ignoring different bits. The finite
flip-averaging proof is given here. -/
theorem crossed_coordinate_derivatives {n : ℕ} (f g : BoolCube n → ℝ) {i j : Fin n}
    (ne : i ≠ j) (hf : ∀ x, f (flipCoord x i) = f x) (hg : ∀ x, g (flipCoord x j) = g x) :
    let D := fun (k : Fin n) (u : BoolCube n → ℝ) x =>
      (u (update x k true) - u (update x k false)) / 2
    (𝔼 x, cubeVal (x i) * cubeVal (x j) * f x * g x) = 𝔼 x, D j f x * D i g x := by
  intro D
  have one (k : Fin n) (h u : BoolCube n → ℝ) (inv : ∀ x, h (flipCoord x k)=h x) :
      (𝔼 x,cubeVal (x k)*h x*u x)=𝔼 x,h x*D k u x := by
    let z x := cubeVal (x k)*h x*u x
    have e := expect_comp_flipCoord z k
    have term x : z x+z (flipCoord x k)=2*(h x*D k u x) := by
      simp only [z,inv,flipCoord_apply_self,cubeVal_not,D]
      dsimp only [flipCoord]
      cases b : x k
      · have t : update x k false=x := b ▸ update_eq_self k x
        rw [t]; simp; ring
      · have t : update x k true=x := b ▸ update_eq_self k x
        rw [t]; simp; ring
    have t := expect_congr (s := univ) rfl fun x _ => term x
    rw [expect_add_distrib,e, ← mul_expect] at t; change (𝔼 x,z x)=_; linarith
  have eq : (𝔼 x,cubeVal (x i)*cubeVal (x j)*f x*g x)=
      𝔼 x,cubeVal (x j)*(cubeVal (x i)*g x)*f x := expect_congr rfl fun _ _ => by ring
  rw [eq,one j (fun x => cubeVal (x i)*g x) f (by intro x; simp [ne,hg])]
  have commute x c : update (flipCoord x i) j c=flipCoord (update x j c) i := by
    funext k; by_cases h : k=i
    · subst k; simp [ne]
    by_cases h' : k=j
    · subst k; simp [ne.symm]
    simp [update_of_ne h',flipCoord_apply_of_ne _ h]
  have inv x : D j f (flipCoord x i)=D j f x := by dsimp only [D]; simp_rw [commute,hf]
  calc (𝔼 x,cubeVal (x i)*g x*D j f x) = 𝔼 x,cubeVal (x i)*D j f x*g x :=
         expect_congr rfl fun _ _ => by ring
       _ = _ := one i (D j f) g inv

end BooleanCube
