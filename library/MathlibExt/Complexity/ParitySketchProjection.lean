/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Classical in
/-- **Least square error of a fixed parity sketch.**
On $n$ uniform signs, observe a fixed list of $m$ parities. Let $K$ consist of the sign
words giving positive answers to all measurements. Retain a frequency if its parity is
positive on every word in $K$. For any real target, the sum of its retained Fourier terms
is a function of the sketch. For every real decoder its mean squared prediction error
is the sum of the squared omitted coefficients plus its mean squared discrepancy from
that retained sum. Thus the omitted mass is the exact minimum error, even for redundant
measurements or an empty sketch.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Propositions 3.11–3.12, pp. 72–73, and the Poisson summation formula, p. 78,
give Fourier formulas for subspaces and affine restrictions. The least-squares
characterization and exact error for the supplied parity measurements are proved here. -/
theorem parity_sketch_projection {n m : ℕ} (A : Fin m → Finset (Fin n)) (f : BoolCube n → ℝ) :
    let obs := fun (x : BoolCube n) (j : Fin m) => cubeChi n (A j) x
    let keep := fun S : Finset (Fin n) => ∀ z, (∀ j, obs z j=1) → cubeChi n S z=1
    let p := fun x => ∑ S, if keep S then boolFourierCoeff n f S*cubeChi n S x else 0
    let loss := fun g : (Fin m → ℝ) → ℝ => 𝔼 x, (f x-g (obs x))^2
    (∃ g : (Fin m → ℝ) → ℝ, ∀ x, g (obs x)=p x) ∧ ∀ g,
      loss g = (∑ S, if keep S then 0 else boolFourierCoeff n f S^2) + 𝔼 x, (p x-g (obs x))^2 := by
  classical
  intro obs keep p loss
  have inv {x y} (eq : obs x=obs y) S (h : keep S) : cubeChi n S x = cubeChi n S y := by
    have matchObs j : obs (cubeMul x y) j=1 := by
      dsimp [obs]; rw [cubeChi_cubeMul]; have same := congrFun eq j
      change cubeChi n (A j) x = cubeChi n (A j) y at same; simp [same]
    have e := h (cubeMul x y) matchObs; rw [cubeChi_cubeMul] at e
    rcases cubeChi_eq_one_or_neg_one S x with a|a <;>
      rcases cubeChi_eq_one_or_neg_one S y with b|b <;>
      first | exact a.trans b.symm | exfalso; rw [a,b] at e; norm_num at e
  constructor
  · let g (v : Fin m → ℝ) := if h : ∃ x, obs x=v then p h.choose else 0
    refine ⟨g,fun x => ?_⟩; dsimp [g]; split
    · rename_i h; dsimp [p]; apply sum_congr rfl; intro S _
      by_cases k : keep S
      · simp [k,inv h.choose_spec S k]
      · simp [k]
    · next h => exact (h ⟨x,rfl⟩).elim
  intro g; let h x := g (obs x)
  have van S (no : ¬keep S) : boolFourierCoeff n h S=0 := by
    change ¬∀ z, _ → _ at no; push Not at no; obtain ⟨z,k,ne⟩ := no
    have neg := (cubeChi_eq_one_or_neg_one S z).resolve_left ne
    have stable x : h (cubeMul x z) = h x := by
      apply congrArg g; funext j; change cubeChi n (A j) (cubeMul x z) = _
      rw [cubeChi_cubeMul]; have e := k j; change cubeChi n (A j) z = 1 at e; simp [e,obs]
    have tr := expect_comp_cubeMul (fun x => h x*cubeChi n S x) z
    simp only [stable,cubeChi_cubeMul,neg,mul_neg,mul_one,expect_neg_distrib] at tr
    rw [boolFourierCoeff_eq_expect]; linarith
  have co S : boolFourierCoeff n p S = if keep S then boolFourierCoeff n f S else 0 := by
    let a T := if keep T then boolFourierCoeff n f T else 0
    have repr : p = fun x => ∑ T, a T*cubeChi n T x := by
      funext x; apply sum_congr rfl; intro T _; by_cases k : keep T <;> simp [a,k]
    rw [repr,boolFourierCoeff_sum_mul_cubeChi]
  change (𝔼 x, (f x-h x)^2) = _ + 𝔼 x, (p x-h x)^2
  rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_sq_eq_sum_boolFourierCoeff_sq, ← sum_add_distrib]
  apply sum_congr rfl; intro S _; rw [boolFourierCoeff_sub,boolFourierCoeff_sub,co]
  by_cases k : keep S <;> simp [k,van]

end BooleanCube
