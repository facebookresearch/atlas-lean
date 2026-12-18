/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Even frequency tuples determine joint moments of fair-bit tests.**
Take any finite family of real scores on the same uniform Boolean word. Their expected
product is a sum of products of Walsh coefficients: choose one frequency set per score
and keep the tuple exactly when every position occurs an even number of times. Taking
absolute values of the coefficient products gives an upper bound for the magnitude of
the expected product. The scores can have different degrees, and an empty family is allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.37(a), Eq. (9.18), p. 277, which asks for the even moment and
its absolute-coefficient upper bound for one homogeneous score. The joint formula for distinct
real tests, arbitrary order and unrestricted degrees is proved here. -/
theorem joint_walsh_moment {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → BoolCube n → ℝ) :
    let keep := fun t : ι → Finset (Fin n) => ∀ j, Even ((univ.filter fun i => j ∈ t i).card)
    let w := fun t : ι → Finset (Fin n) => ∏ i, boolFourierCoeff n (f i) (t i)
    (𝔼 x, ∏ i, f i x) = ∑ t with keep t, w t ∧
      |𝔼 x, ∏ i, f i x| ≤ ∑ t with keep t, ∏ i, |boolFourierCoeff n (f i) (t i)| := by
  classical
  intro keep w
  have factor (t : ι → Finset (Fin n)) x : (∏ i,cubeChi n (t i) x)=
      ∏ j, cubeVal (x j)^(univ.filter fun i => j∈t i).card := by
    have e i : cubeChi n (t i) x=∏ j,if j∈t i then cubeVal (x j) else 1 := by simp [cubeChi]
    simp_rw [e]; rw [prod_comm]; apply prod_congr rfl; intro j _; rw [← prod_filter]; simp
  have avg (t : ι → Finset (Fin n)) : (𝔼 x,∏ i,cubeChi n (t i) x)=if keep t then 1 else 0 := by
    by_cases e : keep t
    · rw [ite_eq_left e]; have z x : (∏ i,cubeChi n (t i) x)=1 := by
        rw [factor]; apply prod_eq_one; intro j _; cases hx : x j <;> simp [e j]
      simp_rw [z]; exact Fintype.expect_const _
    · rw [ite_eq_right e]; obtain ⟨j,odd⟩ := not_forall.mp e
      have oj := Nat.not_even_iff_odd.mp odd
      let Z := fun x => ∏ i,cubeChi n (t i) x
      have neg x : Z (flipCoord x j)= -Z x := by
        have flip i : cubeChi n (t i) (flipCoord x j)=
            (if j∈t i then (-1:ℝ) else 1)*cubeChi n (t i) x := by
          rw [cubeChi_flipCoord]; split_ifs <;> ring
        dsimp only [Z]; simp_rw [flip]
        rw [prod_mul_distrib, ← prod_filter,prod_const,oj.neg_one_pow,neg_one_mul]
      have h := expect_comp_flipCoord Z j; simp_rw [neg,expect_neg_distrib] at h
      change (𝔼 x,Z x)=0; linarith
  have expand x : (∏ i,f i x)=∑ t,w t*(∏ i,cubeChi n (t i) x) := by
    dsimp only [w]; simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i S => boolFourierCoeff n (f i) S*cubeChi n S x)]
    simp_rw [sum_boolFourierCoeff_mul_cubeChi]
  have h : (𝔼 x,∏ i,f i x)=∑ t with keep t,w t := by
    simp_rw [expand,expect_sum_comm, ← mul_expect,avg]; rw [sum_filter]
    apply sum_congr rfl; intro t _; split_ifs <;> ring
  refine ⟨h,?_⟩; rw [h]; apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun t _ => by simp [w,abs_prod]

end BooleanCube
