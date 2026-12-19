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

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open BooleanCube

/-- **One transmitted bit for estimating coordinate correlations.**
Alice sees a uniform word of $n>0$ signs. Bob's word is its coordinatewise product with an
independent noise mask drawn from a finite uniform seed. If Alice sends the sign $f(x)$,
the mean of her message times Bob's $i$th sign equals the mean noise sign at $i$ times
$\hat f(\{i\})$. Noise coordinates need not be independent of one another. The coefficients
are the response slopes: for every sign encoder at least one slope is no larger than
$M=\mathbb E|\sum_i x_i|/n$, and majority, breaking ties positively, gives slope $M$ at
every coordinate. An average over an empty noise seed type means zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.7, pp. 134–135, asks for the transmitted-sign correlation and a
majority comparison with independent coordinate pairs. Theorem 2.33, p. 51, concerns the sum
of singleton coefficients. The formulation for arbitrary finite mask laws and the stated
one-bit guarantee are proved here. -/
theorem one_bit_correlation_survey {n : ℕ} [NeZero n] {R : Type*} [Fintype R]
    (noise : R → BoolCube n) (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) :
    let score := fun x : BoolCube n => ∑ j, cubeVal (x j)
    let maj := fun x => if 0 ≤ score x then (1:ℝ) else -1
    let M := (𝔼 x, |score x|)/n
    (∀ i, (𝔼 x, 𝔼 r, f x*cubeVal (cubeMul x (noise r) i)) =
      boolFourierCoeff n f {i} * (𝔼 r, cubeVal (noise r i))) ∧
      (∀ i, boolFourierCoeff n maj {i} = M) ∧ ∃ i, boolFourierCoeff n f {i} ≤ M := by
  classical
  intro score maj M
  have coeff (g : BoolCube n → ℝ) i : boolFourierCoeff n g {i} = 𝔼 x, g x*cubeVal (x i) := by
    simp [boolFourierCoeff_eq_expect,cubeChi]
  have sumc (g : BoolCube n → ℝ) : ∑ i, boolFourierCoeff n g {i} = 𝔼 x, g x*score x := by
    simp only [coeff,score,mul_sum,expect_sum_comm]
  have eq (i j : Fin n) : boolFourierCoeff n maj {i} = boolFourierCoeff n maj {j} := by
    let e := Equiv.swap i j
    let τ (x : BoolCube n) := x ∘ e
    have invol : Function.Involutive τ := fun x => by funext l; simp [τ,e,Function.comp_def]
    have same x : score (τ x) = score x := Fintype.sum_equiv e _ _ (fun _ => rfl)
    have ident := Fintype.expect_bijective τ invol.bijective
      (fun x => maj x*cubeVal (x j)) (fun x => maj x*cubeVal (x i))
      (fun x => by simp [τ,e,maj,same])
    simpa only [coeff] using ident.symm
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨?_,?_,?_⟩
  · intro i; simp only [cubeMul,cubeVal_beq, ← mul_assoc, ← mul_expect, ← expect_mul,coeff]
  · intro i; apply (eq_div_iff np).mpr
    have point x : maj x*score x = |score x| := by dsimp [maj]; split <;> rename_i h
                                                   · simp [abs_of_nonneg h]
                                                   · simp [abs_of_neg (lt_of_not_ge h)]
    have e := sumc maj
    rw [sum_congr rfl (fun j _ => eq j i)] at e; simp_rw [point] at e
    simpa [mul_comm] using e
  · by_contra! all
    have lt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => all i
    have bound : (𝔼 x, f x*score x) ≤ 𝔼 x, |score x| := expect_le_expect fun x _ => by
      rcases sg x with v|v <;> simp [v,le_abs_self,neg_le_abs]
    rw [sumc] at lt; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
    have val : (n:ℝ)*M = 𝔼 x, |score x| := by dsimp [M]; field_simp
    linarith

end MathlibExt.Computability.CommunicationComplexity
