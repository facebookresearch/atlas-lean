/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HoeffdingBounded
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real

/-- **Parity bias of a random truth table.** Independently include each of the $2^n$ sign
vectors with probability $p$, with $n\ge2$. For each coordinate set $S$, take the uniform
mean of the inclusion indicator times the product of signs in $S$. Except on an event of
probability at most $2^{-n}$, all these means differ from their targets by less than
$2\sqrt{n/2^n}$: the empty product has target $p$, and all other products have target zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 6.1, pp. 143–144, bounds all deviations of the coefficients of a
biased random truth table by a non-strict threshold with failure at most $2^{-n}$ for $n>1$.
The strict threshold in this formulation is proved here. -/
theorem random_truth_table_bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (entry : BoolCube n → Ω → ℝ)
    (meas : ∀ x, AEMeasurable (entry x) μ) (ind : iIndepFun entry μ)
    (bit : ∀ x, ∀ᵐ ω ∂μ, entry x ω = 0 ∨ entry x ω = 1)
    (p : ℝ) (mean : ∀ x, (∫ ω, entry x ω ∂μ) = p) :
    let δ := 2*sqrt ((n:ℝ)/2^n)
    μ.real {ω | ∃ S : Finset (Fin n), δ ≤ |boolFourierCoeff n (fun x => entry x ω) S -
      (if S = ∅ then p else 0)|} ≤ 1/2^n := by
  classical
  intro δ
  let e : Fin (2^n) ≃ BoolCube n := (Fintype.equivFinOfCardEq (by simp [BoolCube])).symm
  let bad (S : Finset (Fin n)) := {ω | δ ≤ |boolFourierCoeff n (fun x => entry x ω) S -
    (if S = ∅ then p else 0)|}
  have single S : μ.real (bad S) ≤ 2*exp (-2*n) := by
    let Z (i : Fin (2^n)) ω := cubeChi n S (e i) * entry (e i) ω
    have indep : iIndepFun Z μ := (ind.precomp e.injective).comp
      (fun i z => cubeChi n S (e i) * z) (fun _ => measurable_const.mul measurable_id)
    have range i : ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (-1:ℝ) 1 := by
      filter_upwards [bit (e i)] with ω h
      rcases h with h|h <;> rcases cubeChi_eq_one_or_neg_one S (e i) with q|q <;> norm_num [Z,h,q]
    have pos : 0 ≤ δ := by dsimp [δ]; positivity
    have ho := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le indep
      (fun i => (meas _).const_mul _) range pos
    have avg ω : (1 / ((2^n:ℕ):ℝ)) * ∑ i, Z i ω = boolFourierCoeff n (fun x => entry x ω) S := by
      rw [boolFourierCoeff_eq_sum_div_two_pow]; simp only [Z,Nat.cast_pow,Nat.cast_ofNat]
      rw [e.sum_comp (fun x => cubeChi n S x * entry x ω)]
      simp only [mul_comm,div_eq_inv_mul,one_mul]
    have center : (1 / ((2^n:ℕ):ℝ)) * ∑ i, (∫ ω, Z i ω ∂μ) = if S = ∅ then p else 0 := by
      simp only [Z,integral_const_mul,mean, ← sum_mul,e.sum_comp (cubeChi n S),sum_cubeChi_eq_ite]
      split_ifs <;> simp_all [BoolCube]
    have sqr := Real.sq_sqrt (show 0 ≤ (n:ℝ)/2^n by positivity)
    have expArg : -2 * ((2^n:ℕ):ℝ) * δ^2 / (1- -1)^2 = -2*(n:ℝ) := by
      dsimp only [δ]; rw [mul_pow,sqr]; push_cast; field_simp; ring
    simpa only [bad,avg,center,expArg] using ho
  have all : μ.real (⋃ S, bad S) ≤ (2:ℝ)^n * (2*exp (-2*n)) := by
    exact (measureReal_iUnion_fintype_le bad).trans
      ((sum_le_sum (s := univ) fun S _ => single S).trans_eq (by simp))
  change μ.real {ω | ∃ S, ω ∈ bad S} ≤ _; rw [show {ω | ∃ S, ω ∈ bad S} = ⋃ S, bad S by ext; simp]
  refine all.trans ?_
  have base : (4:ℝ) / exp 2 ≤ 2/3 := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have powle : ((4:ℝ)/exp 2)^n ≤ (2/3:ℝ)^2 :=
    (pow_le_pow_left₀ (by positivity) base n).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have ee : exp (-2*(n:ℝ)) = (exp 2)⁻¹^n := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [ee]; apply (le_div_iff₀ (by positivity)).mpr
  have identity : (2:ℝ)^n*(2*(exp 2)⁻¹^n)*2^n = 2*(4/(exp 2))^n := by
    rw [show (4:ℝ) = 2*2 by norm_num,div_pow,mul_pow,inv_pow]; ring
  rw [identity]; nlinarith

/-- **Normalizing a random table gives a small-bias distribution.** On $n\ge2$ sign bits,
include each string independently with probability $p>2\sqrt{n/2^n}$. Write $t=2\sqrt{n/2^n}$.
With probability at least $1-2^{-n}$ the set is nonempty, and averaging over it gives a mean
of magnitude at most $t/(p-t)$ for each nonconstant parity (a product over a nonempty
set of input signs). The mean under this law is the indicator's parity coefficient divided
by its constant coefficient, the set's uniform density.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 6.1, pp. 143–144, bounds the unnormalized indicator
coefficients. The nonemptiness and normalized parity-bias bound $t/(p-t)$ when $p>t$ are
proved here. -/
theorem random_set_small_parity_bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (entry : BoolCube n → Ω → ℝ)
    (meas : ∀ x, AEMeasurable (entry x) μ) (ind : iIndepFun entry μ)
    (bit : ∀ x, ∀ᵐ ω ∂μ, entry x ω = 0 ∨ entry x ω = 1)
    (p : ℝ) (mean : ∀ x, (∫ ω, entry x ω ∂μ) = p) (hp : 2 * sqrt ((n : ℝ) / 2 ^ n) < p) :
    let t := 2*sqrt ((n:ℝ)/2^n)
    let coeff := fun ω => boolFourierCoeff n (fun x => entry x ω)
    μ.real {ω | coeff ω ∅ ≤ 0 ∨ ∃ S : Finset (Fin n), S.Nonempty ∧
      t/(p-t) < |coeff ω S / coeff ω ∅|} ≤ 1/2^n := by
  classical
  intro t coeff
  apply (measureReal_mono (μ := μ) (s₂ := {ω | ∃ S : Finset (Fin n), t ≤ |coeff ω S -
    (if S = ∅ then p else 0)|}) ?_).trans (random_truth_table_bias μ hn entry meas ind bit p mean)
  intro ω bad; by_contra no
  change ¬∃ S : Finset (Fin n), t ≤ |coeff ω S - (if S = ∅ then p else 0)| at no
  push Not at no
  have em := no ∅; simp only [ite_true] at em
  have h : p-t < coeff ω ∅ := by have := (abs_lt.mp em).1; linarith
  have pos : 0 < p-t := sub_pos.mpr hp
  rcases bad with zero|⟨S,nonempty,large⟩
  · linarith
  · have small := no S; simp only [nonempty.ne_empty,ite_false,sub_zero] at small
    rw [abs_div,abs_of_pos (pos.trans h)] at large
    have tnn : 0 ≤ t := by dsimp [t]; positivity
    exact large.not_ge (div_le_div₀ tnn small.le pos h.le)

end BooleanCube
