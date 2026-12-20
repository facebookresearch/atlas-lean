/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real
open BooleanCube

private lemma sign_agree {n} (f : BoolCube n → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1)
    (S : Finset (Fin n)) (σ : Bool) :
    (𝔼 x, if f x ≠ cubeVal σ * cubeChi n S x then (1:ℝ) else 0) =
      (1-cubeVal σ*boolFourierCoeff n f S)/2 := by
  have eq x : (if f x ≠ cubeVal σ*cubeChi n S x then (1:ℝ) else 0) =
      (1-cubeVal σ*(f x*cubeChi n S x))/2 := by
    rcases h x with e|e <;> rcases cubeChi_eq_one_or_neg_one S x with q|q <;>
      cases σ <;> norm_num [e,q]
  simp_rw [eq]; simp only [div_eq_mul_inv, ← expect_mul,expect_sub_distrib,Fintype.expect_const,
    ← mul_expect, ← boolFourierCoeff_eq_expect]
/-- **Recover a strongly correlated parity using paired queries.** Let $f$ be a sign table
on $n$ bits. Suppose the magnitude of its coefficient on the parity indexed by $S$ is at
least $1/2+\gamma$, with $\gamma>0$. Draw $m>0$ independent uniform inputs. For each
coordinate compare the labels at those inputs with the labels after flipping that bit, and
include the coordinate when a strict majority differ. The probability that the resulting set
is not $S$ is at most $n\exp(-2m\gamma^2)$. The exact mean flip products are negative precisely
on the members of $S$. All coordinates use the same sample, and the decoder does not need the
sign of the coefficient.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.6, Exercise 3.44, p. 90 (the recovery problem), and §1.6,
Proposition 1.31, p. 33 (two-query local correction). The population sign criterion and the
explicit finite-sample error bound are proved here; neither passage states them. -/
theorem unique_heavy_parity_recovery {n m : ℕ} (hm : 0 < m) (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (S : Finset (Fin n)) {γ : ℝ} (hp : 0 < γ)
    (heavy : 1 / 2 + γ ≤ |boolFourierCoeff n f S|) :
    let obs := fun i (x : BoolCube n) => f x * f (flipCoord x i)
    let recover := fun s : Fin m → BoolCube n => univ.filter fun i => (𝔼 j, obs i (s j)) < 0
    let μ := Measure.pi (fun _ : Fin m => (PMF.uniformFintype (BoolCube n)).toMeasure)
    univ.filter (fun i => (𝔼 x, obs i x) < 0) = S ∧
      μ.real {s | recover s ≠ S} ≤ n * exp (-2 * m * γ ^ 2) := by
  classical
  intro obs recover μ; let σ := decide (0 ≤ boolFourierCoeff n f S)
  have corr : cubeVal σ * boolFourierCoeff n f S = |boolFourierCoeff n f S| := by
    by_cases h : 0 ≤ boolFourierCoeff n f S
    · simp [σ,h,abs_of_nonneg h]
    · simp [σ,h,abs_of_neg (lt_of_not_ge h)]
  let bad (x : BoolCube n) := if f x ≠ cubeVal σ*cubeChi n S x then (1:ℝ) else 0
  let score (i) (x : BoolCube n) := (if i ∈ S then (-1:ℝ) else 1)*obs i x
  have margin i : 2*γ ≤ 𝔼 x, score i x := by
    have step (x) : 1-2*(bad x+bad (flipCoord x i)) ≤ score i x := by
      have flip := cubeChi_flipCoord S x i
      rcases sign x with h|h <;> rcases sign (flipCoord x i) with j|j <;>
        rcases cubeChi_eq_one_or_neg_one S x with a|a <;> cases b : σ <;> by_cases t : i ∈ S <;>
          norm_num [score,obs,bad,flip,h,j,a,b,t]
    have le := expect_le_expect (s := univ) fun x _ => step x
    simp only [expect_sub_distrib, ← mul_expect,expect_add_distrib,Fintype.expect_const,
      expect_comp_flipCoord] at le
    have dist := sign_agree f sign S σ; change (𝔼 x, bad x) = _ at dist; rw [corr] at dist; linarith
  constructor
  · ext i; simp only [mem_filter,mem_univ,true_and]
    have le := margin i; dsimp only [score] at le; rw [← mul_expect] at le
    by_cases e : i ∈ S <;> simp [e] at le ⊢ <;> linarith
  let badBit (i : Fin n) := {s : Fin m → BoolCube n | ¬(i ∈ recover s ↔ i ∈ S)}
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have single (i : Fin n) : μ.real (badBit i) ≤ exp (-2 * m * γ ^ 2) := by
    let Z (j : Fin m) (s : Fin m → BoolCube n) := score i (s j)
    have meas : Measurable (score i) := measurable_of_finite _
    have ind : iIndepFun Z μ := iIndepFun_pi (fun _ => meas.aemeasurable)
    have center (j : Fin m) : (∫ s, Z j s ∂μ) = 𝔼 x, score i x := by
      rw [show (∫ s, Z j s ∂μ) = ∫ x, score i x ∂(PMF.uniformFintype (BoolCube n)).toMeasure
        from integral_comp_eval (μ := fun _ : Fin m => (PMF.uniformFintype (BoolCube n)).toMeasure)
          (i := j) meas.aestronglyMeasurable]
      rw [PMF.integral_eq_tsum _ _ Integrable.of_finite,tsum_fintype,Fintype.expect_eq_sum_div_card]
      simp only [PMF.uniformFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
        ← mul_sum,div_eq_inv_mul]
    have rng (j : Fin m) : ∀ᵐ s ∂μ, Z j s ∈ Set.Icc (-1:ℝ) 1 := .of_forall fun s => by
      rcases sign (s j) with h|h <;> rcases sign (flipCoord (s j) i) with v|v <;>
        by_cases t : i ∈ S <;> norm_num [Z,score,obs,h,v,t]
    have tail := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le ind
      (fun j => (meas.comp (measurable_pi_apply j)).aemeasurable) rng (show 0 ≤ 2*γ by positivity)
    simp_rw [center] at tail
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tail
    apply le_trans (measureReal_mono (s₂ := _) ?_) (tail.trans_eq ?_)
    · intro s err; change ¬(i ∈ recover s ↔ i ∈ S) at err
      have neg : (𝔼 j, score i (s j)) ≤ 0 := by
        dsimp only [score]; rw [← mul_expect]; by_cases t : i ∈ S
        · simpa [recover,t] using err
        · have hh : (𝔼 j, obs i (s j)) < 0 := by simpa [recover,t] using err
          simpa [t] using hh.le
      change (1/m)*(∑ j, score i (s j)) - (1/m)*(m*(𝔼 x, score i x)) ≤ -(2*γ)
      rw [show (1/(m:ℝ))*(m*(𝔼 x, score i x)) = (𝔼 x, score i x) by field_simp]
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_eq_inv_mul] at neg
      rw [one_div]
      linarith only [neg,margin i]
    · congr 1; ring
  have eq : {s | recover s ≠ S} = ⋃ i, badBit i := by
    ext s; simp only [Set.mem_ofPred_eq,Set.mem_iUnion,badBit]; constructor
    · exact fun h => not_forall.mp (fun q => h (Finset.ext q))
    · rintro ⟨i,h⟩ e; exact h (by rw [e])
  rw [eq]; apply (measureReal_iUnion_fintype_le _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => single i

end BooleanCube
