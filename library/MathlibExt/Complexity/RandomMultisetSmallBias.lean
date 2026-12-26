/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open BooleanCube ProbabilityTheory MeasureTheory Real

/-- **A small random multiset fools every parity.** Draw $m$ independent uniform points
from the $n$-bit sign cube, retaining duplicates (an empty sample has empirical mean zero).
For $\varepsilon>0$, the probability that
the average of any nonempty coordinate product has magnitude at least $\varepsilon$ is at
most $2(2^n-1)\exp(-m\varepsilon^2/2)$. In particular, when
$m\varepsilon^2\ge 2(2n+1)\ln 2$, all those averages have magnitude below $\varepsilon$
except with probability at most $2^{-n}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 6.24, p. 166, asks for failure probability at most $2^{-n}$ when
$0<\varepsilon<1$ and $\lceil Cn/\varepsilon^2\rceil$ samples are drawn with a sufficiently
large constant $C$. The explicit tail and sample threshold for arbitrary $m$ and every
positive tolerance are proved here. -/
theorem random_multiset_is_small_bias (n m : ℕ) {ε : ℝ} (hp : 0 < ε) :
    let μ := Measure.pi (fun _ : Fin m => (PMF.uniformFintype (BoolCube n)).toMeasure)
    let bad := {s : Fin m → BoolCube n | ∃ S : Finset (Fin n), S.Nonempty ∧
      ε ≤ |𝔼 i, cubeChi n S (s i)|}
    μ.real bad ≤ 2 * (2^n-1) * exp (-(m:ℝ)*ε^2/2) ∧
      (2*(2*(n:ℝ)+1)*log 2 ≤ m*ε^2 → μ.real bad ≤ 1/2^n) := by
  classical
  intro μ bad
  let prob := (PMF.uniformFintype (BoolCube n)).toMeasure
  let fail (S : Finset (Fin n)) := {s : Fin m → BoolCube n | ε ≤ |𝔼 i, cubeChi n S (s i)|}
  have one (S : Finset (Fin n)) (hs : S.Nonempty) : μ.real (fail S) ≤ 2 * exp (-(m:ℝ)*ε^2/2) := by
    let Z (j : Fin m) (s : Fin m → BoolCube n) := cubeChi n S (s j)
    have meas : Measurable (cubeChi n S) := measurable_of_finite _
    have ind : iIndepFun Z μ := iIndepFun_pi (fun _ => meas.aemeasurable)
    have avg (i : Fin m) : (∫ s, Z i s ∂μ) = 0 := by
      rw [show (∫ s, Z i s ∂μ) = ∫ x, cubeChi n S x ∂prob from
        integral_comp_eval (μ := fun _ : Fin m => prob) (i := i) meas.aestronglyMeasurable]
      rw [PMF.integral_eq_tsum _ _ Integrable.of_finite,tsum_fintype]
      simp only [PMF.uniformFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
        ← mul_sum,sum_cubeChi_eq_ite,ite_eq_right (nonempty_iff_ne_empty.mp hs),mul_zero]
    have range i : ∀ᵐ s ∂μ, Z i s ∈ Set.Icc (-1:ℝ) 1 := .of_forall fun s => by
      rcases cubeChi_eq_one_or_neg_one S (s i) with h|h <;> norm_num [Z,h]
    have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le ind
      (fun i => (meas.comp (measurable_pi_apply i)).aemeasurable) range hp.le
    simp only [avg,sum_const_zero,mul_zero,sub_zero] at h
    convert h using 2
    · ext s; simp [fail,Z,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    · congr 1; ring
  let A := (univ : Finset (Finset (Fin n))).erase ∅
  have incl : bad = ⋃ S : A, fail S.val := by
    ext s; simp only [bad,Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists,fail,A,
      mem_erase,mem_univ,and_true]
    simp only [nonempty_iff_ne_empty]
    constructor
    · rintro ⟨S, hS, hs⟩
      exact ⟨S, hS, hs⟩
    · rintro ⟨S, hS, hs⟩
      exact ⟨S, hS, hs⟩
  have bound : μ.real bad ≤ 2*(2^n-1)*exp (-(m:ℝ)*ε^2/2) := by
    rw [incl]; apply (measureReal_iUnion_fintype_le _).trans
    have h := sum_le_sum (s := univ) (fun S : A => fun _ =>
      one S.val (nonempty_iff_ne_empty.mpr (ne_of_mem_erase S.property)))
    refine h.trans_eq ?_
    simp [A,card_erase_of_mem,Nat.cast_sub (Nat.one_le_pow n 2 (by decide))]; ring
  refine ⟨bound,fun big => bound.trans ?_⟩
  have e := Real.exp_le_exp.mpr (show -(m:ℝ)*ε^2/2 ≤ -(2*(n:ℝ)+1)*log 2 by linarith)
  have expid : exp (-(2*(n:ℝ)+1)*log 2) = ((2:ℝ)^n*(2^n)*2)⁻¹ := by
    rw [neg_mul,Real.exp_neg,show (2*(n:ℝ)+1)*log 2 = (n*log 2+n*log 2)+log 2 by ring,
      Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [expid] at e
  have nn : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  field_simp; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]

end BooleanCube
