/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaMoments
public import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open ProbabilityTheory MeasureTheory Real Finset
open scoped unitInterval

private lemma count_evidence (n k : ℕ) (hk : k ≤ n) :
    (∫ t, (n.choose k : ℝ) * (t^k*(1-t)^(n-k)) ∂betaMeasure 1 1) = 1 / (n+1:ℝ) := by
  rw [integral_const_mul, integral_pow_mul_one_sub_pow_betaMeasure zero_lt_one zero_lt_one]
  have b : beta (1+k) (1+((n-k:ℕ):ℝ)) =
      (k.factorial:ℝ)*(n-k).factorial/(n+1).factorial := by
    unfold beta
    rw [add_comm 1 (k:ℝ),add_comm 1 ((n-k:ℕ):ℝ),
      show (k:ℝ)+1+(((n-k:ℕ):ℝ)+1)=((n+1:ℕ):ℝ)+1 by push_cast [Nat.cast_sub hk];ring]
    simp only [Gamma_nat_eq_factorial]
  have b11 : beta 1 1 = 1 := by norm_num [beta, Real.Gamma_one, Real.Gamma_two]
  have f : (n.choose k:ℝ)*k.factorial*(n-k).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [b,b11,div_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp; nlinarith only [f]

private lemma empirical_error (n : ℕ) (hn : 0 < n) (p : I) :
    (∑ k ∈ range (n+1), ((n.choose k:ℝ)*p.val^k*(1-p.val)^(n-k)) *
      ((k:ℝ)/n-p.val)^2) = p.val*(1-p.val)/n := by
  have m := (integral_of_hasLaw_binomial (n := n) (p := p) HasLaw.id)
  have v := integral_sq_map_cast_binomial (n := n) (p := p)
  have g := integral_map_cast_binomial (n := n) (p := p) (fun _ : ℝ => (1:ℝ))
  rw [integral_map_cast_binomial] at m v
  simp only [← Nat.range_succ_eq_Iic, smul_eq_mul, id_eq, integral_const, probReal_univ,
    mul_one] at m v g
  let B := fun k => (n.choose k:ℝ)*p.val^k*(1-p.val)^(n-k)
  change (∑ k ∈ _, B k * _) = _
  have eq k : B k*((k:ℝ)/n-p.val)^2 = (B k*k^2)/n^2-(B k*k)*(2*p.val/n)+B k*p.val^2 := by ring
  simp_rw [eq];rw [sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,← sum_mul]
  dsimp only [B];rw [m,v,← g];field_simp [show (n:ℝ) ≠ 0 by positivity];ring

/-- **Under a uniform Bernoulli prior the count is uniform and the empirical bias has Bayes
risk $1/(6n)$.**
Take $n>0$ independent tosses conditional on a bias drawn from the uniform beta prior. For each
$k\le n$, a particular word of weight $k$ has prior mass $1/((n+1)\binom nk)$, and the count
takes the value $k$ with prior mass $1/(n+1)$, so the count is uniform on $0,\ldots,n$. The
squared error of the empirical bias $k/n$, averaged over both the observations and the prior,
is $1/(6n)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.16(b), p. 269, asks to compute the empirical
estimator's Bayes risk. Remark 13.5, eq. (13.30), p. 254, gives the mass $1/(\binom nw(n+1))$
of a word with $w$ ones under the uniform prior; summing over the $\binom nk$ words with $k$ ones
gives the uniform count mass $1/(n+1)$, the normalization of the matching assignment (13.7),
pp. 246–247 (not read; unverified). Part (a) of the exercise, that
counting ones preserves the information about the parameter, is not formalized here, and no
asymptotic minimax redundancy conclusion is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bernoulli_uniform_prior_masses_and_risk (n : ℕ) (hn : 0 < n) :
    let L := fun (k : ℕ) (t : ℝ) => t^k*(1-t)^(n-k)
    let B := fun k t => (n.choose k:ℝ)*L k t
    let prior := betaMeasure 1 1
    (∀ k ≤ n, (∫ t, B k t ∂prior) = 1 / ((n:ℝ)+1) ∧
      (∫ t, L k t ∂prior) = 1 / (((n:ℝ)+1)*n.choose k)) ∧
      (∫ t, ∑ k ∈ range (n+1), B k t*((k:ℝ)/n-t)^2 ∂prior) = 1 / (6*(n:ℝ)) := by
  intro L B prior
  constructor
  · intro k hk;have e := count_evidence n k hk
    change (∫ t,B k t ∂prior) = _ at e
    have cp : 0<(n.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have m : (∫ t,L k t ∂prior) = 1/(((n:ℝ)+1)*n.choose k) := by
      dsimp only [B] at e;rw [integral_const_mul] at e
      apply (eq_div_iff (by positivity)).mpr;field_simp at e;nlinarith only [e]
    exact ⟨e,m⟩
  · have ae : ∀ᵐ t ∂prior, t ∈ Set.Icc (0:ℝ) 1 := by
      have h : betaMeasure 1 1 (Set.Ioo 0 1)ᶜ = 0 := by
        rw [betaMeasure,withDensity_apply _ measurableSet_Ioo.compl]
        apply setLIntegral_eq_zero measurableSet_Ioo.compl
        intro x hx;by_cases h : x ∈ Set.Ioo (0:ℝ) 1
        · exact (hx h).elim
        · simp only [Set.mem_Ioo] at h;rw [betaPDF_eq,ite_eq_right h];exact ENNReal.ofReal_zero
      exact ((ae_iff.mpr h : ∀ᵐ t ∂prior,t ∈ Set.Ioo (0:ℝ) 1)).mono fun _ ht =>
        ⟨ht.1.le, ht.2.le⟩
    have eq : (fun t => ∑ k ∈ range (n+1),B k t*((k:ℝ)/n-t)^2) =ᵐ[prior]
        fun t => t*(1-t)/n := by
      filter_upwards [ae] with t ht
      simpa only [B,L,mul_assoc] using empirical_error n hn ⟨t,ht⟩
    rw [integral_congr_ae eq,integral_div]
    have mom := integral_pow_mul_one_sub_pow_betaMeasure (α := 1) (β := 1)
      zero_lt_one zero_lt_one 1 1
    norm_num [beta,Real.Gamma_nat_eq_factorial, Real.Gamma_two] at mom
    change (∫ t,t*(1-t) ∂betaMeasure 1 1)/(n:ℝ) = _
    rw [mom];ring

end InformationTheory
