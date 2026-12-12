/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory Finset

/-- **Voting between exponential variance pilots pools two readings at a universal risk premium.**
Two independent unbiased measurements have variances $a,b>0$. For $n>0$ use $n$ mutually independent
pairs, independent of both readings, of independent exponential proxies of means $a,b$.
The result below takes the first two binomial-fraction moments as hypotheses. Give the first
reading the fraction of comparisons in which its proxy is smaller. Its expected weight equals the
oracle inverse-variance weight. With $n$ comparisons the expected squared error is exactly
$1+1/n$ times oracle risk, independent of the variance ratio. Three comparisons used as
fractional weights always beat a three-vote hard choice when the variances are comparable;
the hard choice wins instead precisely beyond an explicit squared-imbalance threshold.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential observations).
Proved here: the pooling premium and the phase transition against a majority selector.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_pilot_vote_pooling (a b : ℝ) (ap : 0 < a) (bp : 0 < b) :
    let p := ∫ x in Ioi (0:ℝ), (1/a)*exp (-x/a)*exp (-x/b)
    let R := fun w : ℝ => a*w^2+b*(1-w)^2; let O := a*b/(a+b)
    let hard := a*(3*p^2-2*p^3)+b*(1-(3*p^2-2*p^3))
    p=b/(a+b) ∧ (∀ w : ℝ,R w=O+(a+b)*(w-p)^2) ∧
      (∀ (n : ℕ),0<n → ∀ {ι : Type} [Fintype ι] (q w : ι → ℝ), (∑ i,q i)=1 →
        (∑ i,q i*w i)=p → (∑ i,q i*w i^2)=p^2+p*(1-p)/n →
        (∑ i,q i*R (w i))=O*(1+1/n)) ∧
      hard=O*(2-((a-b)/(a+b))^2) ∧ (hard< O*(1+1/3) ↔ 3*(a-b)^2>2*(a+b)^2) := by
  intro p R O hard; have den := add_pos ap bp
  have pilot : p=b/(a+b) := by
    dsimp only [p]; have row x : (1/a)*exp (-x/a)*exp (-x/b)=(1/a)*exp ((-(a+b)/(a*b))*x) := by
      rw [mul_assoc,←exp_add]; congr 2; field_simp; ring
    simp_rw [row]; rw [integral_const_mul,integral_exp_mul_Ioi (a:= -(a+b)/(a*b))
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr den) (mul_pos ap bp))]
    simp only [mul_zero,exp_zero]; field_simp
  have quad w : R w=O+(a+b)*(w-p)^2 := by dsimp only [R,O]; rw [pilot]; field_simp; ring
  have pos : 0<O := div_pos (mul_pos ap bp) den
  have id : hard=O*(2-((a-b)/(a+b))^2) := by dsimp only [hard,O]; rw [pilot]; field_simp; ring
  refine ⟨pilot,quad,?_,id,?_⟩
  · intro n hn ι _ q w mass one two; have np : 0<(n:ℝ) := by exact_mod_cast hn
    have row i : q i*R (w i)=(a+b)*(q i*w i^2)-(2*b)*(q i*w i)+b*q i := by dsimp only [R]; ring
    simp_rw [row,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,one,two,pilot]
    dsimp only [O]; field_simp; ring
  · rw [id,mul_lt_mul_iff_right₀ pos]; have d : 0<(a+b)^2 := sq_pos_of_pos den
    rw [div_pow]; constructor
    · intro e; have z : (2/3:ℝ)<(a-b)^2/(a+b)^2 := by linarith only [e]
      have t := (lt_div_iff₀ d).mp z; linarith only [t]
    · intro e; have z : (2/3:ℝ)<(a-b)^2/(a+b)^2 := (lt_div_iff₀ d).mpr (by linarith only [e])
      linarith only [z]

end InformationTheory
