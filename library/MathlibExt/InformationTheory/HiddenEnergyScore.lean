/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **Learning a hidden Boltzmann interaction compares clamped and free correlations.**
A finite, nonempty visible alphabet and a finite, nonempty hidden alphabet index an energy
model with unnormalized weights $w_t(x,h)=\exp(B(x,h)+tS(x,h))$, for real baseline and
statistic tables $B,S$. Given finitely many visible observations, the derivative of their
total marginal log likelihood at any $t$ is the sum of their conditional expectations of
$S$ minus the sample size times its unconditional expectation.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), online version 7.2, fourth printing (March 28, 2005), §43.2,
(43.14)–(43.18), p. 525 (not read; unverified): the likelihood of an observation in a Boltzmann
machine with hidden units, and its gradient in an interaction weight, where the statistic is the
product of two spins. Replacing that product by an arbitrary table $S$ with a baseline $B$ is
derived here.
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §15.6, (15.36), p. 310,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, identifies the mean
sufficient statistic with the gradient of the log partition function for an exponential
family. -/
public theorem hidden_energy_score {X H I : Type*} [Fintype X] [Nonempty X] [Fintype H]
    [Nonempty H] [Fintype I] (B S : X → H → ℝ) (data : I → X) (t : ℝ) :
    let w := fun u x h => exp (B x h + u * S x h)
    let row := fun u x => ∑ h, w u x h
    let Z := fun u => ∑ x, row u x
    let fixed := fun x => ∑ h, (w t x h / row t x) * S x h
    let free := ∑ x, ∑ h, (w t x h / Z t) * S x h
    HasDerivAt (fun u => ∑ i, log (row u (data i) / Z u))
      ((∑ i, fixed (data i)) - Fintype.card I * free) t := by
  intro w row Z fixed free
  have pos u x : 0 < row u x := sum_pos (fun h _ => exp_pos _) univ_nonempty
  have zp u : 0 < Z u := sum_pos (fun x _ => pos u x) univ_nonempty
  let R := fun x => ∑ h, w t x h * S x h
  have dw x h : HasDerivAt (fun u => w u x h) (w t x h * S x h) t := by
    simpa [w] using (((hasDerivAt_id t).mul_const (S x h)).const_add (B x h)).exp
  have dr x : HasDerivAt (fun u => row u x) (R x) t :=
    HasDerivAt.fun_sum (u := univ) (fun h _ => dw x h)
  have dz : HasDerivAt Z (∑ x, R x) t := HasDerivAt.fun_sum (u := univ) (fun x _ => dr x)
  have fr x : fixed x = R x / row t x := by
    dsimp only [fixed,R]; rw [sum_div]; apply sum_congr rfl; intro h _; ring
  have fu : free = (∑ x, R x) / Z t := by
    dsimp only [free,R]; simp only [sum_div]; apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro h _; ring
  have single i : HasDerivAt (fun u => log (row u (data i) / Z u))
      (fixed (data i) - free) t := by
    simp_rw [log_div (pos _ _).ne' (zp _).ne',fr,fu]
    exact ((dr _).log (pos _ _).ne').sub (dz.log (zp _).ne')
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] using
    HasDerivAt.fun_sum (u := univ) (fun i _ => single i)

end InformationTheory
