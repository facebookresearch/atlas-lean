/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The log-curvature of noise stability is a variance of Fourier degrees.**
For a nonzero real cube score let $Z(t)$ be its stability at $e^{-t}$. Weight each frequency
by its squared coefficient times $e^{-t|S|}$ and normalize by $Z(t)$. The first derivative
of $\log Z$ is minus the weighted mean degree, and the second derivative is the weighted
variance. Curvature vanishes exactly for scores supported on a single degree. For $t<0$
only the polynomial extension of stability is used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, represents noise stability as a polynomial of the
squared Walsh coefficients. The first and second log-derivatives in exponential time and the
characterization of zero curvature are proved here for a nonzero real table; outside nonnegative
time only the polynomial continuation is meant. -/
theorem noise_stability_tilted_degree_variance {n : ℕ} (f : BoolCube n → ℝ) (hf : f ≠ 0) (t : ℝ) :
    let c := boolFourierCoeff n f
    let Z := fun s : ℝ => boolNoiseStab (exp (-s)) f
    let w := fun (s : ℝ) (S : Finset (Fin n)) => exp (-s*S.card)*c S^2
    let m := (∑ S, w t S * S.card)/Z t
    deriv (fun s => log (Z s)) t = -m ∧
      iteratedDeriv 2 (fun s => log (Z s)) t = (∑ S, w t S*((S.card:ℝ)-m)^2)/Z t ∧
      (iteratedDeriv 2 (fun s => log (Z s)) t = 0 ↔ ∃ k : ℕ, ∀ S, c S ≠ 0 → S.card=k) := by
  classical
  intro c Z w m
  let A s := ∑ S, w s S * S.card
  let B s := ∑ S, w s S * (S.card:ℝ)^2
  have form s : Z s=∑ S,w s S := by
    dsimp [Z,w,c]; rw [boolNoiseStab_eq_sum]; simp_rw [←exp_nat_mul]
    apply sum_congr rfl; intro S _; rw [mul_comm (S.card:ℝ)]
  have active : ∃ S, c S ≠ 0 := by
    by_contra! all; apply hf; apply boolFourierCoeff_injective; funext S
    change c S = boolFourierCoeff n (fun _ => 0) S
    rw [boolFourierCoeff_zero]; exact all S
  obtain ⟨T,hT⟩ := active
  have wn s S : 0 ≤ w s S := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have wp s S (h : c S ≠ 0) : 0 < w s S := mul_pos (exp_pos _) (sq_pos_of_ne_zero h)
  have zp s : 0 < Z s :=
    (wp s T hT).trans_le (form s ▸ single_le_sum (fun S _ => wn s S) (mem_univ T))
  have dw s S : HasDerivAt (fun u => w u S) (-(w s S*S.card)) s := by
    have h := (((hasDerivAt_id s).neg.mul_const (S.card:ℝ)).exp.const_mul (c S^2))
    convert h using 1
    · funext y; simp [w,mul_comm]
    · dsimp [w]; ring
  have dz s : HasDerivAt Z (-(A s)) s := by
    rw [funext form]
    simpa [A,sum_neg_distrib] using HasDerivAt.fun_sum (u := univ) (fun S _ => dw s S)
  have da s : HasDerivAt A (-(B s)) s := by
    have h := HasDerivAt.fun_sum (u := univ) (fun S _ => (dw s S).mul_const (S.card:ℝ))
    convert h using 1; simp [B,neg_mul,mul_assoc,sq,sum_neg_distrib]
  have dl s : deriv (fun u => log (Z u)) s = -(A s/Z s) := by
    simpa only [neg_div] using ((dz s).log (zp s).ne').deriv
  have d2 : iteratedDeriv 2 (fun s => log (Z s)) t = B t/Z t-m^2 := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,funext dl]
    have h := (((da t).div (dz t) (zp t).ne').neg).deriv
    convert h using 1; change B t/Z t-(A t/Z t)^2 = _; field_simp; ring
  have scatter : (∑ S, w t S*((S.card:ℝ)-m)^2)/Z t = B t/Z t-m^2 := by
    have lin S : w t S*((S.card:ℝ)-m)^2=w t S*(S.card:ℝ)^2-(w t S*S.card)*(2*m)+w t S*m^2 := by ring
    simp_rw [lin,sum_add_distrib,sum_sub_distrib,←sum_mul,←form]
    change (B t-A t*(2*(A t/Z t))+Z t*(A t/Z t)^2)/Z t= B t/Z t-(A t/Z t)^2
    field_simp [(zp t).ne']; ring
  refine ⟨dl t,d2.trans scatter.symm,?_⟩; rw [d2,←scatter,div_eq_zero_iff]
  simp only [(zp t).ne',or_false]
  rw [sum_eq_zero_iff_of_nonneg fun S _ => mul_nonneg (wn t S) (sq_nonneg _)]
  constructor
  · intro all; have eq S (h : c S ≠ 0) : (S.card:ℝ)=m := sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (all S (mem_univ _))).resolve_left (wp t S h).ne'))
    exact ⟨T.card,fun S h => by exact_mod_cast (eq S h).trans (eq T hT).symm⟩
  · rintro ⟨k,h⟩
    have each S : w t S*S.card = w t S*k := by
      by_cases z : c S=0
      · simp [w,z]
      · rw [h S z]
    have mk : m=k := by dsimp only [m]; simp_rw [each,←sum_mul,←form]; field_simp [(zp t).ne']
    intro S _; by_cases z : c S=0
    · simp [w,z]
    · simp [mk,h S z]

end BooleanCube
