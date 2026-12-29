/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open ProbabilityTheory Real Set

/-- **Two extra bits force a wide threshold despite the inner majority.**
For $2m+1$ independent votes of bias $p$, let $H(p)$ be the probability that at least
$m+1$ of them accept (the binomial upper tail), and define $F(p)=p^2+2p(1-p)H(p)$. By
conditioning on two extra independent votes of the same bias, $F(p)$ is the acceptance
probability of the majority of those two votes and the block result (this link is not
formalized here). On $[0,1]$ the function $F$ is strictly increasing, takes every value in
$[0,1]$ at some point of $[0,1]$, and satisfies $F(p)=1/2$ exactly when $p=1/2$. Its
derivative at $p=1/2$ is $1+(2m+1)\binom{2m}{m}/(2\cdot 4^m)$. For $0<\epsilon<1/4$ and
$p,q\in[0,1]$ with $F(p)=\epsilon$ and $F(q)=1-\epsilon$, we have $q-p\ge 1-2\sqrt\epsilon$,
whatever $m$ is.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.30(a,d), p. 239, which asks for the critical bias and a
coarse threshold of a majority gated by two additional bits. The central derivative and a
uniform lower bound on the threshold width are proved here; the influence-growth asymptotic is
not claimed. -/
theorem gated_majority_threshold (m : ℕ) :
    let N := 2*m+1
    let H := binomTail N (m+1)
    let F := fun p : ℝ => p^2+2*p*(1-p)*H p
    StrictMonoOn F (Icc 0 1) ∧ (∀ p ∈ Icc (0:ℝ) 1, F p = 1/2 ↔ p=1/2) ∧
      HasDerivAt F (1 + (N:ℝ) * (2*m).choose m / (2*4^m)) (1/2) ∧
      (∀ ε ∈ Ioo (0:ℝ) (1/4), ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
        F p = ε → F q = 1-ε → 1-2*sqrt ε ≤ q-p) ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ∃ p ∈ Icc (0 : ℝ) 1, F p = a := by
  intro N H F; have dn : N-(m+1)=m := by dsimp [N]; omega
  have km : m+1 ≤ N := by dsimp [N]; omega
  have der p : HasDerivAt H ((N:ℝ)*(2*m).choose m*p^m*(1-p)^m) p := by
    simpa [H,N,dn] using hasDerivAt_binomTail (by omega : 1 ≤ m+1) km p
  have ht := monotoneOn_binomTail N (m+1)
  have zero : H 0=0 := binomTail_zero_right (by omega)
  have one : H 1=1 := binomTail_one_right km
  have rng {p : ℝ} (h : p ∈ Icc (0:ℝ) 1) : H p ∈ Icc (0:ℝ) 1 := by
    constructor
    · rw [← zero]; exact ht (by norm_num) h h.1
    · rw [← one]; exact ht h (by norm_num) h.2
  have symm (x : ℝ) : H x + H (1-x)=1 := by
    let G x := H x+H (1-x)
    have gd x : HasDerivAt G 0 x := by
      have t := (der x).add ((der (1-x)).comp x ((hasDerivAt_id x).const_sub 1))
      convert t using 1; · rfl
      simp only [sub_sub_cancel]; ring
    have eq := is_const_of_deriv_eq_zero (fun x => (gd x).differentiableAt)
      (fun x => (gd x).deriv) x 0
    simpa [G,zero,one] using eq
  have hhalf : H (1/2)=1/2 := by have h := symm (1/2); norm_num at h; linarith
  have center : F (1/2)=1/2 := by norm_num [F,hhalf]
  have strict : StrictMonoOn F (Icc (0:ℝ) 1) := by
    intro p hp q hq lt
    have b := rng hp; have up := ht hp hq lt.le
    have l : p^2 < q^2 := (sq_lt_sq₀ hp.1 hq.1).mpr lt
    have r : (1-q)^2 < (1-p)^2 :=
      (sq_lt_sq₀ (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hp.2)).mpr (by linarith)
    have inter : p^2+2*p*(1-p)*H p < q^2+2*q*(1-q)*H p := by
      rcases b.1.eq_or_lt with z|pos
      · rw [← z]; linarith
      · nlinarith only [mul_pos pos (sub_pos.mpr r),
          mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr l.le)]
    have non : 0 ≤ 2*q*(1-q) := mul_nonneg (by linarith [hq.1]) (sub_nonneg.mpr hq.2)
    exact inter.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left up non) _)
  refine ⟨strict,fun p hp => ⟨fun eq => strict.injOn hp (by norm_num) (eq.trans center.symm),
    fun e => e ▸ center⟩,?_,?_,?_⟩
  · have d := ((hasDerivAt_pow 2 (1/2:ℝ))).add ((((hasDerivAt_id (1/2:ℝ)).const_mul 2).mul
        ((hasDerivAt_id (1/2:ℝ)).const_sub 1)).mul (der (1/2)))
    convert d using 1; · rfl
    rw [show (4:ℝ)^m=2^m*2^m by rw [← mul_pow]; norm_num]; norm_num [hhalf,div_pow]; ring
  · intro ε hε p hp q hq lo hi
    have a := rng hp; have b := rng hq; dsimp only [F] at lo hi
    have sq := sq_sqrt hε.1.le
    have pn : 0 ≤ 2*p*(1-p) := mul_nonneg (by linarith [hp.1]) (sub_nonneg.mpr hp.2)
    have u : p≤sqrt ε := by nlinarith only [sq,lo,mul_nonneg pn a.1,sqrt_nonneg ε]
    have qn : 0 ≤ 2*q*(1-q) := mul_nonneg (by linarith [hq.1]) (sub_nonneg.mpr hq.2)
    have v : 1-q≤sqrt ε := by
      nlinarith only [sq,hi,mul_nonneg qn (sub_nonneg.mpr b.2),sqrt_nonneg ε]
    linarith
  · have hb : Continuous H := continuous_binomTail ..
    have fc : Continuous F := by dsimp only [F]; fun_prop
    intro a ha; apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) fc.continuousOn
    simpa [F] using ha

end MathlibExt.Complexity
