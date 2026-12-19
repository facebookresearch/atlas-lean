/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **Pairwise KL distances give a logarithmic upper bound on mixture information.**
For finitely many strictly positive probability vectors $q_i$ on a finite alphabet, let
$w_i>0$ sum to one and $m=\sum_i w_i q_i$. For each strictly positive law $p$,
$D(p\Vert m)\le-\log\sum_i w_i e^{-D(p\Vert q_i)}$. Consequently the mutual information
between a component label of law $w$ and its output is bounded by the $w$-average of these
upper bounds with $p=q_j$. Logs are natural and $D$ denotes relative entropy.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercises I.57(a) and I.58, displayed upper bounds, p. 188. The
exercises ask for logarithmic mixture bounds and a mutual-information comparison using pairwise
divergences. The natural-log upper bounds for finite, strictly positive laws and weights are
proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixture_kl_soft_min {I X : Type*} [Fintype I] [Nonempty I] [Fintype X]
    (w : I → ℝ) (q : I → X → ℝ) (wp : ∀ i, 0 < w i) (wn : ∑ i, w i = 1)
    (qp : ∀ i x, 0 < q i x) (qn : ∀ i, ∑ x, q i x = 1) :
    let D := fun (p r : X → ℝ) => ∑ x, p x * log (p x / r x)
    let m := fun x => ∑ i, w i * q i x
    let bound := fun p => -log (∑ i, w i * exp (-D p (q i)))
    (∑ x, m x) = 1 ∧ (∀ p, (∀ x, 0 < p x) → (∑ x, p x) = 1 → D p m ≤ bound p) ∧
      (∑ i, w i * D (q i) m) ≤ ∑ i, w i * bound (q i) := by
  intro D m bound
  have norm : ∑ x, m x = 1 := by
    dsimp only [m]; rw [sum_comm]; simp_rw [← mul_sum, qn, mul_one, wn]
  have main p (pp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1) : D p m ≤ bound p := by
    let Z := ∑ i, w i * exp (-D p (q i))
    let v := fun i => w i * exp (-D p (q i)) / Z
    have zp : 0 < Z := sum_pos (fun i _ => mul_pos (wp _) (exp_pos _)) univ_nonempty
    have vp i : 0 < v i := div_pos (mul_pos (wp _) (exp_pos _)) zp
    have vn : ∑ i, v i = 1 := by dsimp only [v]; rw [← sum_div]; exact div_self zp.ne'
    have logv i : log (v i / w i) = -D p (q i) - log Z := by
      dsimp only [v]; rw [log_div (vp _).ne' (wp _).ne',
        log_div (mul_pos (wp _) (exp_pos _)).ne' zp.ne',
        log_mul (wp _).ne' (exp_pos _).ne',log_exp]; ring
    have atom x : p x * log (p x/m x) ≤ ∑ i, v i*p x*log (v i*p x/(w i*q i x)) := by
      have e := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ (fun i => v i*p x)
        (fun i => w i*q i x) (fun i _ => (mul_pos (vp _) (pp _)).le)
        (fun i _ => mul_pos (wp _) (qp _ _))
      rwa [← sum_mul,vn,one_mul] at e
    have ev i : (∑ x, v i*p x*log (v i*p x/(w i*q i x))) = v i*(-log Z) := by
      have e x : v i*p x*log (v i*p x/(w i*q i x)) =
          (v i*log (v i/w i))*p x+v i*(p x*log (p x/q i x)) := by
        rw [mul_div_mul_comm, log_mul (div_pos (vp _) (wp _)).ne' (div_pos (pp _) (qp _ _)).ne']
        ring
      simp_rw [e,sum_add_distrib,← mul_sum,pn,mul_one,logv]; change _ + v i * D p (q i) = _; ring
    have e := sum_le_sum (s := univ) fun x _ => atom x
    rw [sum_comm] at e; simp_rw [ev,← sum_mul,vn,one_mul] at e; exact e
  exact ⟨norm,main,sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (main _ (qp _) (qn _)) (wp _).le⟩

end InformationTheory
