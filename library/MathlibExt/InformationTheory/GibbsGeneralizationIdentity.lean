/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **The Gibbs learner's expected generalization gap equals symmetrized KL information divided
by the inverse temperature.**
Give the training data any law on a nonempty finite set, and let the hypothesis set be finite
and nonempty with strictly positive prior weights. At inverse temperature $\beta>0$, draw a
hypothesis with probability proportional to its prior weight times $e^{-\beta L(s,w)}$, where
$L$ is empirical loss. Evaluate that loss on an independent training set with the same law.
Its expected excess over training loss, multiplied by $\beta$, is the sum of the two KL
divergences between the joint training-set/hypothesis law and the product of its marginals.
Units are nats.

Sources: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.54, displayed generalization-gap identity, pp. 187–188,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. This is the exercise's
identity with one sample (n = 1), the whole training set taking the place of that sample and its
loss, restricted to finite sets and a strictly positive prior. The exercise's reference [18]
states the identity against an independent copy for a training-set law that need not be i.i.d.:
G. Aminian, Y. Bu, L. Toni, M. R. D. Rodrigues and G. Wornell, *Characterizing the generalization
error of Gibbs algorithm with symmetrized KL information*, arXiv:2107.13656 (2021), Theorem 1
with definition (1) (not read; unverified). -/
public theorem gibbs_generalization_identity {S W : Type*} [Fintype S] [Fintype W] [Nonempty W]
    (p : S → ℝ) (π : W → ℝ) (loss : S → W → ℝ) (p0 : ∀ s, 0 ≤ p s) (pn : ∑ s, p s = 1)
    (prior : ∀ w, 0 < π w) {β : ℝ} (hβ : 0 < β) :
    let a := fun s w => π w * exp (-β * loss s w)
    let K := fun s w => a s w / ∑ j, a s j
    let m := fun w => ∑ s, p s * K s w
    let P := fun s w => p s * K s w
    let Q := fun s w => p s * m w
    let D := fun (u v : S → W → ℝ) => ∑ s, ∑ w, u s w * log (u s w / v s w)
    (∑ s, ∑ w, Q s w * loss s w) - (∑ s, ∑ w, P s w * loss s w) =
      (D P Q + D Q P) / β := by
  intro a K m P Q D
  let Z := fun s => ∑ j, a s j
  have zp s : 0<Z s := sum_pos (fun w _ => mul_pos (prior w) (exp_pos _)) univ_nonempty
  have kp s w : 0<K s w := div_pos (mul_pos (prior _) (exp_pos _)) (zp s)
  have kn s : ∑ w, K s w=1 := by dsimp only [K]; rw [← sum_div,div_self (zp s).ne']
  obtain ⟨i,hi⟩ : ∃ i, 0<p i := by
    by_contra! h
    have := sum_nonpos (s := univ) fun s _ => h s
    linarith
  have mp w : 0<m w := sum_pos'
    (fun s _ => mul_nonneg (p0 _) (kp _ _).le) ⟨i,mem_univ _,mul_pos hi (kp _ _)⟩
  have mn : ∑ w, m w=1 := by dsimp only [m]; rw [sum_comm]; simp_rw [← mul_sum,kn,mul_one,pn]
  let C := fun w => log (π w)-log (m w)
  have atom s w : P s w*log (P s w/Q s w)+Q s w*log (Q s w/P s w) =
      (P s w-Q s w)*C w-(P s w-Q s w)*log (Z s)-β*(P s w*loss s w-Q s w*loss s w) := by
    rcases (p0 s).eq_or_lt with e|e
    · simp [P,Q,← e]
    · have ratio : log (P s w/Q s w)=C w-log (Z s)-β*loss s w := by
        change log (p s*K s w/(p s*m w))=_
        rw [mul_div_mul_left _ _ e.ne',log_div (kp _ _).ne' (mp _).ne']
        dsimp only [K,a,C]
        rw [log_div (mul_pos (prior _) (exp_pos _)).ne' (zp s).ne',
          log_mul (prior _).ne' (exp_pos _).ne',log_exp]; ring
      rw [show Q s w/P s w=(P s w/Q s w)⁻¹ by rw [inv_div],log_inv,ratio]; ring
  have cancelW : (∑ s, ∑ w, (P s w-Q s w)*C w)=0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro w _
    rw [← sum_mul,sum_sub_distrib]
    dsimp only [P,Q]
    rw [← sum_mul,pn,one_mul]
    change (m w-m w)*_=0
    ring
  have cancelS : (∑ s, ∑ w, (P s w-Q s w)*log (Z s))=0 := by
    apply sum_eq_zero
    intro s _
    rw [← sum_mul,sum_sub_distrib]
    dsimp only [P,Q]
    rw [← mul_sum,← mul_sum,kn,mn]
    ring
  apply (eq_div_iff hβ.ne').mpr
  dsimp only [D]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,atom,sum_sub_distrib,← mul_sum]
  rw [cancelW,cancelS]
  simp_rw [sum_sub_distrib]
  ring

end InformationTheory
