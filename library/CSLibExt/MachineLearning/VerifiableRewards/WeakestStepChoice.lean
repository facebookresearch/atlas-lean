/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Choosing a solution by its weakest step loses at most a power of the success

A process verifier scores each of the $H \ge 1$ steps of a solution with $s_t \in [0, 1]$, read as
the probability that step $t$ is right given the earlier ones, so that the solution is right with
probability $\prod_t s_t$. Then $(\min_t s_t)^H \le \prod_t s_t \le \min_t s_t$. Among finitely many
candidates, the candidate chosen by the smallest step score, with ties broken in any way, is right
with probability at least $P^H$, where $P$ is the largest probability of a candidate, and this is
sharp for every $P \in (0, 1)$ and $H \ge 1$.

* `weakest`: the smallest step score $\min_t s_t$.
* `weakest_pow_le_prod_le_weakest`: for scores in $[0, 1]$,
  $(\min_t s_t)^H \le \prod_t s_t \le \min_t s_t$.
* `prod_pow_le_prod_of_weakest`: for scores in $[0, 1]$, the candidate chosen by the smallest step
  score has a product at least the $H$-th power of the product of every candidate.
* `exists_weakest_lt`: for every $P \in (0, 1)$, $H \ge 1$ and $\varepsilon > 0$, two candidates
  with scores in $[0, 1]$, one of product $P$, make the choice by the smallest step score take the
  other, of product below $P^H + \varepsilon$.

**Reading.** With three steps, the scores $(9/10, 9/10, 9/10)$ are chosen over $(85/100, 1, 1)$ by
the smallest step score, although their product $729/1000$ is below $85/100$ (tests).

## References

* H. Lightman et al., *Let's Verify Step by Step*, ICLR, 2024.
* P. Wang et al., *Math-Shepherd: Verify and Reinforce LLMs Step-by-step without Human Annotations*,
  ACL, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.WeakestStepChoice

open Finset

variable {H : ℕ} [NeZero H]

/-- **The smallest step score.** For $H \ge 1$ and step scores $s_0, \dots, s_{H-1}$, the smallest
of them, $\min_t s_t$.

Source: introduced here, as notation, for the choice of a solution by its smallest step score of P.
Wang et al., *Math-Shepherd: Verify and Reinforce LLMs Step-by-step without Human Annotations*, ACL,
2024, in substance. -/
noncomputable def weakest (s : Fin H → ℝ) : ℝ := univ.inf' univ_nonempty s

/-- **For scores in $[0, 1]$, $(\min_t s_t)^H \le \prod_t s_t \le \min_t s_t$.** For $H \ge 1$ and
step scores $s_t \in [0, 1]$, the product of the scores, the probability that the solution is right
when $s_t$ is the probability that step $t$ is right given the earlier ones, lies between the $H$-th
power of the smallest score and the smallest score.

Source: derived here; the product of the step scores is that of H. Lightman et al., *Let's Verify
Step by Step*, ICLR, 2024, in substance. -/
theorem weakest_pow_le_prod_le_weakest {s : Fin H → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) :
    weakest s ^ H ≤ ∏ t, s t ∧ ∏ t, s t ≤ weakest s := by
  have hle : ∀ t, weakest s ≤ s t := fun t => inf'_le _ (mem_univ t)
  obtain ⟨t₀, -, ht₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin H)) s
  have h0 : 0 ≤ weakest s := by rw [weakest, ht₀]; exact (hs t₀).1
  refine ⟨?_, ?_⟩
  · calc weakest s ^ H = ∏ _t : Fin H, weakest s := by simp
      _ ≤ ∏ t, s t := prod_le_prod₀ (fun _ _ => h0) (fun t _ => hle t)
  · rw [← mul_prod_erase univ s (mem_univ t₀), weakest, ht₀]
    have : ∏ t ∈ univ.erase t₀, s t ≤ 1 :=
      prod_le_one₀ (fun t _ => (hs t).1) (fun t _ => (hs t).2)
    nlinarith [(hs t₀).1, prod_nonneg fun t (_ : t ∈ univ.erase t₀) => (hs t).1]

/-- **For scores in $[0, 1]$, the candidate chosen by the smallest step score has a product at least
the $H$-th power of the product of every candidate.** For $H \ge 1$ and finitely many candidates
$c_i$ with step scores $c_i(t) \in [0, 1]$, let $j$ be a candidate whose smallest step score is the
largest, with ties broken in any way. Then $(\prod_t c_i(t))^H \le \prod_t c_j(t)$ for every
candidate $i$.

Source: derived here. -/
theorem prod_pow_le_prod_of_weakest {n : ℕ} {c : Fin n → Fin H → ℝ}
    (hc : ∀ i t, 0 ≤ c i t ∧ c i t ≤ 1) {j : Fin n} (hj : ∀ i, weakest (c i) ≤ weakest (c j))
    (i : Fin n) : (∏ t, c i t) ^ H ≤ ∏ t, c j t := by
  obtain ⟨hi1, hi2⟩ := weakest_pow_le_prod_le_weakest (hc i)
  obtain ⟨hj1, -⟩ := weakest_pow_le_prod_le_weakest (hc j)
  have h0 : 0 ≤ ∏ t, c i t := prod_nonneg fun t _ => (hc i t).1
  calc (∏ t, c i t) ^ H ≤ weakest (c i) ^ H := pow_le_pow_left₀ h0 hi2 H
    _ ≤ weakest (c j) ^ H := pow_le_pow_left₀ (h0.trans hi2) (hj i) H
    _ ≤ ∏ t, c j t := hj1

/-- **For every $P \in (0, 1)$, $H \ge 1$ and $\varepsilon > 0$, two candidates with scores in
$[0, 1]$, one of product $P$, make the choice by the smallest step score take the other, of product
below $P^H + \varepsilon$.** For $0 < P < 1$, $H \ge 1$ and $\varepsilon > 0$, there are step scores
$a$ and $b$ in $[0, 1]$ with $\min_t b_t < \min_t a_t$, $\prod_t b_t = P$ and
$\prod_t a_t < P^H + \varepsilon$.

Source: derived here. -/
theorem exists_weakest_lt {P : ℝ} (hP0 : 0 < P) (hP1 : P < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Fin H → ℝ, (∀ t, 0 ≤ a t ∧ a t ≤ 1) ∧ (∀ t, 0 ≤ b t ∧ b t ≤ 1) ∧
      weakest b < weakest a ∧ ∏ t, b t = P ∧ ∏ t, a t < P ^ H + ε := by
  classical
  -- a common score `q` slightly above `P`
  have hev : ∀ᶠ x in nhdsWithin P (Set.Ioi P), x ^ H < P ^ H + ε ∧ x < 1 ∧ P < x := by
    refine ((((continuous_pow H).continuousAt (x := P)).eventually
      (gt_mem_nhds (show P ^ H < P ^ H + ε by linarith))).and (Iio_mem_nhds hP1)).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin |>.mono fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨q, hq, hq1, hPq⟩ := hev.exists
  refine ⟨fun _ => q, fun t => if t = 0 then P else 1, fun _ => ⟨by linarith, hq1.le⟩,
    fun t => ?_, ?_, ?_, ?_⟩
  · by_cases ht : t = 0 <;> simp only [ht, ↓reduceIte] <;> constructor <;> linarith
  · have hb : weakest (fun t : Fin H => if t = 0 then P else 1) ≤ P :=
      (inf'_le _ (mem_univ 0)).trans (by simp)
    have ha : weakest (fun _ : Fin H => q) = q := by simp [weakest]
    rw [ha]; linarith
  · rw [← mul_prod_erase univ _ (mem_univ 0)]
    simp only [↓reduceIte]
    rw [prod_eq_one fun t ht => by simp [ne_of_mem_erase ht], mul_one]
  · simpa using hq

end Cslib.MachineLearning.VerifiableRewards.WeakestStepChoice
