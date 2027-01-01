/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.SpeculativeSampling

/-!
# Speculative sampling with several drafts keeps the law of the large model

A large model with next-token law $p$ can check several drafts of a token instead of one. One step
with $k \ge 0$ drafts $x_1, \dots, x_k$, drawn independently from the laws $q_1, \dots, q_k$, tries
them in turn: draft $i$ is accepted with probability $\min(1, p_{i-1}(x_i)/q_i(x_i))$, with fresh
independent randomness for each of these tests, and after $k$ rejections a new token is drawn from
$p_k$; with no draft the step draws its token from $p$ itself.

## Setting

The residuals are $p_0 = p$ and $p_i$ the law proportional to $(p_{i-1} - q_i)^+$, the residual of
`SpeculativeSampling` after a rejected draft from $q_i$. When $\sum_x (p_{i-1}(x) - q_i(x))^+ = 0$,
which for laws means $p_{i-1} = q_i$, draft $i$ is accepted surely and $(p_{i-1} - q_i)^+$ is not a
law; the residual then takes the value $p_{i-1}$, a law from which nothing is drawn after draft $i$,
since that draft is rejected with probability $\sum_x (q_i(x) - p_{i-1}(x))^+ = 0$.

## Results

* `multiStep`: the step, giving the kept token and whether some draft was accepted.
* `map_fst_multiStep`: the kept token has the law $p$, for every $k$ and all draft laws; for one
  draft this is `SpeculativeSampling.step_spec`.
* `rejectAll`, `multiStep_accept`: some draft is accepted with probability
  $1 - \prod_{i=1}^{k} (1 - \alpha_i)$, where $\alpha_i = \sum_x \min(p_{i-1}(x), q_i(x))$.

**Reading.** For the uniform law on two tokens and two drafts from the point mass at the first
token, $\alpha_1 = 1/2$ and $\alpha_2 = 0$: the second draft adds nothing, and some draft is
accepted with probability $1/2$. With the second draft from the point mass at the other token, some
draft is accepted surely (tests).

## References

* X. Miao et al., *SpecInfer: Accelerating Large Language Model Serving with Tree-based Speculative
  Inference and Verification*, ASPLOS, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.Sampling.MultiDraftSpeculative

open scoped ENNReal
open Cslib.MachineLearning.Sampling.SpeculativeSampling

variable {V : Type*}

/-- **One step of speculative sampling with several drafts.** For a law $p$ on a set $V$ of tokens
and a list of draft laws $q_1, \dots, q_k$, $k \ge 0$: with no draft, the step draws its token from
$p$ itself and accepts nothing; otherwise draw $x_1$ from $q_1$ and accept it with probability
$\min(1, p(x_1)/q_1(x_1))$, keeping $x_1$; after a rejection, the step with the residual $p_1$ of
$p$ after $q_1$ and the drafts $q_2, \dots, q_k$. The result is the kept token and whether some
draft was accepted.

Source: the multi-draft step of X. Miao et al., *SpecInfer: Accelerating Large Language Model
Serving with Tree-based Speculative Inference and Verification*, ASPLOS, 2024, in substance. -/
noncomputable def multiStep (p : PMF V) : List (PMF V) → PMF (V × Bool)
  | [] => p.map fun y => (y, false)
  | q :: qs => q.bind fun x => (coin (accept p q x) (min_le_left _ _)).bind fun b =>
      if b then PMF.pure (x, true) else multiStep (SpeculativeSampling.residual p q) qs

/-- **Probability that every draft is rejected.** For a law $p$ and draft laws $q_1, \dots, q_k$,
the product $\prod_{i=1}^{k} (1 - \alpha_i)$ with $\alpha_i = \sum_x \min(p_{i-1}(x), q_i(x))$,
where $p_0 = p$ and $p_i$ is the residual of $p_{i-1}$ after $q_i$; an empty list of drafts gives
$1$.

Source: introduced here, as notation. -/
noncomputable def rejectAll (p : PMF V) : List (PMF V) → ℝ≥0∞
  | [] => 1
  | q :: qs => (1 - ∑' x, min (p x) (q x)) * rejectAll (SpeculativeSampling.residual p q) qs


-- the kept token of one step with a fallback law `f` after a rejection
private theorem map_fst_bind (p q f : PMF V) (g : PMF (V × Bool)) (hg : g.map Prod.fst = f) :
    (q.bind fun x => (coin (accept p q x) (min_le_left _ _)).bind fun b =>
      if b then PMF.pure (x, true) else g).map Prod.fst =
    q.bind fun x => (coin (accept p q x) (min_le_left _ _)).bind fun b =>
      if b then PMF.pure x else f := by
  simp only [PMF.map_bind]
  congr 1
  funext x
  congr 1
  funext b
  cases b
  · simpa using hg
  · simp [PMF.pure_map]

-- the probability that one step with a fallback `g` ends without an accepted draft
private theorem map_snd_bind_false (p q : PMF V) (g : PMF (V × Bool)) :
    (q.bind fun x => (coin (accept p q x) (min_le_left _ _)).bind fun b =>
      if b then PMF.pure (x, true) else g).map Prod.snd false =
    (∑' x, q x * (1 - accept p q x)) * g.map Prod.snd false := by
  simp only [PMF.map_bind, apply_ite (PMF.map Prod.snd), PMF.pure_map, PMF.bind_apply, tsum_bool]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  simp [coin, PMF.ofFintype_apply, PMF.pure_apply, mul_assoc]

/-- **Speculative sampling with $k \ge 0$ drafts from any laws keeps the law of the large model.**
For a law $p$ on a set of tokens and draft laws $q_1, \dots, q_k$, the token kept by one step with
$k$ drafts, drawn independently from $q_1, \dots, q_k$ and tried in turn against the residuals, has
the law $p$.

Source: derived here, by induction from the case of one draft; in substance in X. Miao et al.,
*SpecInfer: Accelerating Large Language Model Serving with Tree-based Speculative Inference and
Verification*, ASPLOS, 2024. -/
theorem map_fst_multiStep (p : PMF V) (qs : List (PMF V)) :
    (multiStep p qs).map Prod.fst = p := by
  induction qs generalizing p with
  | nil =>
    simp only [multiStep, PMF.map_comp, Function.comp_def]
    exact PMF.map_id p
  | cons q qs ih =>
    have h1 := map_fst_bind p q _ _ (ih (SpeculativeSampling.residual p q))
    have h2 := map_fst_bind p q (SpeculativeSampling.residual p q)
      ((SpeculativeSampling.residual p q).map fun y => (y, false))
      (by simp only [PMF.map_comp, Function.comp_def]
          exact PMF.map_id (SpeculativeSampling.residual p q))
    rw [multiStep, h1, ← h2]
    exact (step_spec p q).1

/-- **One step with $k \ge 0$ drafts accepts some draft with probability
$1 - \prod_{i=1}^{k} (1 - \alpha_i)$, with $\alpha_i = \sum_x \min(p_{i-1}(x), q_i(x))$.** For a law
$p$ on a set of tokens and draft laws $q_1, \dots, q_k$, with $p_0 = p$ and $p_i$ the residual of
$p_{i-1}$ after $q_i$, the probability that some draft is accepted is
$1 - \prod_{i=1}^{k} (1 - \alpha_i)$.

Source: derived here. -/
theorem multiStep_accept (p : PMF V) (qs : List (PMF V)) :
    (multiStep p qs).map Prod.snd true = 1 - rejectAll p qs := by
  -- the probability of no accepted draft is the product
  have hfalse : ∀ (p : PMF V) (qs : List (PMF V)),
      (multiStep p qs).map Prod.snd false = rejectAll p qs := by
    intro p qs
    induction qs generalizing p with
    | nil => simp [multiStep, rejectAll, PMF.map_comp, Function.comp_def]
    | cons q qs ih =>
      have hstep := map_snd_bind_false p q
        ((SpeculativeSampling.residual p q).map fun y => (y, false))
      have hone : (step p q).map Prod.snd false + (step p q).map Prod.snd true = 1 := by
        rw [← tsum_bool, PMF.tsum_coe]
      rw [(step_spec p q).2.1] at hone
      have hrej : (step p q).map Prod.snd false = 1 - ∑' x, min (p x) (q x) := by
        rw [← hone, ENNReal.add_sub_cancel_right]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hone)
      rw [multiStep, map_snd_bind_false, ih, rejectAll, ← hrej]
      rw [step, hstep]
      simp [PMF.map_comp, Function.comp_def]
  have hone : (multiStep p qs).map Prod.snd false + (multiStep p qs).map Prod.snd true = 1 := by
    rw [← tsum_bool, PMF.tsum_coe]
  rw [hfalse] at hone
  rw [← hone, ENNReal.add_sub_cancel_left]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hone)

end Cslib.MachineLearning.Sampling.MultiDraftSpeculative
