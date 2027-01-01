/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw
import CSLibExt.MachineLearning.Bandit.RewardStackRounds
import CSLibExt.MachineLearning.UCB.RegretBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import MathlibExt.Probability.Moments.SubGaussianMaximal

/-!
# Regret of sparse-sampling corticostriatal learning

The basic CogLink network of Wang, Lynch and Halassa learns an `A`-armed bandit with a
corticostriatal circuit. Arm `a` is represented by `M` synaptic weights `v_{a,1}, …, v_{a,M}`,
initialised at `V̄_{a,m}`. At each trial, sparse premotor activity samples, for each arm, the
average of a uniformly random set of `K` of its weights; the motor stage chooses the arm with the
largest sample; and each weight `v` of the chosen arm moves to `v + η(N) (r - v)`, where `r` is
the reward and `N` the number of times the arm has been chosen, this trial included. Theorem 2 of
the source bounds the regret for `K = 1`, `η(n) = 1/(1 + n)` and `V̄_{a,m} = c m / M`.

## Main definitions

* `weight η V t h a m`: the `m`-th weight of arm `a` after the history `h` of `t` trials.
* `policy η V`: the algorithm with sparsity `K = 1` as a policy: after a history, each arm samples
  one of its weights uniformly and independently, and the arm with the largest sample is chosen
  (the least such arm on ties).

## Main result

* `regret_le`: **Regret bound for sparse-sampling corticostriatal learning.**

## References

* M. B. Wang, N. Lynch and M. M. Halassa, *The neural basis for uncertainty processing in
  hierarchical decision making*, Nature Communications 16, 9096 (2025),
  <https://doi.org/10.1038/s41467-025-63994-y>: Results, Theorem 1 (p. 6); Methods, "The regret of
  the algorithm is nearly optimal", Algorithm 1 and Theorem 2 (p. 17), with the proof
  (pp. 18–19).
* S. Agrawal and N. Goyal, *Near-optimal regret bounds for Thompson sampling*, Journal of the ACM
  64(5) (2017), <https://doi.org/10.1145/3088510>, whose analysis of Thompson sampling gives the
  comparison (4.25) of the source.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Cslib.MachineLearning Cslib.MachineLearning.Bandit
open scoped ENNReal NNReal

namespace Domains.Biology.Neuroscience.CorticostriatalBandit

variable {A M : ℕ}

/-! ### The algorithm -/

/- The weights after a history of `t` trials: they start at `V a m`, and after a trial in which
arm `a` is chosen with reward `r`, each weight `v` of arm `a` becomes `v + η N (r - v)`, where `N`
is the number of trials so far in which `a` was chosen, this one included; the weights of the other
arms are unchanged. This is the update (4.15) of the source with the counts of its Algorithm 1. -/
noncomputable def weight (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) :
    (t : ℕ) → History A t → Fin A → Fin M → ℝ
  | 0, _ => V
  | t + 1, h => fun a m ↦
    if (h (Fin.last t)).1 = a then
      weight η V t (Fin.init h) a m + η (pullCount a (Fin.init h : History A t) + 1) *
        ((h (Fin.last t)).2 - weight η V t (Fin.init h) a m)
    else weight η V t (Fin.init h) a m

/- For `A ≥ 1` arms, the least arm at which `s` is largest. -/
noncomputable def argmaxArm [NeZero A] (s : Fin A → ℝ) : Fin A :=
  ((List.finRange A).argmax s).getD 0

/- For `A ≥ 1` arms, the arm chosen after the history `h` when each arm `a` samples its weight
`m a`: the least arm whose sampled weight is largest. -/
noncomputable def sampledArm [NeZero A] (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) {t : ℕ}
    (h : History A t) (m : Fin A → Fin M) : Fin A :=
  argmaxArm fun a ↦ weight η V t h a (m a)

/- The weights after `h` and a further trial with arm `b` and reward `r`. -/
theorem weight_snoc (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) {t : ℕ} (h : History A t) (b : Fin A)
    (r : ℝ) (a : Fin A) (m : Fin M) :
    weight η V (t + 1) (Fin.snoc h (b, r)) a m =
      if b = a then weight η V t h a m + η (pullCount a h + 1) * (r - weight η V t h a m)
      else weight η V t h a m := by
  simp only [weight, Fin.init_snoc, Fin.snoc_last]

/- For any learning rates `η` and initial weights `V`, each weight after `t` trials is a measurable
function of the history. -/
theorem measurable_weight (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) (t : ℕ) (a : Fin A) (m : Fin M) :
    Measurable fun h : History A t ↦ weight η V t h a m := by
  induction t generalizing a with
  | zero => exact measurable_const
  | succ t ih =>
    have hinit : Measurable fun h : History A (t + 1) ↦ (Fin.init h : History A t) :=
      measurable_pi_iff.2 fun s ↦ measurable_pi_apply _
    have hlast : Measurable fun h : History A (t + 1) ↦ h (Fin.last t) := measurable_pi_apply _
    have hw : Measurable fun h : History A (t + 1) ↦ weight η V t (Fin.init h) a m :=
      (ih a).comp hinit
    have hη : Measurable fun h : History A (t + 1) ↦
        η (pullCount a (Fin.init h : History A t) + 1) :=
      (measurable_of_countable fun n ↦ η (n + 1)).comp ((measurable_pullCount a).comp hinit)
    exact Measurable.ite (hlast.fst (measurableSet_singleton a))
      (hw.add (hη.mul (hlast.snd.sub hw))) hw

/- For `A ≥ 1` arms, `List.argmax` returns the least maximizer of `s`. -/
private theorem argmax_finRange_eq [NeZero A] (s : Fin A → ℝ) :
    (List.finRange A).argmax s = some (argmaxArm s) := by
  cases h : (List.finRange A).argmax s with
  | none =>
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h
    exact absurd h (NeZero.ne A)
  | some m => rw [argmaxArm, h, Option.getD_some]

/- For `A ≥ 1` arms, the least maximizer is a maximizer. -/
theorem le_argmaxArm [NeZero A] (s : Fin A → ℝ) (b : Fin A) : s b ≤ s (argmaxArm s) :=
  List.le_of_mem_argmax (List.mem_finRange b) (argmax_finRange_eq s)

/- For `A ≥ 1` arms, an arm at which `s` is larger than at every other arm is the least
maximizer. -/
theorem argmaxArm_eq_of_forall_lt [NeZero A] {s : Fin A → ℝ} {a : Fin A}
    (h : ∀ b, b ≠ a → s b < s a) : argmaxArm s = a := by
  by_contra hne
  exact (h _ hne).not_ge (le_argmaxArm s a)

/- For `A ≥ 1` arms, the least maximizer of `A` measurable real functions is measurable. -/
theorem measurable_argmaxArm [NeZero A] {α : Type*} [MeasurableSpace α] {F : Fin A → α → ℝ}
    (hF : ∀ a, Measurable (F a)) : Measurable fun x ↦ argmaxArm fun a ↦ F a x := by
  refine measurable_to_countable' fun m ↦ ?_
  have hset : (fun x ↦ argmaxArm fun a ↦ F a x) ⁻¹' {m} =
      {x | (∀ a : Fin A, F a x ≤ F m x) ∧
        ∀ a : Fin A, F m x ≤ F a x → (List.finRange A).idxOf m ≤ (List.finRange A).idxOf a} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← Option.some_inj, ← argmax_finRange_eq,
      List.argmax_eq_some_iff]
    simp
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hF a) (hF m))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hF m) (hF a))

/- The kernel of the algorithm at trial `t + 1`, for `A ≥ 1` arms: after the history `h` of `t`
trials, the uniform mixture, over the choices `m : Fin A → Fin M` of the sampled weights, of the
point masses at the arm chosen. For `M ≥ 1` weights per arm it is the law of the arm chosen when
each arm samples one of its `M` weights uniformly and independently; for `M = 0` there is no
choice and it is the zero measure. -/
noncomputable def policyKernel [NeZero A] (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) (t : ℕ) :
    Kernel (History A t) (Fin A) where
  toFun h := ∑ m : Fin A → Fin M,
    (Fintype.card (Fin A → Fin M) : ℝ≥0∞)⁻¹ • Measure.dirac (sampledArm η V h m)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun m _ ↦ Measurable.const_mul ?_ _
    simp_rw [Measure.dirac_apply' _ hS]
    exact (measurable_indicator_const_iff 1).mpr
      ((measurable_argmaxArm fun a ↦ measurable_weight η V t a (m a)) hS)

/- The algorithm with sparsity `K = 1`, learning rates `η` and initial weights `V`, for `A ≥ 1`
arms and `M ≥ 1` weights per arm, as a policy: its kernel at trial `t + 1` is `policyKernel η V t`.
-/
noncomputable def policy [NeZero A] [NeZero M] (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) :
    Policy A where
  kernel := policyKernel η V
  isMarkovKernel_kernel t := ⟨fun h ↦ ⟨by
    change (∑ m : Fin A → Fin M, (Fintype.card (Fin A → Fin M) : ℝ≥0∞)⁻¹ •
      Measure.dirac (sampledArm η V h m)) Set.univ = 1
    simp only [_root_.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne M]) (by simp)⟩⟩

/-! ### Facts about the algorithm -/

/- With the learning rates `η(n) = 1 / (1 + n)`, the `m`-th weight of arm `a` after a history `h`
is `(V a m + S) / (N + 1)`, where `N` is the number of trials of `h` in which `a` is chosen and `S`
the sum of their rewards (eq. (4.19) of the source). -/
theorem weight_eq (V : Fin A → Fin M → ℝ) {t : ℕ} (h : History A t) (a : Fin A) (m : Fin M) :
    weight (fun n ↦ 1 / (1 + (n : ℝ))) V t h a m =
      (V a m + ∑ s, if (h s).1 = a then (h s).2 else 0) / (pullCount a h + 1) := by
  induction t with
  | zero => simp [weight, pullCount]
  | succ t ih =>
    rw [← Fin.snoc_init_self h, weight_snoc, ih, pullCount_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hN : (0 : ℝ) < pullCount a (Fin.init h : History A t) + 1 := by positivity
    by_cases hb : (h (Fin.last t)).1 = a
    · simp only [hb, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · simp [hb]

/- For `A ≥ 1` arms, after the history `h`, the kernel of the algorithm gives the arm `b` the mass
`#{m | sampledArm η V h m = b} / M ^ A`. For `M ≥ 1` weights per arm, this is the probability that
`b` is chosen, the proportion of choices of the sampled weights for which `b` is chosen. -/
theorem policyKernel_apply_singleton [NeZero A] (η : ℕ → ℝ) (V : Fin A → Fin M → ℝ) {t : ℕ}
    (h : History A t) (b : Fin A) :
    policyKernel η V t h {b} =
      (Fintype.card (Fin A → Fin M) : ℝ≥0∞)⁻¹ * #{m | sampledArm η V h m = b} := by
  change (∑ m : Fin A → Fin M, (Fintype.card (Fin A → Fin M) : ℝ≥0∞)⁻¹ •
    Measure.dirac (sampledArm η V h m)) {b} = _
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator, Set.mem_singleton_iff,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/- The comparison of eq. (4.25) of the source, from Agrawal and Goyal's analysis of Thompson
sampling (see the References), as a count over the choices `m` of the sampled weights: for `A ≥ 1`
arms, weights `w`, arms `a ≠ a₀` and a threshold `y`, the choices for which `a` is chosen with a
sample at most `y`, times the weights of `a₀` above `y`, number at most the weights of `a₀` at most
`y` times the choices for which `a₀` is chosen. -/
theorem card_argmaxArm_le [NeZero A] (w : Fin A → Fin M → ℝ) {a a₀ : Fin A} (ha : a ≠ a₀)
    (y : ℝ) :
    #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a ∧ w a (m a) ≤ y} *
        #{j | y < w a₀ j} ≤
      #{j | w a₀ j ≤ y} * #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a₀} := by
  classical
  set R : (Fin A → Fin M) → Prop := fun m ↦ (∀ b, b ≠ a₀ → w b (m b) ≤ w a (m a)) ∧ w a (m a) ≤ y
  set S := ({m | w a₀ (m a₀) ≤ y ∧ R m} : Finset (Fin A → Fin M))
  set U := ({m | y < w a₀ (m a₀) ∧ R m} : Finset (Fin A → Fin M))
  have hSa : #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a ∧ w a (m a) ≤ y} ≤ #S := by
    refine card_le_card fun m hm ↦ ?_
    simp only [S, R, mem_filter, mem_univ, true_and] at hm ⊢
    obtain ⟨hma, hy⟩ := hm
    have hle : ∀ b, w b (m b) ≤ w a (m a) := fun b ↦ by
      simpa [hma] using le_argmaxArm (fun b ↦ w b (m b)) b
    exact ⟨(hle a₀).trans hy, fun b _ ↦ hle b, hy⟩
  have hU : #U ≤ #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a₀} := by
    refine card_le_card fun m hm ↦ ?_
    simp only [U, R, mem_filter, mem_univ, true_and] at hm ⊢
    obtain ⟨hy₀, hle, hy⟩ := hm
    exact argmaxArm_eq_of_forall_lt fun b hb ↦ ((hle b hb).trans hy).trans_lt hy₀
  have hinj : #(S ×ˢ ({j | y < w a₀ j} : Finset (Fin M))) ≤
      #(({j | w a₀ j ≤ y} : Finset (Fin M)) ×ˢ U) := by
    refine card_le_card_of_injOn (fun p ↦ (p.1 a₀, Function.update p.1 a₀ p.2)) ?_ ?_
    · rintro ⟨m, j⟩ hp
      simp only [S, U, R, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
        Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨hm₀, hle, hy⟩, hj⟩ := hp
      refine ⟨hm₀, by simpa using hj, fun b hb ↦ ?_, ?_⟩
      · simpa [Function.update_of_ne hb, Function.update_of_ne ha] using hle b hb
      · simpa [Function.update_of_ne ha] using hy
    · rintro ⟨m, j⟩ _ ⟨m', j'⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h0, h1⟩ := heq
      have hj : j = j' := by simpa using congrFun h1 a₀
      refine Prod.ext (funext fun b ↦ ?_) hj
      by_cases hb : b = a₀
      · subst hb
        exact h0
      · simpa [Function.update_of_ne hb] using congrFun h1 b
  rw [card_product, card_product] at hinj
  calc _ ≤ #S * #{j | y < w a₀ j} := Nat.mul_le_mul_right _ hSa
    _ ≤ #{j | w a₀ j ≤ y} * #U := hinj
    _ ≤ _ := Nat.mul_le_mul_left _ hU

/- The comparison of `card_argmaxArm_le` in the form used on the good event. Let `A ≥ 1` and
`M ≥ 1`, let `w` be weights, `a ≠ a₀` arms and `y` a threshold. Suppose that when `P₁` fails every
weight of `a₀` is above `y`, that when `P₁` holds at most half of the weights of `a₀` are at most
`y`, and that when `P₂` fails every weight of `a` is at most `y`. Then the choices of the sampled
weights for which `a` is chosen number at most those for which `a₀` is chosen if `P₁` holds, plus
those for which `a` is chosen if `P₂` holds. -/
theorem card_argmaxArm_eq_le [NeZero A] [NeZero M] (w : Fin A → Fin M → ℝ) {a a₀ : Fin A}
    (ha : a ≠ a₀) (y : ℝ) (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂]
    (h₁ : ¬P₁ → ∀ j, y < w a₀ j) (h₂ : P₁ → #{j | w a₀ j ≤ y} ≤ #{j | y < w a₀ j})
    (h₃ : ¬P₂ → ∀ j, w a j ≤ y) :
    #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} ≤
      (if P₁ then #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a₀} else 0) +
        (if P₂ then #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} else 0) := by
  classical
  set X := #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a ∧ w a (m a) ≤ y}
  set Y := #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a ∧ ¬w a (m a) ≤ y}
  have hsplit : #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} = X + Y := by
    rw [← card_filter_add_card_filter_not (fun m : Fin A → Fin M ↦ w a (m a) ≤ y),
      filter_filter, filter_filter]
  have hM : #{j | w a₀ j ≤ y} + #{j | y < w a₀ j} = M := by
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (w a₀ · ≤ y)
  have hcmp := card_argmaxArm_le w ha y
  have hX : X ≤ if P₁ then #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a₀} else 0 := by
    by_cases hP : P₁
    · simp only [hP, ↓reduceIte]
      have hle := h₂ hP
      have hpos : 0 < #{j | y < w a₀ j} := by
        have := NeZero.pos M
        omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc X * #{j | y < w a₀ j} ≤ _ := hcmp
        _ ≤ #{j | y < w a₀ j} * _ := Nat.mul_le_mul_right _ hle
        _ = _ := mul_comm _ _
    · simp only [hP, ↓reduceIte]
      have hzero : #{j | w a₀ j ≤ y} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun j _ ↦ not_le.mpr (h₁ hP j)
      have hall : #{j | y < w a₀ j} = M := by omega
      rw [hzero, zero_mul, hall, Nat.le_zero, Nat.mul_eq_zero] at hcmp
      rcases hcmp with h | h
      · exact h.le
      · exact absurd h (NeZero.ne M)
  have hY : Y ≤ if P₂ then #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} else 0 := by
    by_cases hP : P₂
    · simp only [hP, ↓reduceIte]
      exact card_le_card fun m hm ↦ by
        simp only [mem_filter, mem_univ, true_and] at hm ⊢
        exact hm.1
    · simp only [hP, ↓reduceIte, Nat.le_zero, Y, card_eq_zero, filter_eq_empty_iff]
      exact fun m _ hm ↦ hm.2 (h₃ hP (m a))
  calc #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} = X + Y := hsplit
    _ ≤ _ := Nat.add_le_add hX hY

/- On the good event, every weight of the best arm `a₀` is above `μ - g / 2` once `a₀` has been
chosen `N ≥ 16 L / g²` times, for weights `(c u + S) / (N + 1)` with `c, u > 0`, mean `μ ≤ 1`,
`0 < g ≤ 1`, `L ≥ 1`, and a sum of rewards `S ≥ N μ - √(N L)`. -/
theorem lt_weight_of_le_count {c u μ g L S : ℝ} {N : ℕ} (hc : 0 < c) (hu : 0 < u) (hμ : μ ≤ 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (hL : 1 ≤ L) (hN : 16 * L / g ^ 2 ≤ N)
    (hS : N * μ - √(N * L) ≤ S) : μ - g / 2 < (c * u + S) / (N + 1) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hN' : 16 * L ≤ N * g ^ 2 := by rwa [div_le_iff₀ hg2] at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : √(N * L) ≤ N * g / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hNg : 4 ≤ N * g / 4 := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hc hu]

/- On the good event, while the best arm `a₀` has been chosen `N < 16 L / g²` times, its weights
`(c u + S) / (N + 1)` with `u ≥ 1 / 2` are above `μ - g / 2`, for `c = 16 L / Δ`, `0 < Δ ≤ g ≤ 1`,
`μ ≤ 1`, `L ≥ 1` and a sum of rewards `S ≥ N μ - √(N L)`. -/
theorem lt_weight_of_count_lt {c u μ g L S Δ : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hc : c = 16 * L / Δ)
    (hu : 1 / 2 ≤ u) (hμ : μ ≤ 1) (hg : Δ ≤ g) (hg1 : g ≤ 1) (hL : 1 ≤ L)
    (hN : (N : ℝ) < 16 * L / g ^ 2) (hS : N * μ - √(N * L) ≤ S) :
    μ - g / 2 < (c * u + S) / (N + 1) := by
  have hg0 : 0 < g := hΔ.trans_le hg
  have hg2 : 0 < g ^ 2 := by positivity
  have hN' : N * g ^ 2 < 16 * L := by rwa [lt_div_iff₀ hg2] at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : √(N * L) ≤ 4 * L / g := by
    rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ hg2]
    nlinarith
  have hcu : 8 * L / g ≤ c * u := by
    rw [hc]
    have h1 : 8 * L / g ≤ 8 * L / Δ := div_le_div_of_nonneg_left (by positivity) hΔ hg
    have h2 : 8 * L / Δ ≤ 16 * L / Δ * u := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hΔ]
      nlinarith
    exact h1.trans h2
  have h4 : 4 ≤ 4 * L / g := by
    rw [le_div_iff₀ hg0]
    nlinarith
  rw [lt_div_iff₀ (by positivity)]
  have : 4 * L / g + 4 * L / g = 8 * L / g := by ring
  nlinarith

/- On the good event, every weight `(c u + S) / (N + 1)` with `u ≤ 1` of an arm of mean
`μ ≥ 0` and gap `g > 0` is at most `μ + g / 2` once the arm has been chosen `N ≥ 48 D L / g²`
times, for `c = 16 L / Δ`, `Δ > 0`, `g ≤ D Δ`, `D ≥ 1`, `L > 0` and a sum of rewards
`S ≤ N μ + √(N L)`. -/
theorem weight_le_of_le_count {c u μ g L S Δ D : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hc : c = 16 * L / Δ)
    (hu : u ≤ 1) (hμ : 0 ≤ μ) (hg : 0 < g) (hgD : g ≤ D * Δ) (hD : 1 ≤ D)
    (hL : 0 < L) (hN : 48 * D * L / g ^ 2 ≤ N) (hS : S ≤ N * μ + √(N * L)) :
    (c * u + S) / (N + 1) ≤ μ + g / 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hN' : 48 * D * L ≤ N * g ^ 2 := by rwa [div_le_iff₀ hg2] at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : √(N * L) ≤ N * g / 6 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hc' : c ≤ 16 * D * L / g := by
    rw [hc, div_le_div_iff₀ hΔ hg]
    nlinarith
  have hcN : 16 * D * L / g ≤ N * g / 3 := by
    rw [div_le_div_iff₀ hg (by norm_num)]
    nlinarith
  have hcu : c * u ≤ c := by
    have : 0 ≤ c := by rw [hc]; positivity
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/- Under the algorithm for `A ≥ 1` arms and `M ≥ 1` weights per arm, with the weights
`V̄_{a,m} = c m / M`, `c = 16 L / Δ`, and the learning rates `η(n) = 1 / (1 + n)`, consider a
history `h` of `t` trials and stacks `x` such that, for every arm, the rewards of `h` are the first
entries of its stack (`hcons`), and arms `a ≠ a₀` with means `μ₀ ≤ 1` and `μa ≥ 0` and gap
`g = μ₀ - μa` with `0 < Δ ≤ g ≤ D Δ`, `g ≤ 1`, `D ≥ 1` and `L ≥ 1`. Suppose that for every
`1 ≤ n ≤ t` the sum of the first `n` entries of `a₀`'s stack is at least `n μ₀ - √(n L)` and that of
`a`'s stack at most `n μa + √(n L)`. Then the probability that the algorithm chooses `a` after `h`
is at most the probability that it chooses `a₀` if `a₀` has been chosen fewer than `⌈16 L / g²⌉`
times, plus the probability that it chooses `a` if `a` has been chosen fewer than `⌈48 D L / g²⌉`
times. -/
theorem policyKernel_apply_le [NeZero A] [NeZero M] {L Δ D μ₀ μa : ℝ} {a a₀ : Fin A}
    (ha : a ≠ a₀) (hΔ : 0 < Δ) (hgΔ : Δ ≤ μ₀ - μa) (hgD : μ₀ - μa ≤ D * Δ) (hg1 : μ₀ - μa ≤ 1)
    (hD : 1 ≤ D) (hL : 1 ≤ L) (hμ₀ : μ₀ ≤ 1) (hμa : 0 ≤ μa) {t : ℕ} (h : History A t)
    (x : ℕ → Fin A → ℝ)
    (hcons : ∀ b, (∑ s, if (h s).1 = b then (h s).2 else 0) = ∑ j ∈ range (pullCount b h), x j b)
    (hgood₀ : ∀ n ∈ Icc 1 t, n * μ₀ - √(n * L) ≤ ∑ i ∈ range n, x i a₀)
    (hgooda : ∀ n ∈ Icc 1 t, ∑ i ∈ range n, x i a ≤ n * μa + √(n * L)) :
    policyKernel (M := M) (fun n ↦ 1 / (1 + n)) (fun _ m ↦ 16 * L / Δ * (m + 1) / M) t h {a} ≤
      (if pullCount a₀ h < ⌈16 * L / (μ₀ - μa) ^ 2⌉₊ then
        policyKernel (M := M) (fun n ↦ 1 / (1 + n)) (fun _ m ↦ 16 * L / Δ * (m + 1) / M) t h {a₀}
        else 0) +
      (if pullCount a h < ⌈48 * D * L / (μ₀ - μa) ^ 2⌉₊ then
        policyKernel (M := M) (fun n ↦ 1 / (1 + n)) (fun _ m ↦ 16 * L / Δ * (m + 1) / M) t h {a}
        else 0) := by
  classical
  set g := μ₀ - μa with hg_def
  set c := 16 * L / Δ with hc_def
  set V : Fin A → Fin M → ℝ := fun _ m ↦ 16 * L / Δ * (m + 1) / M with hV
  set w : Fin A → Fin M → ℝ := fun b j ↦ weight (fun n ↦ 1 / (1 + (n : ℝ))) V t h b j with hw
  have hg0 : 0 < g := hΔ.trans_le hgΔ
  have hc0 : 0 < c := by positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hwj : ∀ b j, w b j = (c * (((j : ℕ) + 1 : ℝ) / M) + ∑ i ∈ range (pullCount b h), x i b) /
      (pullCount b h + 1) := by
    intro b j
    simp only [hw, weight_eq, hcons b, hV, hc_def]
    ring
  set y := μ₀ - g / 2 with hy
  have h₁ : ¬pullCount a₀ h < ⌈16 * L / g ^ 2⌉₊ → ∀ j, y < w a₀ j := by
    intro hP j
    have hK := not_lt.mp hP
    have hN1 : 1 ≤ pullCount a₀ h := (Nat.ceil_pos.mpr (by positivity)).trans_le hK
    rw [hwj]
    exact lt_weight_of_le_count hc0 (by positivity) hμ₀ hg0 hg1 hL (Nat.ceil_le.mp hK)
      (hgood₀ _ (mem_Icc.mpr ⟨hN1, pullCount_le a₀ h⟩))
  have hkey : pullCount a₀ h < ⌈16 * L / g ^ 2⌉₊ → ∀ j : Fin M, M ≤ 2 * ((j : ℕ) + 1) →
      y < w a₀ j := by
    intro hP j hj
    have hN : (pullCount a₀ h : ℝ) < 16 * L / g ^ 2 := Nat.lt_ceil.mp hP
    have hu : 1 / 2 ≤ (((j : ℕ) + 1 : ℝ) / M) := by
      rw [le_div_iff₀ hM0]
      have : (M : ℝ) ≤ 2 * ((j : ℕ) + 1) := by exact_mod_cast hj
      linarith
    have hS : (pullCount a₀ h : ℝ) * μ₀ - √(pullCount a₀ h * L) ≤
        ∑ i ∈ range (pullCount a₀ h), x i a₀ := by
      rcases Nat.eq_zero_or_pos (pullCount a₀ h) with h0 | h0
      · simp [h0]
      · exact hgood₀ _ (mem_Icc.mpr ⟨h0, pullCount_le a₀ h⟩)
    rw [hwj]
    exact lt_weight_of_count_lt hΔ hc_def hu hμ₀ hgΔ hg1 hL hN hS
  have h₂ : pullCount a₀ h < ⌈16 * L / g ^ 2⌉₊ → #{j | w a₀ j ≤ y} ≤ #{j | y < w a₀ j} := by
    intro hP
    calc #{j | w a₀ j ≤ y} ≤ #{j : Fin M | 2 * ((j : ℕ) + 1) < M} := by
          refine card_le_card fun j hj ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          by_contra hlt
          exact (hkey hP j (not_lt.mp hlt)).not_ge hj
      _ ≤ #{j : Fin M | M ≤ 2 * ((j : ℕ) + 1)} := by
          refine card_le_card_of_injOn Fin.rev (fun j hj ↦ ?_) (Fin.rev_injective.injOn)
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.val_rev] at hj ⊢
          omega
      _ ≤ #{j | y < w a₀ j} := by
          refine card_le_card fun j hj ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          exact hkey hP j hj
  have h₃ : ¬pullCount a h < ⌈48 * D * L / g ^ 2⌉₊ → ∀ j, w a j ≤ y := by
    intro hP j
    have hK := not_lt.mp hP
    have hN1 : 1 ≤ pullCount a h := (Nat.ceil_pos.mpr (by positivity)).trans_le hK
    have hu : (((j : ℕ) + 1 : ℝ) / M) ≤ 1 := by
      rw [div_le_one hM0]
      exact_mod_cast j.isLt
    rw [hwj, show y = μa + g / 2 by rw [hy, hg_def]; ring]
    exact weight_le_of_le_count hΔ hc_def hu hμa hg0 hgD hD (by linarith) (Nat.ceil_le.mp hK)
      (hgooda _ (mem_Icc.mpr ⟨hN1, pullCount_le a h⟩))
  have hcard := card_argmaxArm_eq_le w ha y _ _ h₁ h₂ h₃
  simp only [policyKernel_apply_singleton]
  have hsa : ∀ b, #{m : Fin A → Fin M | sampledArm (fun n ↦ 1 / (1 + (n : ℝ))) V h m = b} =
      #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = b} := fun b ↦ rfl
  rw [hsa a, hsa a₀]
  set C := (Fintype.card (Fin A → Fin M) : ℝ≥0∞)⁻¹
  calc C * (#{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} : ℝ≥0∞)
      ≤ C * (((if pullCount a₀ h < ⌈16 * L / g ^ 2⌉₊ then
            #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a₀} else 0) +
          (if pullCount a h < ⌈48 * D * L / g ^ 2⌉₊ then
            #{m : Fin A → Fin M | argmaxArm (fun b ↦ w b (m b)) = a} else 0) : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = _ := by
        push_cast
        rw [mul_add]
        congr 1 <;> split_ifs <;> simp

/-! ### Rewards in `[0, 1]` -/

section Bounded

variable (ν : StochasticBandit A)

/- For a stochastic bandit whose rewards lie in `[0, 1]` almost surely, the mean of every arm lies
in `[0, 1]`. -/
theorem mean_mem_Icc (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1) (a : Fin A) :
    ν.mean a ∈ Set.Icc (0 : ℝ) 1 :=
  (convex_Icc 0 1).integral_mem isClosed_Icc (hν a)
    (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable (hν a))

/- A stochastic bandit whose rewards lie in `[0, 1]` almost surely has finite means. -/
theorem hasFiniteMeans_of_mem_Icc (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1) :
    ν.HasFiniteMeans := fun a ↦ Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable (hν a)

/- Hoeffding's lemma for rewards in `[0, 1]`: if the rewards lie in `[0, 1]` almost surely, the
centred reward of every arm has a sub-Gaussian moment-generating function with parameter
`(1/2)² = 1/4` under its law. -/
private theorem hasSubgaussianMGF_of_mem_Icc' (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin A) :
    HasSubgaussianMGF (fun r ↦ r - ν.mean a) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (ν.law a) :=
  hasSubgaussianMGF_of_mem_Icc (X := id) measurable_id.aemeasurable (hν a)

private theorem four_mul_param : (4 : ℝ) * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by
  norm_num

/- Concentration of the stacks, upper deviations: for a stochastic bandit whose rewards lie in
`[0, 1]` almost surely, an arm `b`, `N ∈ ℕ` and `L > 0`, under the law of the stacks the probability
that the sum of the first `n` entries of `b`'s stack exceeds `n μ_b + √(n L)` for some `1 ≤ n ≤ N`
is at most `(⌊log₂ N⌋ + 1) exp (-L)`. -/
private theorem stackLaw_exists_lt_sum_le (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin A) (N : ℕ) {L : ℝ} (hL : 0 < L) :
    (UCB.stackLaw ν).real
        {x | ∃ n ∈ Icc 1 N, n * ν.mean b + √(n * L) < ∑ i ∈ range n, x i b} ≤
      (Nat.log 2 N + 1) * exp (-L) := by
  have h := HasSubgaussianMGF.measure_exists_sqrt_lt_sum_range_le_of_iIndepFun
    (X := fun i (x : ℕ → Fin A → ℝ) ↦ x i b - ν.mean b)
    (fun i ↦ ((measurable_pi_apply b).comp (measurable_pi_apply i)).sub_const _)
    (UCB.iIndepFun_entry_sub ν b (ν.mean b)) (by norm_num)
    (fun i ↦ UCB.hasSubgaussianMGF_entry_sub (hasSubgaussianMGF_of_mem_Icc' ν hν) i b) N hL
  simpa only [four_mul_param, one_mul, UCB.sum_range_sub, lt_sub_iff_add_lt'] using h

/- Concentration of the stacks, lower deviations: for a stochastic bandit whose rewards lie in
`[0, 1]` almost surely, an arm `b`, `N ∈ ℕ` and `L > 0`, under the law of the stacks the probability
that the sum of the first `n` entries of `b`'s stack is below `n μ_b - √(n L)` for some
`1 ≤ n ≤ N` is at most `(⌊log₂ N⌋ + 1) exp (-L)`. -/
private theorem stackLaw_exists_sum_lt_le (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin A) (N : ℕ) {L : ℝ} (hL : 0 < L) :
    (UCB.stackLaw ν).real
        {x | ∃ n ∈ Icc 1 N, ∑ i ∈ range n, x i b < n * ν.mean b - √(n * L)} ≤
      (Nat.log 2 N + 1) * exp (-L) := by
  have h := HasSubgaussianMGF.measure_exists_sqrt_lt_sum_range_le_of_iIndepFun
    (X := fun i (x : ℕ → Fin A → ℝ) ↦ ν.mean b - x i b)
    (fun i ↦ measurable_const.sub ((measurable_pi_apply b).comp (measurable_pi_apply i)))
    (UCB.iIndepFun_sub_entry ν b (ν.mean b)) (by norm_num)
    (fun i ↦ UCB.hasSubgaussianMGF_sub_entry (hasSubgaussianMGF_of_mem_Icc' ν hν) i b) N hL
  simpa only [four_mul_param, one_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    lt_sub_comm (a := √_)] using h

end Bounded

/-! ### The pull counts of the suboptimal arms -/

/- The good event on the stacks, for arms `a₀` and `a`, `L` and `N`: for every `1 ≤ n ≤ N`, the sum
of the first `n` entries of `a₀`'s stack is at least `n μ_{a₀} - √(n L)`, and that of `a`'s stack is
at most `n μ_a + √(n L)`. -/
def goodEvent (ν : StochasticBandit A) (a₀ a : Fin A) (L : ℝ) (N : ℕ) : Set (ℕ → Fin A → ℝ) :=
  {x | ∀ n ∈ Icc 1 N, n * ν.mean a₀ - √(n * L) ≤ ∑ i ∈ range n, x i a₀ ∧
    ∑ i ∈ range n, x i a ≤ n * ν.mean a + √(n * L)}

/- The good event is a measurable set of stacks. -/
theorem measurableSet_goodEvent (ν : StochasticBandit A) (a₀ a : Fin A) (L : ℝ) (N : ℕ) :
    MeasurableSet (goodEvent ν a₀ a L N) := by
  have hset : goodEvent ν a₀ a L N = ⋂ n ∈ Icc 1 N,
      ({x : ℕ → Fin A → ℝ | n * ν.mean a₀ - √(n * L) ≤ ∑ i ∈ range n, x i a₀} ∩
        {x | ∑ i ∈ range n, x i a ≤ n * ν.mean a + √(n * L)}) := by
    ext x
    simp [goodEvent]
  rw [hset]
  refine Finset.measurableSet_biInter _ fun n _ ↦
    (measurableSet_le measurable_const ?_).inter (measurableSet_le ?_ measurable_const) <;>
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply i)

/- For a stochastic bandit whose rewards lie in `[0, 1]` almost surely, arms `a₀` and `a`, `L > 0`
and `N`, the good event fails with probability at most `2 (⌊log₂ N⌋ + 1) exp (-L)` under the law of
the stacks. -/
private theorem stackLaw_goodEvent_compl_le (ν : StochasticBandit A)
    (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1) (a₀ a : Fin A) {L : ℝ} (hL : 0 < L)
    (N : ℕ) :
    UCB.stackLaw ν (goodEvent ν a₀ a L N)ᶜ ≤
      ENNReal.ofReal (2 * (((Nat.log 2 N : ℕ) : ℝ) + 1) * exp (-L)) := by
  have hsub : (goodEvent ν a₀ a L N)ᶜ ⊆
      {x | ∃ n ∈ Icc 1 N, ∑ i ∈ range n, x i a₀ < n * ν.mean a₀ - √(n * L)} ∪
        {x | ∃ n ∈ Icc 1 N, n * ν.mean a + √(n * L) < ∑ i ∈ range n, x i a} := by
    intro x hx
    simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_le] at hx
    obtain ⟨n, hn, h | h⟩ := hx
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr ⟨n, hn, h⟩
  have h₀ := stackLaw_exists_sum_lt_le ν hν a₀ N hL
  have h₁ := stackLaw_exists_lt_sum_le ν hν a N hL
  have hB : 0 ≤ (((Nat.log 2 N : ℕ) : ℝ) + 1) * exp (-L) := by positivity
  rw [mul_assoc, two_mul, ENNReal.ofReal_add hB hB]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB).2 h₀)
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB).2 h₁)))

/- One trial under the reward-stack model of the algorithm with the weights `V̄_{a,m} = c m / M`,
`c = 16 L / Δ`, and the learning rates `η(n) = 1 / (1 + n)`. For arms `a ≠ a₀` with gap
`g = μ_{a₀} - μ_a`, `Δ ≤ g ≤ D Δ`, `D ≥ 1`, `L ≥ 1`, rewards in `[0, 1]` and a trial `t < T`: the
probability that `a` is chosen at trial `t` is at most the probability that `a₀` is chosen at
trial `t` while chosen fewer than `⌈16 L / g²⌉` times before, plus the probability that `a` is
chosen at trial `t` while chosen fewer than `⌈48 D L / g²⌉` times before, plus the probability that
the good event of horizon `T - 1` fails. -/
private theorem rewardStackLaw_action_le [NeZero A] [NeZero M] (ν : StochasticBandit A)
    (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1) {a₀ a : Fin A} (ha : a ≠ a₀) {Δ D L : ℝ}
    (hΔ : 0 < Δ) (hgΔ : Δ ≤ ν.mean a₀ - ν.mean a) (hgD : ν.mean a₀ - ν.mean a ≤ D * Δ)
    (hD : 1 ≤ D) (hL : 1 ≤ L) {T : ℕ} (t : Fin T) :
    let P := policy (A := A) (M := M) (fun n ↦ 1 / (1 + (n : ℝ)))
      fun _ m ↦ 16 * L / Δ * (m + 1) / M
    rewardStackLaw ν P T {p | (p.2 t).1 = a} ≤
      rewardStackLaw ν P T {p | (p.2 t).1 = a₀ ∧
          pullCount a₀ (Fin.take t t.isLt.le p.2) < ⌈16 * L / (ν.mean a₀ - ν.mean a) ^ 2⌉₊} +
        rewardStackLaw ν P T {p | (p.2 t).1 = a ∧
          pullCount a (Fin.take t t.isLt.le p.2) < ⌈48 * D * L / (ν.mean a₀ - ν.mean a) ^ 2⌉₊} +
        UCB.stackLaw ν (goodEvent ν a₀ a L (T - 1))ᶜ := by
  intro P
  set K₁ := ⌈16 * L / (ν.mean a₀ - ν.mean a) ^ 2⌉₊
  set K₂ := ⌈48 * D * L / (ν.mean a₀ - ν.mean a) ^ 2⌉₊
  set G := goodEvent ν a₀ a L (T - 1) with hG_def
  set ρ := rewardStackLaw ν P with hρ
  have hG : MeasurableSet G := measurableSet_goodEvent ν a₀ a L (T - 1)
  have hμ₀ := mean_mem_Icc ν hν a₀
  have hμa := mean_mem_Icc ν hν a
  have hg1 : ν.mean a₀ - ν.mean a ≤ 1 := by linarith [hμ₀.2, hμa.1]
  have hκ : ∀ t, P.kernel t =
      policyKernel (M := M) (fun n ↦ 1 / (1 + (n : ℝ))) (fun _ m ↦ 16 * L / Δ * (m + 1) / M) t :=
    fun t ↦ rfl
  have hSG : MeasurableSet {q : (ℕ → Fin A → ℝ) × History A t | q.1 ∈ G} := measurable_fst hG
  let S (b : Fin A) (K : ℕ) : Set ((ℕ → Fin A → ℝ) × History A t) := {q | pullCount b q.2 < K}
  have hS : ∀ b K, MeasurableSet (S b K) := fun b K ↦
    ((measurable_pullCount b).comp measurable_snd) measurableSet_Iio
  have hk : ∀ b K, Measurable ((S b K).indicator fun q ↦ P.kernel t q.2 {b}) := fun b K ↦
    (((P.kernel t).measurable_coe (measurableSet_singleton b)).comp measurable_snd).indicator
      (hS b K)
  have hterm : ∀ b K, ∫⁻ q, (S b K).indicator (fun q ↦ P.kernel t q.2 {b}) q ∂ρ t =
      ρ T {p | (p.2 t).1 = b ∧ pullCount b (Fin.take t t.isLt.le p.2) < K} := by
    intro b K
    rw [lintegral_indicator (hS b K), ← rewardStackLaw_take_mem_action_eq ν P t.isLt (hS b K)]
    congr 1
    ext p
    simp [S, and_comm]
  have hsplit : ρ T {p | (p.2 t).1 = a} ≤
      ρ T {p | (p.1, Fin.take t t.isLt.le p.2) ∈ {q | q.1 ∈ G} ∧ (p.2 ⟨t, t.isLt⟩).1 = a} +
        ρ T {p | p.1 ∈ Gᶜ} := by
    refine (measure_mono fun p hp ↦ ?_).trans (measure_union_le _ _)
    by_cases hpG : p.1 ∈ G
    · exact Or.inl ⟨hpG, hp⟩
    · exact Or.inr hpG
  have hGc' : ρ T {p | p.1 ∈ Gᶜ} = UCB.stackLaw ν Gᶜ := by
    rw [UCB.stackLaw, ← map_fst_rewardStackLaw ν P T, Measure.map_apply measurable_fst hG.compl]
    rfl
  have hgoodset : ∫⁻ q in {q | q.1 ∈ G}, P.kernel t q.2 {a} ∂ρ t ≤
      ∫⁻ q, ((S a₀ K₁).indicator (fun q ↦ P.kernel t q.2 {a₀}) q +
        (S a K₂).indicator (fun q ↦ P.kernel t q.2 {a}) q) ∂ρ t := by
    refine le_trans ?_ (setLIntegral_le_lintegral {q | q.1 ∈ G} _)
    refine setLIntegral_mono_ae ?_ ?_
    · exact ((hk a₀ K₁).add (hk a K₂)).aemeasurable
    · filter_upwards [ae_sum_reward_eq_sum_stack ν P t] with q hcons hqG
      have hgood : ∀ n ∈ Icc 1 (t : ℕ), n * ν.mean a₀ - √(n * L) ≤ ∑ i ∈ range n, q.1 i a₀ ∧
          ∑ i ∈ range n, q.1 i a ≤ n * ν.mean a + √(n * L) := fun n hn ↦
        hqG n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
          (mem_Icc.mp hn).2.trans (by have := t.isLt; omega)⟩)
      have hle := policyKernel_apply_le (M := M) ha hΔ hgΔ hgD hg1 hD hL hμ₀.2 hμa.1 q.2 q.1
        hcons (fun n hn ↦ (hgood n hn).1) (fun n hn ↦ (hgood n hn).2)
      rw [hκ]
      simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
      exact hle
  rw [lintegral_add_left (hk a₀ K₁), hterm, hterm] at hgoodset
  calc ρ T {p | (p.2 t).1 = a}
      ≤ ρ T {p | (p.1, Fin.take t t.isLt.le p.2) ∈ {q | q.1 ∈ G} ∧ (p.2 ⟨t, t.isLt⟩).1 = a} +
        ρ T {p | p.1 ∈ Gᶜ} := hsplit
    _ = ∫⁻ q in {q | q.1 ∈ G}, P.kernel t q.2 {a} ∂ρ t + UCB.stackLaw ν Gᶜ := by
        rw [rewardStackLaw_take_mem_action_eq ν P t.isLt hSG, hGc']
    _ ≤ _ := add_le_add hgoodset le_rfl

/- A natural number `T` with `c log T > 0` for some real `c` is at least `2`. -/
private theorem two_le_of_mul_log_pos {c : ℝ} {T : ℕ} (h : 0 < c * log T) : 2 ≤ T := by
  by_contra hT
  push Not at hT
  interval_cases T <;> simp at h

/- For `T ≥ 2`, `A ≥ 1`, `D, Δ > 0` and `X = 2 A T D Δ² log T > 0`:
`T · 2 (⌊log₂ (T - 1)⌋ + 1) exp (-log X) ≤ 3 / (D Δ²)`. -/
private theorem mul_log_two_exp_le {A T : ℕ} {D Δ : ℝ} (hT2 : 2 ≤ T) (hA : (1 : ℝ) ≤ A)
    (hD : 0 < D) (hΔ : 0 < Δ) :
    (T : ℝ) * (2 * (((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1) *
        exp (-log (2 * A * T * D * Δ ^ 2 * log T))) ≤ 3 / (D * Δ ^ 2) := by
  have hT2' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 < log T := log_pos (by linarith)
  have hX : 0 < 2 * A * T * D * Δ ^ 2 * log T := by positivity
  have hlog2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hlog2' : 0 < log 2 := log_pos (by norm_num)
  have hnatlog : (((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1) * log 2 ≤ 2 * log T := by
    have h1 : ((Nat.log 2 (T - 1) : ℕ) : ℝ) ≤ log T / log 2 := by
      refine (Nat.cast_le.2 (Nat.log_mono_right (Nat.sub_le T 1))).trans ?_
      exact_mod_cast Real.natLog_le_logb T 2
    rw [le_div_iff₀ hlog2'] at h1
    have h2 : log 2 ≤ log T := log_le_log (by norm_num) hT2'
    linarith
  have h3 : ((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1 ≤ 3 * log T := by
    have hN0 : (0 : ℝ) ≤ ((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1 := by positivity
    nlinarith
  rw [exp_neg, exp_log hX]
  rw [show (T : ℝ) * (2 * (((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1) *
      (2 * A * T * D * Δ ^ 2 * log T)⁻¹) =
      (((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1) / (A * D * Δ ^ 2 * log T) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hDΔ : 0 < D * Δ ^ 2 := by positivity
  calc (((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1) * (D * Δ ^ 2) ≤ 3 * log T * (D * Δ ^ 2) :=
        mul_le_mul_of_nonneg_right h3 hDΔ.le
    _ ≤ 3 * (A * D * Δ ^ 2 * log T) := by
        have : 0 ≤ D * Δ ^ 2 * log T := by positivity
        nlinarith

/- The arithmetic of eq. (4.35) of the source: for `0 < Δ ≤ g ≤ D Δ`, `g ≤ 1`, `D ≥ 1`, `L ≥ 1`,
`K₁ ≤ 16 L / g² + 1`, `K₂ ≤ 48 D L / g² + 1` and `R ≤ 3 / (D Δ²)`:
`K₁ + K₂ + R ≤ 81 D L / g²`. -/
private theorem add_add_le_eightyOne {K₁ K₂ R g Δ D L : ℝ} (hΔ : 0 < Δ) (hgΔ : Δ ≤ g)
    (hgD : g ≤ D * Δ) (hg1 : g ≤ 1) (hD : 1 ≤ D) (hL : 1 ≤ L) (hK₁ : K₁ ≤ 16 * L / g ^ 2 + 1)
    (hK₂ : K₂ ≤ 48 * D * L / g ^ 2 + 1) (hR : R ≤ 3 / (D * Δ ^ 2)) :
    K₁ + K₂ + R ≤ 81 * D * L / g ^ 2 := by
  have hg0 : 0 < g := hΔ.trans_le hgΔ
  have hD0 : 0 < D := by linarith
  have hgDΔ : 1 / (D * Δ ^ 2) ≤ D / g ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hg2 : 1 ≤ D / g ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have e5 : 1 / g ^ 2 ≤ D / g ^ 2 := by gcongr
  have e1 : 3 / (D * Δ ^ 2) = 3 * (1 / (D * Δ ^ 2)) := by ring
  have e2 : 16 * L / g ^ 2 = 16 * L * (1 / g ^ 2) := by ring
  have e3 : 48 * D * L / g ^ 2 = 48 * L * (D / g ^ 2) := by ring
  have e4 : 81 * D * L / g ^ 2 = 81 * L * (D / g ^ 2) := by ring
  rw [e1] at hR
  rw [e2] at hK₁
  rw [e3] at hK₂
  rw [e4]
  nlinarith

/- Let `ν` be a stochastic `A`-armed bandit, `A ≥ 1`, whose rewards lie in `[0, 1]` almost surely,
let `M ≥ 1`, and let `a ≠ a₀` be arms whose gap `g = μ_{a₀} - μ_a` satisfies `Δ ≤ g ≤ D Δ` for some
`Δ > 0` and `D`. Let `T` satisfy `2 A T D Δ² log T ≥ e`, and let `L = log (2 A T D Δ² log T)`.
Then, under the canonical bandit model of the algorithm with the weights
`V̄_{a,m} = (16 L / Δ) m / M` and the learning rates `η(n) = 1 / (1 + n)`, the arm `a` is chosen at
most `81 D L / g²` times in expectation over the first `T` trials (eq. (4.35) of the source). -/
theorem integral_pullCount_le [NeZero A] [NeZero M] (ν : StochasticBandit A)
    (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1) {a₀ a : Fin A} (ha : a ≠ a₀) {Δ D L : ℝ}
    (hΔ : 0 < Δ) (hgΔ : Δ ≤ ν.mean a₀ - ν.mean a) (hgD : ν.mean a₀ - ν.mean a ≤ D * Δ)
    {T : ℕ} (hT : exp 1 ≤ 2 * A * T * D * Δ ^ 2 * log T)
    (hL : L = log (2 * A * T * D * Δ ^ 2 * log T)) :
    ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν
        (policy (M := M) (fun n ↦ 1 / (1 + n)) fun _ m ↦ 16 * L / Δ * (m + 1) / M) T ≤
      81 * D * L / (ν.mean a₀ - ν.mean a) ^ 2 := by
  set g := ν.mean a₀ - ν.mean a with hg_def
  set P := policy (A := A) (M := M) (fun n ↦ 1 / (1 + (n : ℝ)))
    fun _ m ↦ 16 * L / Δ * (m + 1) / M with hP
  have hX : 0 < 2 * A * T * D * Δ ^ 2 * log T := (exp_pos 1).trans_le hT
  have hL1 : 1 ≤ L := hL ▸ (le_log_iff_exp_le hX).2 hT
  have hT2 : 2 ≤ T := two_le_of_mul_log_pos hX
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne A)
  have hD1 : 1 ≤ D := one_le_of_le_mul_right₀ hΔ (hgΔ.trans hgD)
  have hμ₀ := mean_mem_Icc ν hν a₀
  have hμa := mean_mem_Icc ν hν a
  have hg1 : g ≤ 1 := by linarith [hμ₀.2, hμa.1]
  set K₁ := ⌈16 * L / g ^ 2⌉₊ with hK₁
  set K₂ := ⌈48 * D * L / g ^ 2⌉₊ with hK₂
  set G := goodEvent ν a₀ a L (T - 1) with hG
  have hsum : ∫⁻ h, (pullCount a h : ℝ≥0∞) ∂canonicalLaw ν P T ≤
      K₁ + K₂ + T * UCB.stackLaw ν Gᶜ := by
    rw [lintegral_pullCount]
    have hcanon : ∀ t : Fin T, canonicalLaw ν P T {h | (h t).1 = a} =
        rewardStackLaw ν P T {p | (p.2 t).1 = a} := by
      intro t
      have hS : MeasurableSet {h : History A T | (h t).1 = a} :=
        measurable_fst.comp (measurable_pi_apply t) (measurableSet_singleton a)
      rw [← map_snd_rewardStackLaw ν P T, Measure.map_apply measurable_snd hS]
      rfl
    simp_rw [hcanon]
    refine (Finset.sum_le_sum fun t _ ↦
      rewardStackLaw_action_le (M := M) ν hν ha hΔ hgΔ hgD hD1 hL1 t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    gcongr
    · exact sum_rewardStackLaw_pullCount_take_lt_le ν P a₀ K₁
    · exact sum_rewardStackLaw_pullCount_take_lt_le ν P a K₂
  have hGc := stackLaw_goodEvent_compl_le ν hν a₀ a (by linarith : 0 < L) (T - 1)
  have hint : ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν P T =
      (∫⁻ h, (pullCount a h : ℝ≥0∞) ∂canonicalLaw ν P T).toReal := by
    simpa using integral_toReal (μ := canonicalLaw ν P T) (f := fun h ↦ (pullCount a h : ℝ≥0∞))
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount a)).aemeasurable
      (ae_of_all _ fun h ↦ ENNReal.natCast_lt_top _)
  have hreal : ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν P T ≤
      K₁ + K₂ + T * (2 * (((Nat.log 2 (T - 1) : ℕ) : ℝ) + 1) * exp (-L)) := by
    rw [hint]
    refine (ENNReal.toReal_mono (by finiteness) hsum).trans ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hGc
  have hD0 : 0 < D := by linarith
  refine hreal.trans (add_add_le_eightyOne hΔ hgΔ hgD hg1 hD1 hL1
    (Nat.ceil_lt_add_one (by positivity)).le (Nat.ceil_lt_add_one (by positivity)).le ?_)
  rw [hL]
  exact mul_log_two_exp_le hT2 hA hD0 hΔ

/-! ### The regret bound -/

/- The bound `18 √(D (2 + log₂ D)) √(A T log (A T))` as one square root, for `D ≥ 1`. -/
private theorem sqrt_bound_eq {A T : ℕ} {D : ℝ} (hD1 : 1 ≤ D) :
    √(324 * (D * (2 + logb 2 D)) * (A * T * log (A * T))) =
      18 * √(D * (2 + logb 2 D)) * √(A * T * log (A * T)) := by
  have hDl : 0 ≤ D * (2 + logb 2 D) :=
    mul_nonneg (by linarith) (by linarith [logb_nonneg (b := 2) (by norm_num) hD1])
  rw [show (324 : ℝ) * (D * (2 + logb 2 D)) * (A * T * log (A * T)) =
      18 ^ 2 * ((D * (2 + logb 2 D)) * (A * T * log (A * T))) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul hDl]
  ring

/- For `D ≥ 1`, `√(648 D A T log (A T)) ≤ 18 √(D (2 + log₂ D)) √(A T log (A T))`. -/
private theorem sqrt_le_sqrt_bound {A T : ℕ} {D : ℝ} (hD1 : 1 ≤ D) :
    √(648 * D * (A * T * log (A * T))) ≤ 18 * √(D * (2 + logb 2 D)) * √(A * T * log (A * T)) := by
  have hB : 0 ≤ (A : ℝ) * T * log (A * T) := by
    have h : 0 ≤ log (A * T : ℝ) := by exact_mod_cast log_natCast_nonneg (A * T)
    positivity
  have hlogb : 0 ≤ logb 2 D := logb_nonneg (by norm_num) hD1
  rw [← sqrt_bound_eq hD1]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 324 * (D * (2 + logb 2 D)) * (A * T * log (A * T)) =
      648 * D * (A * T * log (A * T)) + 324 * (D * logb 2 D * (A * T * log (A * T))) := by
    ring
  have h2 : 0 ≤ D * logb 2 D * (A * T * log (A * T)) :=
    mul_nonneg (mul_nonneg (by linarith) hlogb) hB
  linarith

/- The bound of `regret_le` from the explicit bound: for `A ≥ 1`, `D ≥ 1`, `0 < Δ ≤ 1` and
`X = 2 A T D Δ² log T ≥ e`, a real number `R ≤ √(324 A T D log X)` satisfies
`R ≤ 18 √(D (2 + log₂ D)) √(A T log (A T))`. -/
private theorem le_sqrt_bound_of_le_sqrt {A T : ℕ} {D Δ R : ℝ} (hA : (1 : ℝ) ≤ A) (hD1 : 1 ≤ D)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hX : exp 1 ≤ 2 * A * T * D * Δ ^ 2 * log T)
    (hR : R ≤ √(324 * A * T * D * log (2 * A * T * D * Δ ^ 2 * log T))) :
    R ≤ 18 * √(D * (2 + logb 2 D)) * √(A * T * log (A * T)) := by
  have hX0 : 0 < 2 * A * T * D * Δ ^ 2 * log T := (exp_pos 1).trans_le hX
  have hT2 : 2 ≤ T := two_le_of_mul_log_pos hX0
  have hT2' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 < log T := log_pos (by linarith)
  have hD0 : 0 < D := by linarith
  have hAT : (2 : ℝ) ≤ A * T := by nlinarith
  have hlogAT : log 2 ≤ log (A * T) := log_le_log (by norm_num) hAT
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogb : 0 ≤ logb 2 D := logb_nonneg (by norm_num) hD1
  have hLle : log (2 * A * T * D * Δ ^ 2 * log T) ≤ (2 + logb 2 D) * log (A * T) := by
    have h1 : log (2 * A * T * D * Δ ^ 2 * log T) ≤ log (2 * A * T * D * log T) := by
      refine log_le_log hX0 ?_
      have : Δ ^ 2 ≤ 1 := by nlinarith
      have h0 : 0 ≤ 2 * (A : ℝ) * T * D * log T := by positivity
      nlinarith
    have h2 : log (2 * A * T * D * log T) =
        log 2 + log A + log T + log D + log (log T) := by
      rw [log_mul (by positivity) hlogT.ne', log_mul (by positivity) hD0.ne',
        log_mul (by positivity) hT0.ne', log_mul (by norm_num) (by positivity)]
    have h3 : log (log T) ≤ log T - 1 := log_le_sub_one_of_pos hlogT
    have h4 : log (A * T) = log A + log T := log_mul (by positivity) hT0.ne'
    have h5 : 0 ≤ log A := log_nonneg hA
    have h6 : log D = logb 2 D * log 2 := by
      rw [logb, div_mul_cancel₀ _ hlog2.ne']
    have h7 : logb 2 D * log 2 ≤ logb 2 D * log (A * T) :=
      mul_le_mul_of_nonneg_left hlogAT hlogb
    have hlog2' : log 2 < 1 := lt_trans log_two_lt_d9 (by norm_num)
    nlinarith
  calc R ≤ √(324 * A * T * D * log (2 * A * T * D * Δ ^ 2 * log T)) := hR
    _ ≤ √(324 * (D * (2 + logb 2 D)) * (A * T * log (A * T))) := by
        refine Real.sqrt_le_sqrt ?_
        have h0 : 0 ≤ 324 * (A : ℝ) * T * D := by positivity
        nlinarith
    _ = 18 * √(D * (2 + logb 2 D)) * √(A * T * log (A * T)) := sqrt_bound_eq hD1

/- The bound of `regret_le` when `X = 2 A T D Δ² log T < e`: for `A ≥ 2` and `D ≥ 1`, a real
number `R` with `R ≤ T` and `R ≤ T D Δ` satisfies `R ≤ 18 √(D (2 + log₂ D)) √(A T log (A T))`. -/
private theorem le_sqrt_bound_of_lt_exp_one {A T : ℕ} {D Δ R : ℝ} (hA2 : (2 : ℝ) ≤ A)
    (hD1 : 1 ≤ D) (hX : 2 * A * T * D * Δ ^ 2 * log T < exp 1) (hR1 : R ≤ T)
    (hRD : R ≤ T * (D * Δ)) :
    R ≤ 18 * √(D * (2 + logb 2 D)) * √(A * T * log (A * T)) := by
  have hD0 : 0 < D := by linarith
  have hlog2' : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  refine le_trans ?_ (sqrt_le_sqrt_bound (A := A) (T := T) hD1)
  rcases Nat.lt_or_ge T 2 with hT2 | hT2
  · interval_cases T
    · refine hR1.trans ?_
      rw [Nat.cast_zero]
      exact Real.sqrt_nonneg _
    · refine hR1.trans (Real.le_sqrt_of_sq_le ?_)
      have hlA : (0.69 : ℝ) ≤ log A := hlog2'.le.trans (log_le_log (by norm_num) hA2)
      have h1 : (2 : ℝ) * 0.69 ≤ A * log A := mul_le_mul hA2 hlA (by norm_num) (by linarith)
      have h2 : (1 : ℝ) * (2 * 0.69) ≤ D * (A * log A) :=
        mul_le_mul hD1 h1 (by norm_num) (by linarith)
      simp only [Nat.cast_one, mul_one, one_pow]
      nlinarith
  · have hT2' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    have hT0 : (0 : ℝ) < T := by linarith
    have hlogT : 0 < log T := log_pos (by linarith)
    have hAT : (2 : ℝ) ≤ A * T := by nlinarith
    have hlT : (0.69 : ℝ) ≤ log T := hlog2'.le.trans (log_le_log (by norm_num) hT2')
    have hlAT : (0.69 : ℝ) ≤ log (A * T) := hlog2'.le.trans (log_le_log (by norm_num) hAT)
    have he3 : 2 * A * T * D * Δ ^ 2 * log T < 3 := hX.trans (lt_trans exp_one_lt_d9 (by norm_num))
    have hll : (0.69 : ℝ) * 0.69 ≤ log T * log (A * T) :=
      mul_le_mul hlT hlAT (by norm_num) (by linarith)
    have hA1 : (1 : ℝ) ≤ A ^ 2 := by nlinarith
    have h3 : (3 : ℝ) ≤ 1296 * (A ^ 2 * (log T * log (A * T))) := by
      have h4 : (1 : ℝ) * (0.69 * 0.69) ≤ A ^ 2 * (log T * log (A * T)) :=
        mul_le_mul hA1 hll (by norm_num) (by linarith)
      linarith
    have hsq : (T * (D * Δ)) ^ 2 ≤ 648 * D * (A * T * log (A * T)) := by
      have hpos : 0 < 2 * A * log T := by positivity
      refine le_of_mul_le_mul_left ?_ hpos
      have e1 : 2 * A * log T * (T * (D * Δ)) ^ 2 = (T * D) * (2 * A * T * D * Δ ^ 2 * log T) := by
        ring
      have e2 : 2 * A * log T * (648 * D * (A * T * log (A * T))) =
          (T * D) * (1296 * (A ^ 2 * (log T * log (A * T)))) := by
        ring
      rw [e1, e2]
      have hTD : 0 ≤ T * D := by positivity
      calc (T * D) * (2 * A * T * D * Δ ^ 2 * log T) ≤ (T * D) * 3 :=
            mul_le_mul_of_nonneg_left he3.le hTD
        _ ≤ (T * D) * (1296 * (A ^ 2 * (log T * log (A * T)))) :=
            mul_le_mul_of_nonneg_left h3 hTD
    exact hRD.trans (Real.le_sqrt_of_sq_le hsq)

/-- **Regret bound for sparse-sampling corticostriatal learning.** Let `ν` be a stochastic
`A`-armed bandit (`StochasticBandit`), `A ≥ 1`, whose rewards lie in `[0, 1]` almost surely under
every reward law, with means `μ_a` (`StochasticBandit.mean`). Let `a₀` be an arm and `Δ > 0` and `D`
real numbers such that every other arm `a` has gap `Δ_a = μ_{a₀} - μ_a` with `Δ ≤ Δ_a ≤ D Δ`. Let
`M ≥ 1` and `T` be natural numbers, and set `L = log (2 A T D Δ² log T)` and `c = 16 L / Δ`, where
`log` is the real logarithm (`log x = log |x|` for `x ≠ 0`, and `log 0 = 0`). Consider the algorithm
with `M` weights per arm, initialised at `V̄_{a,m} = c m / M` for `m = 1, …, M`, and learning rates
`η(n) = 1 / (1 + n)`: at each trial, each arm samples one of its weights uniformly at random,
independently of the other arms; the arm with the largest sample is chosen, the least such arm on
ties; and each weight `v` of the chosen arm becomes `v + η(N) (r - v)`, where `r` is the reward and
`N` the number of trials so far in which the arm was chosen, this one included (`policy`). Then its
regret (`regret`) after `T` trials satisfies `R_T ≤ √(324 A T D L)` if `2 A T D Δ² log T ≥ e`, and
`R_T ≤ 18 √(D (2 + log₂ D)) √(A T log (A T))`, where `log₂ D = log D / log 2` and `√` is the real
square root (`√x = 0` for `x < 0`).

The source's statement is corrected here. Its Theorem 2 (p. 17) reads: "Let K = 1, and for all
a ∈ [A] and m ∈ [M], V̄_{a,m}^{alm/bg} = Cm/M, where C = 16 log(2ATDΔ_2² log T)/Δ_2. Additionally,
let η_(t) = 1/(1+t) for all t ∈ [T]. Under these conditions, the regret of this algorithm is
bounded by √(324ATD log(2ATDΔ_2² log T))." It is preceded by "Without loss of generality, let
action 1 denote the optimal action. Define Δ_i = μ_1 − μ_i and D = Δ_1/Δ_2." (p. 17), so that
`Δ_1 = 0`; `D` is read here as the ratio of the largest gap to the smallest gap `Δ_2`, which is what
the proof uses ((4.33)–(4.34)). The source states no condition on `T`, but its explicit bound needs
one, and the condition `2 A T D Δ² log T > 1`, which makes the logarithms positive, does not
suffice: for `A = 2` Bernoulli arms with means `1` (the first arm) and `1 - Δ`, `D = 1`, `T = 2`,
`2 A T D Δ² log T = e^(10⁻⁶)` and `M = 50`, the expected regret is about `0.35`, while
`√(324 A T D L) = 0.036`. The step (4.35) of the proof needs `L` bounded below, and the explicit
bound is stated here under `2 A T D Δ² log T ≥ e`, which gives `L ≥ 1`. With it the constants `81`
of (4.35) and `324` of the theorem hold, the proof taking `48 D L / Δ_a²` instead of `64 D L / Δ_a²`
as the number of trials after which arm `a` is no longer sampled above `μ_{a₀} - Δ_a / 2`.

The second bound has the form `C √(A T log (A T))` of the source's Theorem 1 (p. 6), "the regret
of the algorithm after T trials in a static A-AFC task is at most C√(AT log(AT)), where C is a
constant", with a constant that depends only on `D`, and it holds for every `T`: when
`2 A T D Δ² log T < e`, the regret is below it, being `0` with a single arm and otherwise at most
`T` and at most `T D Δ`. The source's model is an `A`-armed Bernoulli bandit, a special case of
rewards in `[0, 1]`, and it takes `Δ = Δ_2` and `D = Δ_max / Δ_2`; any `Δ` and `D` with
`Δ ≤ Δ_a ≤ D Δ` will do. The source's algorithm averages `K` sampled weights per arm; the theorem
takes `K = 1`, the case of its Theorem 2.

In Lean, the arms are `Fin A`, the weight `m : Fin M` stands for the source's `m + 1`, and the
regret is `regret ν P T` under the canonical bandit model, the expected pseudo-regret
`T μ_{a₀} - 𝔼[∑_{t ≤ T} X_t]`; `log` is `Real.log`, `log₂` is `Real.logb 2` and `√` is
`Real.sqrt`. -/
theorem regret_le [NeZero A] [NeZero M] (ν : StochasticBandit A)
    (hν : ∀ a, ∀ᵐ x ∂ν.law a, x ∈ Set.Icc (0 : ℝ) 1) (a₀ : Fin A) {Δ D : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ a, a ≠ a₀ → Δ ≤ ν.mean a₀ - ν.mean a)
    (hD : ∀ a, a ≠ a₀ → ν.mean a₀ - ν.mean a ≤ D * Δ) (T : ℕ) :
    let L := log (2 * A * T * D * Δ ^ 2 * log T)
    let P := policy (M := M) (fun n ↦ 1 / (1 + n)) fun _ m ↦ 16 * L / Δ * (m + 1) / M
    (exp 1 ≤ 2 * A * T * D * Δ ^ 2 * log T → regret ν P T ≤ √(324 * A * T * D * L)) ∧
      regret ν P T ≤ 18 * √(D * (2 + logb 2 D)) * √(A * T * log (A * T)) := by
  intro L P
  set X := 2 * A * T * D * Δ ^ 2 * log T
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne A)
  have hmax : ν.maxMean = ν.mean a₀ := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (ν.mean_le_maxMean a₀)
    by_cases ha : a = a₀
    · rw [ha]
    · linarith [hgap a ha]
  have hfin := hasFiniteMeans_of_mem_Icc ν hν
  set E : Fin A → ℝ := fun a ↦ ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν P T with hE
  have hreg : regret ν P T = ∑ a, (ν.mean a₀ - ν.mean a) * E a := by
    rw [regret_eq_sum_sub_mul_integral_pullCount ν P hfin T, hmax]
  have hsumE : ∑ a, E a = T := UCB.sum_integral_pullCount (canonicalLaw ν P T)
  have hE0 : ∀ a, 0 ≤ E a := fun a ↦ integral_nonneg fun h ↦ Nat.cast_nonneg _
  -- the explicit bound, under `2 A T D Δ² log T ≥ e`, by the Cauchy–Schwarz inequality
  have hmain : exp 1 ≤ X → regret ν P T ≤ √(324 * A * T * D * L) := by
    intro hT
    have hX : 0 < X := (exp_pos 1).trans_le hT
    have hL1 : 1 ≤ L := (le_log_iff_exp_le hX).2 hT
    have hD0 : 0 < D :=
      pos_of_mul_pos_left (b := 2 * A * T * Δ ^ 2 * log T) (hX.trans_eq (by ring)) (by positivity)
    have hper : ∀ a, ((ν.mean a₀ - ν.mean a) * E a) ^ 2 ≤ 81 * D * L * E a := by
      intro a
      by_cases ha : a = a₀
      · rw [ha, sub_self, zero_mul, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (hE0 a₀)
      · have h := (le_div_iff₀ (pow_pos (hΔ.trans_le (hgap a ha)) 2)).1
          (integral_pullCount_le (M := M) ν hν ha hΔ (hgap a ha) (hD a ha) hT rfl)
        calc _ = E a * (ν.mean a₀ - ν.mean a) ^ 2 * E a := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h (hE0 a)
    rw [hreg]
    refine Real.le_sqrt_of_sq_le ?_
    calc (∑ a, (ν.mean a₀ - ν.mean a) * E a) ^ 2
        ≤ A * ∑ a, ((ν.mean a₀ - ν.mean a) * E a) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := univ)
            (f := fun a ↦ (ν.mean a₀ - ν.mean a) * E a)
      _ ≤ A * ∑ a, 81 * D * L * E a := by
          gcongr with a
          exact hper a
      _ = 81 * A * T * D * L := by
          rw [← Finset.mul_sum, hsumE]
          ring
      _ ≤ 324 * A * T * D * L := by
          gcongr
          norm_num
  refine ⟨hmain, ?_⟩
  -- the bound `18 √(D (2 + log₂ D)) √(A T log (A T))`, for every `T`
  by_cases hex : ∃ a, a ≠ a₀
  · obtain ⟨a, ha⟩ := hex
    have hD1 : 1 ≤ D := one_le_of_le_mul_right₀ hΔ ((hgap a ha).trans (hD a ha))
    have hμ₀ := mean_mem_Icc ν hν a₀
    have hΔ1 : Δ ≤ 1 := by linarith [hgap a ha, hμ₀.2, (mean_mem_Icc ν hν a).1]
    have hA2 : (2 : ℝ) ≤ A := by
      have h := Fintype.one_lt_card_iff.mpr ⟨a, a₀, ha⟩
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    by_cases hT : exp 1 ≤ X
    · exact le_sqrt_bound_of_le_sqrt hA hD1 hΔ hΔ1 hT (hmain hT)
    · -- the gaps are at most `1` and at most `D Δ`, so `R_T ≤ T` and `R_T ≤ T D Δ`
      have hgap1 : ∀ b, ν.mean a₀ - ν.mean b ≤ 1 := fun b ↦ by
        linarith [(mean_mem_Icc ν hν b).1, hμ₀.2]
      have hgapD : ∀ b, ν.mean a₀ - ν.mean b ≤ D * Δ := fun b ↦ by
        by_cases hb : b = a₀
        · rw [hb, sub_self]
          exact mul_nonneg (by linarith) hΔ.le
        · exact hD b hb
      have hR1 : regret ν P T ≤ T := by
        rw [hreg, ← hsumE]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        simpa using mul_le_mul_of_nonneg_right (hgap1 b) (hE0 b)
      have hRD : regret ν P T ≤ T * (D * Δ) := by
        rw [hreg, ← hsumE, Finset.sum_mul]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [mul_comm (E b)]
        exact mul_le_mul_of_nonneg_right (hgapD b) (hE0 b)
      exact le_sqrt_bound_of_lt_exp_one hA2 hD1 (not_le.mp hT) hR1 hRD
  · push Not at hex
    have hzero : regret ν P T = 0 := by
      rw [hreg]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hex a]
      simp
    rw [hzero]
    positivity

end Domains.Biology.Neuroscience.CorticostriatalBandit
