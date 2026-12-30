/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.HoeffdingBounded

/-!
# Sparse sampling

Sparse sampling estimates the action values at one state from a tree of sampled next states: at
depth `h + 1` every action is tried `m` times from the root, and every sampled state is the root of
an independent tree of depth `h`. A tree of depth `h + 1` is an element of
`SampleTree S A m (h + 1)`, a function from actions and sample indices to a sampled state and its
subtree; `treeMass` is its probability from a given root, and `sparseValue` and `sparseQ` are the
estimates it gives.

## Main results

* `sparseSampling_error`: the estimates at depth `h + 1` are within `ε γ (1 - γ^(h+1)) / (1 - γ)`
  of the `h + 1`-step action values, and within that plus `γ^(h+1) B` of the optimal value, except
  on a set of trees of probability at most
  `|A| · 2 exp (-2 m ε² / B²) · ∑_{j ≤ h} (|A| m)^j`; no bound depends on the number of states.
* `sparseSampling_replanning`: the stochastic policy that samples a tree and takes a maximizing
  action at every step loses at most
  `(2 (ε γ (1 - γ^(h+1)) / (1 - γ) + γ^(h+1) B) + δ B) / (1 - γ)`.

## Implementation notes

Trees are finite, so probabilities are finite sums. The deviation of a sample mean is bounded by
Hoeffding's inequality `MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le`
under the product law of `m` draws, and the errors of the subtrees by induction on the depth.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

universe u v

-- Sample trees: empty at depth `0`; at depth `h + 1`, a state and a tree of depth `h` for every
-- action and sample index.
@[reducible, nolint docBlame] def SampleTree (S : Type u) (A : Type v) (m : ℕ) : ℕ → Type (max u v)
  | 0 => PUnit
  | h + 1 => A → Fin m → S × SampleTree S A m h

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [DecidableEq A] {m : ℕ}

-- Sample trees of a given depth form a finite type.
@[nolint docBlame]
instance SampleTree.instFintype : ∀ h, Fintype (SampleTree S A m h)
  | 0 => inferInstanceAs (Fintype PUnit)
  | h + 1 =>
    letI := SampleTree.instFintype h
    inferInstanceAs (Fintype (A → Fin m → S × SampleTree S A m h))

-- The probability of a sample tree from the root `s`.
@[nolint docBlame]
noncomputable def treeMass (M : MDP S A ℝ) : (h : ℕ) → S → SampleTree S A m h → ℝ
  | 0, _, _ => 1
  | h + 1, s, ω => ∏ a, ∏ i, M.prob s a (ω a i).1 * treeMass M h (ω a i).1 (ω a i).2

variable [Nonempty A]

-- The value estimate of a sample tree of depth `h` at the root `s`.
@[nolint docBlame]
noncomputable def sparseValue (M : MDP S A ℝ) (γ : ℝ) : (h : ℕ) → S → SampleTree S A m h → ℝ
  | 0, _, _ => 0
  | h + 1, s, ω => univ.sup' univ_nonempty fun a =>
      M.reward s a + γ * ((1 / m : ℝ) * ∑ i, sparseValue M γ h (ω a i).1 (ω a i).2)

-- The action-value estimate of a sample tree of depth `h + 1` at the root `s`.
@[nolint docBlame]
noncomputable def sparseQ (M : MDP S A ℝ) (γ : ℝ) (h : ℕ) (s : S)
    (ω : SampleTree S A m (h + 1)) (a : A) : ℝ :=
  M.reward s a + γ * ((1 / m : ℝ) * ∑ i, sparseValue M γ h (ω a i).1 (ω a i).2)

-- The policy that samples a tree of depth `h + 1` and takes the action `sel s ω`.
@[nolint docBlame]
noncomputable def replanningPolicy (M : MDP S A ℝ) {h : ℕ} (sel : S → SampleTree S A m (h + 1) → A)
    (s : S) (a : A) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => sel s ω = a), treeMass M (h + 1) s ω

/-! ### Probabilities of sample trees -/

section Mass

omit [Fintype S] [Fintype A] in
-- With weights summing to `1` in every coordinate, the marginal of one coordinate.
private theorem sum_prod_mul_eq {κ X : Type*} [Fintype κ] [DecidableEq κ] [Fintype X]
    (f : κ → X → ℝ) (hf : ∀ k, ∑ x, f k x = 1) (k₀ : κ) (g : X → ℝ) :
    ∑ ω : κ → X, (∏ k, f k (ω k)) * g (ω k₀) = ∑ x, f k₀ x * g x := by
  let F : κ → X → ℝ := fun k x => f k x * if k = k₀ then g x else 1
  have h1 : ∀ ω : κ → X, ∏ k, F k (ω k) = (∏ k, f k (ω k)) * g (ω k₀) := fun ω => by
    simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
  have h2 : ∏ k, ∑ x, F k x = ∑ x, f k₀ x * g x := by
    rw [Fintype.prod_eq_single k₀ fun k hk => by simp [F, hk, hf k]]
    simp [F]
  rw [← h2, Fintype.prod_sum]
  exact (sum_congr rfl fun ω _ => h1 ω).symm

variable {M : MDP S A ℝ}

omit [DecidableEq A] [Nonempty A] in
-- Probabilities of trees are nonnegative.
private theorem treeMass_nonneg (hM : M.Stochastic) :
    ∀ h s (ω : SampleTree S A m h), 0 ≤ treeMass M h s ω
  | 0, _, _ => zero_le_one
  | h + 1, _, _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
      mul_nonneg (hM.1 _ _ _) (treeMass_nonneg hM h _ _)

omit [Nonempty A] in
-- The probabilities of the trees from a root sum to `1`.
private theorem sum_treeMass (hM : M.Stochastic) :
    ∀ h s, ∑ ω : SampleTree S A m h, treeMass M h s ω = 1
  | 0, _ => by simp [treeMass]
  | h + 1, s => by
    change ∑ ω : A → Fin m → S × SampleTree S A m h,
      ∏ a, ∏ i, M.prob s a (ω a i).1 * treeMass M h (ω a i).1 (ω a i).2 = 1
    rw [← Fintype.prod_sum (fun a (w : Fin m → S × SampleTree S A m h) =>
      ∏ i, M.prob s a (w i).1 * treeMass M h (w i).1 (w i).2)]
    refine prod_eq_one fun a _ => ?_
    rw [← Fintype.prod_sum (fun (_ : Fin m) (x : S × SampleTree S A m h) =>
      M.prob s a x.1 * treeMass M h x.1 x.2)]
    refine prod_eq_one fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, sum_treeMass hM h, mul_one]
    exact hM.2 s a

omit [Nonempty A] in
-- The law of the samples of one action at the root.
private theorem sum_treeMass_mul_row (hM : M.Stochastic) (h : ℕ) (s : S) (a₀ : A)
    (g : (Fin m → S × SampleTree S A m h) → ℝ) :
    ∑ ω : SampleTree S A m (h + 1), treeMass M (h + 1) s ω * g (ω a₀) =
      ∑ w : Fin m → S × SampleTree S A m h,
        (∏ i, M.prob s a₀ (w i).1 * treeMass M h (w i).1 (w i).2) * g w := by
  refine sum_prod_mul_eq (fun a (w : Fin m → S × SampleTree S A m h) =>
    ∏ i, M.prob s a (w i).1 * treeMass M h (w i).1 (w i).2) (fun a => ?_) a₀ g
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : S × SampleTree S A m h) =>
    M.prob s a x.1 * treeMass M h x.1 x.2)]
  refine prod_eq_one fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, sum_treeMass hM h, mul_one]
  exact hM.2 s a

omit [Nonempty A] in
-- The law of one sampled state and its subtree.
private theorem sum_treeMass_mul_child (hM : M.Stochastic) (h : ℕ) (s : S) (a₀ : A) (i₀ : Fin m)
    (g : S × SampleTree S A m h → ℝ) :
    ∑ ω : SampleTree S A m (h + 1), treeMass M (h + 1) s ω * g (ω a₀ i₀) =
      ∑ y, M.prob s a₀ y * ∑ t, treeMass M h y t * g (y, t) := by
  rw [sum_treeMass_mul_row hM h s a₀ (fun w => g (w i₀)),
    sum_prod_mul_eq (fun _ (x : S × SampleTree S A m h) => M.prob s a₀ x.1 * treeMass M h x.1 x.2)
      (fun _ => by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, sum_treeMass hM h, mul_one]
        exact hM.2 s a₀) i₀ g,
    Fintype.sum_prod_type]
  simp only [mul_sum, mul_assoc]

end Mass

/-! ### Hoeffding's inequality for a finite law -/

section Hoeffding

omit [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A] in
-- The products of a law over all tuples sum to `1`.
private theorem sum_prod_eq_one {X : Type*} [Fintype X] {q : X → ℝ} (hq1 : ∑ x, q x = 1)
    (m : ℕ) : ∑ w : Fin m → X, ∏ j, q (w j) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin m => q)]
  simp [hq1]

omit [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A] in
-- Hoeffding's inequality for `m` independent draws from a law `q` on a finite set, as a sum.
private theorem sum_prod_le_of_hoeffding {X : Type*} [Fintype X] {q : X → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) {g : X → ℝ} {B : ℝ} (hg : ∀ x x', g x - g x' ≤ B)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ w ∈ univ.filter (fun w : Fin m → X => t ≤ |(1 / m : ℝ) * ∑ j, g (w j) - ∑ x, q x * g x|),
      ∏ j, q (w j) ≤ 2 * Real.exp (-2 * m * t ^ 2 / B ^ 2) := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hle1 : ∑ w ∈ univ.filter (fun w : Fin m → X =>
      t ≤ |(1 / m : ℝ) * ∑ j, g (w j) - ∑ x, q x * g x|), ∏ j, q (w j) ≤ 1 := by
    rw [← sum_prod_eq_one hq1 m]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun w _ _ => prod_nonneg fun j _ => hq0 _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    linarith
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image univ g univ_nonempty
  -- the product law on the tuples
  set ν : MeasureTheory.Measure X := (PMF.ofFintype (fun x => ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hq0 x, hq1, ENNReal.ofReal_one])).toMeasure
  have hν : ∀ x, ν.real {x} = q x := fun x => by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (hq0 x)]
  set ρ := MeasureTheory.Measure.pi fun _ : Fin m => ν
  have hind : ProbabilityTheory.iIndepFun (fun j (w : Fin m → X) => g (w j)) ρ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => g) fun _ =>
      (measurable_of_finite g).aemeasurable
  have hb := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind
    (fun _ => (measurable_of_finite _).aemeasurable) (a := g x₀) (b := g x₀ + B)
    (fun j => Filter.Eventually.of_forall fun w =>
      ⟨hx₀ _ (mem_univ _), by linarith [hg (w j) x₀]⟩) ht
  have hmean : ∀ j, ∫ w, g (w j) ∂ρ = ∑ x, q x * g x := fun j => by
    rw [MeasureTheory.integral_comp_eval (measurable_of_finite g).aestronglyMeasurable,
      MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp only [hν, smul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_sub_cancel_left] at hb
  rw [show (1 / m : ℝ) * (m * ∑ x, q x * g x) = ∑ x, q x * g x by field_simp] at hb
  refine le_trans (le_of_eq ?_) hb
  have hset : {w : Fin m → X | t ≤ |(1 / m : ℝ) * ∑ j, g (w j) - ∑ x, q x * g x|} =
      ↑(univ.filter fun w : Fin m → X => t ≤ |(1 / m : ℝ) * ∑ j, g (w j) - ∑ x, q x * g x|) := by
    ext w
    simp
  rw [hset, ← MeasureTheory.sum_measureReal_singleton]
  refine sum_congr rfl fun w _ => ?_
  rw [← Set.univ_pi_singleton, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi,
    ENNReal.toReal_prod]
  exact prod_congr rfl fun j _ => by rw [← MeasureTheory.measureReal_def, hν]

end Hoeffding

/-! ### Errors of the estimates -/

section Errors

variable {M : MDP S A ℝ} {γ B : ℝ}

omit [Fintype S] [DecidableEq A] in
-- Two maxima over the actions differ by at most the largest difference.
private theorem abs_sup'_sub_sup'_le {u v : A → ℝ} {c : ℝ} (h : ∀ a, |u a - v a| ≤ c) :
    |univ.sup' univ_nonempty u - univ.sup' univ_nonempty v| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun a _ => by linarith [(abs_le.1 (h a)).2, le_sup' v (mem_univ a)]
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun a _ => by linarith [(abs_le.1 (h a)).1, le_sup' u (mem_univ a)]

omit [DecidableEq A] in
-- The value estimate is within `e` of `T V` when every action-value estimate is within `e`.
private theorem abs_sparseValue_sub_le {e : ℝ} (V : S → ℝ) (h : ℕ) (s : S)
    (ω : SampleTree S A m (h + 1)) (he : ∀ a, |sparseQ M γ h s ω a - qValue M γ V s a| ≤ e) :
    |sparseValue M γ (h + 1) s ω - bellman M γ V s| ≤ e :=
  abs_sup'_sub_sup'_le he

omit [DecidableEq A] in
-- The error of an action-value estimate when its sample mean and its subtrees are accurate.
private theorem abs_sparseQ_sub_le (hγ0 : 0 ≤ γ) {e ε : ℝ} (he : 0 ≤ e) (V : S → ℝ) (h : ℕ)
    (s : S) (ω : SampleTree S A m (h + 1)) (a : A)
    (hdev : |(1 / m : ℝ) * ∑ i, V (ω a i).1 - ∑ y, M.prob s a y * V y| ≤ ε)
    (hchild : ∀ i, |sparseValue M γ h (ω a i).1 (ω a i).2 - V (ω a i).1| ≤ e) :
    |sparseQ M γ h s ω a - qValue M γ V s a| ≤ γ * (e + ε) := by
  have hsum : |(1 / m : ℝ) * ∑ i, (sparseValue M γ h (ω a i).1 (ω a i).2 - V (ω a i).1)| ≤ e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / m : ℝ) * |∑ i, (sparseValue M γ h (ω a i).1 (ω a i).2 - V (ω a i).1)|
        ≤ (1 / m : ℝ) * (m * e) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
          simpa using sum_le_sum fun i (_ : i ∈ univ) => hchild i
      _ ≤ e := by
          rcases eq_or_ne m 0 with rfl | hm
          · simpa using he
          · rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast hm), one_mul]
  have e1 : sparseQ M γ h s ω a - qValue M γ V s a =
      γ * ((1 / m : ℝ) * ∑ i, (sparseValue M γ h (ω a i).1 (ω a i).2 - V (ω a i).1) +
        ((1 / m : ℝ) * ∑ i, V (ω a i).1 - ∑ y, M.prob s a y * V y)) := by
    simp only [sparseQ, qValue, sum_sub_distrib]
    ring
  rw [e1, abs_mul, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsum hdev)) hγ0

omit [DecidableEq A] in
-- With rewards in `[0, (1 - γ) B]`, the `h`-step values lie in `[0, B]`.
private theorem iterate_bellman_mem (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) :
    ∀ h y, 0 ≤ (bellman M γ)^[h] 0 y ∧ (bellman M γ)^[h] 0 y ≤ B
  | 0, y => by
    obtain ⟨h0, h1⟩ := hr y (Classical.arbitrary A)
    exact ⟨le_rfl, by simp only [Function.iterate_zero, id, Pi.zero_apply]; nlinarith⟩
  | h + 1, y => by
    have ih := iterate_bellman_mem hM hγ0 hγ1 hr h
    rw [Function.iterate_succ_apply']
    have hq : ∀ a, 0 ≤ qValue M γ ((bellman M γ)^[h] 0) y a ∧
        qValue M γ ((bellman M γ)^[h] 0) y a ≤ B := fun a => by
      have h0 : 0 ≤ ∑ y', M.prob y a y' * (bellman M γ)^[h] 0 y' :=
        sum_nonneg fun y' _ => mul_nonneg (hM.1 _ _ _) (ih y').1
      have h1 : ∑ y', M.prob y a y' * (bellman M γ)^[h] 0 y' ≤ B := by
        calc ∑ y', M.prob y a y' * (bellman M γ)^[h] 0 y' ≤ ∑ y', M.prob y a y' * B :=
              sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (ih y').2 (hM.1 _ _ _)
          _ = B := by rw [← sum_mul, hM.2 y a, one_mul]
      unfold qValue
      constructor <;> nlinarith [hr y a]
    exact ⟨(hq (Classical.arbitrary A)).1.trans (le_sup' _ (mem_univ _)),
      sup'_le _ _ fun a _ => (hq a).2⟩

omit [DecidableEq A] in
-- With rewards in `[0, (1 - γ) B]`, the optimal value lies in `[0, B]`.
private theorem optimalValue_mem (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) (y : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 y ∧ optimalValue M γ hM hγ0 hγ1 y ≤ B := by
  have ht := tendsto_pi_nhds.1 (tendsto_valueIteration hM hγ0 hγ1 0) y
  exact ⟨ge_of_tendsto' ht fun n => (iterate_bellman_mem hM hγ0 hγ1 hr n y).1,
    le_of_tendsto' ht fun n => (iterate_bellman_mem hM hγ0 hγ1 hr n y).2⟩

omit [DecidableEq A] in
-- The `h`-step values are within `γ^h B` of the optimal value.
private theorem abs_iterate_bellman_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) :
    ∀ h y, |(bellman M γ)^[h] 0 y - optimalValue M γ hM hγ0 hγ1 y| ≤ γ ^ h * B
  | 0, y => by
    have := optimalValue_mem hM hγ0 hγ1 hr y
    simp only [Function.iterate_zero, id, Pi.zero_apply, zero_sub, abs_neg, pow_zero, one_mul]
    rw [abs_of_nonneg this.1]
    exact this.2
  | h + 1, y => by
    rw [Function.iterate_succ_apply', ← bellman_optimalValue hM hγ0 hγ1, pow_succ']
    rw [bellman_optimalValue hM hγ0 hγ1]
    calc |bellman M γ ((bellman M γ)^[h] 0) y - optimalValue M γ hM hγ0 hγ1 y|
        = |bellman M γ ((bellman M γ)^[h] 0) y -
            bellman M γ (optimalValue M γ hM hγ0 hγ1) y| := by
          rw [bellman_optimalValue hM hγ0 hγ1]
      _ ≤ γ * (γ ^ h * B) :=
          abs_bellman_sub_le hM hγ0 (abs_iterate_bellman_sub_le hM hγ0 hγ1 hr h) y
      _ = γ * γ ^ h * B := by ring

end Errors

/-! ### The probability of a large error -/

section Induction

variable {M : MDP S A ℝ} {γ B ε : ℝ}

omit [Fintype S] [DecidableEq A] [Nonempty A] in
-- The error bounds satisfy `e (h + 1) = γ (e h + ε)`.
private theorem errBound_succ (hγ1 : γ < 1) (h : ℕ) :
    ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) = γ * (ε * γ * (1 - γ ^ h) / (1 - γ) + ε) := by
  have : 1 - γ ≠ 0 := by linarith
  field_simp
  ring

omit [Fintype S] [DecidableEq A] [Nonempty A] in
-- The error bounds are nonnegative.
private theorem errBound_nonneg (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 ≤ ε) (h : ℕ) :
    0 ≤ ε * γ * (1 - γ ^ h) / (1 - γ) := by
  have : γ ^ h ≤ 1 := pow_le_one₀ hγ0 hγ1.le
  have : 0 < 1 - γ := by linarith
  have : 0 ≤ 1 - γ ^ h := by linarith
  positivity

-- One step of the induction: from the subtrees of depth `h` to the trees of depth `h + 1`.
private theorem mass_bad_succ_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) (hε : 0 ≤ ε) (h : ℕ) {d : ℝ}
    (hd : ∀ y, ∑ t ∈ univ.filter (fun t : SampleTree S A m h => ε * γ * (1 - γ ^ h) / (1 - γ) <
      |sparseValue M γ h y t - (bellman M γ)^[h] 0 y|), treeMass M h y t ≤ d) (s : S) :
    ∑ ω ∈ univ.filter (fun ω : SampleTree S A m (h + 1) => ∃ a,
      ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) <
        |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a|), treeMass M (h + 1) s ω ≤
      Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) + m * d) := by
  classical
  set V := (bellman M γ)^[h] 0
  set e := ε * γ * (1 - γ ^ h) / (1 - γ)
  have he : 0 ≤ e := errBound_nonneg hγ0 hγ1 hε h
  -- the events of a large deviation and of a bad subtree
  let dev : A → SampleTree S A m (h + 1) → Prop := fun a ω =>
    ε ≤ |(1 / m : ℝ) * ∑ i, V (ω a i).1 - ∑ y, M.prob s a y * V y|
  let child : S × SampleTree S A m h → Prop := fun x =>
    e < |sparseValue M γ h x.1 x.2 - V x.1|
  have hpt : ∀ ω : SampleTree S A m (h + 1),
      (if ∃ a, ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) <
        |sparseQ M γ h s ω a - qValue M γ V s a| then treeMass M (h + 1) s ω else 0) ≤
      ∑ a, (treeMass M (h + 1) s ω * (if dev a ω then 1 else 0) +
        ∑ i, treeMass M (h + 1) s ω * (if child (ω a i) then 1 else 0)) := by
    intro ω
    have hm0 := treeMass_nonneg hM (h + 1) s ω
    have hterm : ∀ a, 0 ≤ treeMass M (h + 1) s ω * (if dev a ω then 1 else 0) +
        ∑ i, treeMass M (h + 1) s ω * (if child (ω a i) then 1 else 0) := fun a =>
      add_nonneg (mul_nonneg hm0 (by split_ifs <;> norm_num))
        (sum_nonneg fun i _ => mul_nonneg hm0 (by split_ifs <;> norm_num))
    split_ifs with hbad
    · obtain ⟨a, ha⟩ := hbad
      refine le_trans ?_ (single_le_sum (fun a _ => hterm a) (mem_univ a))
      by_cases hdev : dev a ω
      · simp only [hdev, ite_true, mul_one]
        linarith [sum_nonneg fun i (_ : i ∈ univ) =>
          mul_nonneg hm0 (show (0 : ℝ) ≤ if child (ω a i) then 1 else 0 by
            split_ifs <;> norm_num)]
      by_cases hch : ∃ i, child (ω a i)
      · obtain ⟨i, hi⟩ := hch
        have := single_le_sum (f := fun i => treeMass M (h + 1) s ω *
          (if child (ω a i) then (1 : ℝ) else 0))
          (fun i _ => mul_nonneg hm0 (by split_ifs <;> norm_num)) (mem_univ i)
        simp only [hi, ite_true, mul_one] at this
        simp only [hdev, ite_false, mul_zero, zero_add]
        exact this
      · exfalso
        push Not at hch
        have := abs_sparseQ_sub_le hγ0 he V h s ω a (not_le.1 hdev).le
          fun i => not_lt.1 (hch i)
        rw [errBound_succ hγ1 h] at ha
        linarith
    · exact sum_nonneg fun a _ => hterm a
  -- the probability of a large deviation
  have hdevle : ∀ a, ∑ ω, treeMass M (h + 1) s ω * (if dev a ω then 1 else 0) ≤
      2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) := by
    intro a
    let q : S × SampleTree S A m h → ℝ := fun x => M.prob s a x.1 * treeMass M h x.1 x.2
    have hq0 : ∀ x, 0 ≤ q x := fun x => mul_nonneg (hM.1 _ _ _) (treeMass_nonneg hM h _ _)
    have hq1 : ∑ x, q x = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [q, ← mul_sum, sum_treeMass hM h, mul_one]
      exact hM.2 s a
    have hmean : ∑ y, M.prob s a y * V y = ∑ x, q x * V x.1 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      simp only [q, ← sum_mul, ← mul_sum, sum_treeMass hM h, mul_one]
    have hV := iterate_bellman_mem hM hγ0 hγ1 hr h
    have hb := sum_prod_le_of_hoeffding hq0 hq1 (g := fun x => V x.1) (B := B)
      (fun x x' => by linarith [(hV x.1).2, (hV x'.1).1]) m hε
    rw [sum_treeMass_mul_row hM h s a (fun w => if ε ≤ |(1 / m : ℝ) * ∑ i, V (w i).1 -
      ∑ y, M.prob s a y * V y| then 1 else 0)]
    refine le_trans (le_of_eq ?_) hb
    rw [sum_filter, hmean]
    exact sum_congr rfl fun w _ => by split_ifs <;> simp [q]
  -- the probability of a bad subtree
  have hchildle : ∀ a i, ∑ ω, treeMass M (h + 1) s ω * (if child (ω a i) then 1 else 0) ≤ d := by
    intro a i
    rw [sum_treeMass_mul_child hM h s a i (fun x => if child x then 1 else 0)]
    calc ∑ y, M.prob s a y * ∑ t, treeMass M h y t * (if child (y, t) then 1 else 0)
        ≤ ∑ y, M.prob s a y * d := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
          refine le_trans (le_of_eq ?_) (hd y)
          rw [sum_filter]
          exact sum_congr rfl fun t _ => by split_ifs <;> simp) (hM.1 _ _ _)
      _ = d := by rw [← sum_mul, hM.2 s a, one_mul]
  rw [sum_filter]
  calc _ ≤ ∑ ω, ∑ a, (treeMass M (h + 1) s ω * (if dev a ω then 1 else 0) +
        ∑ i, treeMass M (h + 1) s ω * (if child (ω a i) then 1 else 0)) :=
      sum_le_sum fun ω _ => hpt ω
    _ = ∑ a, (∑ ω, treeMass M (h + 1) s ω * (if dev a ω then 1 else 0) +
        ∑ i, ∑ ω, treeMass M (h + 1) s ω * (if child (ω a i) then 1 else 0)) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_add_distrib, sum_comm]
    _ ≤ ∑ a : A, (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) + ∑ i : Fin m, d) :=
      sum_le_sum fun a _ => add_le_add (hdevle a) (sum_le_sum fun i _ => hchildle a i)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

-- The probability of a large error at depth `h + 1`, by induction on `h`.
private theorem mass_bad_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) (hε : 0 ≤ ε) :
    ∀ h, (∀ y, ∑ t ∈ univ.filter (fun t : SampleTree S A m h =>
      ε * γ * (1 - γ ^ h) / (1 - γ) < |sparseValue M γ h y t - (bellman M γ)^[h] 0 y|),
        treeMass M h y t ≤ Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
          ∑ j ∈ range h, (Fintype.card A * m : ℝ) ^ j) ∧
      ∀ s, ∑ ω ∈ univ.filter (fun ω : SampleTree S A m (h + 1) => ∃ a,
        ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) <
          |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a|),
        treeMass M (h + 1) s ω ≤ Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
          ∑ j ∈ range (h + 1), (Fintype.card A * m : ℝ) ^ j := by
  -- the bound at depth `h + 1` from the bound on the subtrees
  have step : ∀ h, (∀ y, ∑ t ∈ univ.filter (fun t : SampleTree S A m h =>
      ε * γ * (1 - γ ^ h) / (1 - γ) < |sparseValue M γ h y t - (bellman M γ)^[h] 0 y|),
        treeMass M h y t ≤ Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
          ∑ j ∈ range h, (Fintype.card A * m : ℝ) ^ j) →
      ∀ s, ∑ ω ∈ univ.filter (fun ω : SampleTree S A m (h + 1) => ∃ a,
        ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) <
          |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a|),
        treeMass M (h + 1) s ω ≤ Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
          ∑ j ∈ range (h + 1), (Fintype.card A * m : ℝ) ^ j := by
    intro h hd s
    refine (mass_bad_succ_le hM hγ0 hγ1 hr hε h hd s).trans (le_of_eq ?_)
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ, ← sum_mul]
    ring
  intro h
  induction h with
  | zero =>
    refine ⟨fun y => ?_, step 0 fun y => ?_⟩ <;>
    · rw [filter_false_of_mem fun t _ => by simp [sparseValue]]
      simp
  | succ h ih =>
    have hb := step h ih.1
    refine ⟨fun y => ?_, step (h + 1) fun y => ?_⟩ <;>
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun t ht => ?_)
        fun t _ _ => treeMass_nonneg hM _ _ _) (hb y)
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      by_contra hne
      push Not at hne
      have := abs_sparseValue_sub_le _ h y t hne
      rw [Function.iterate_succ_apply'] at ht
      linarith

end Induction

/-! ### Main results -/

section Main

variable {M : MDP S A ℝ} {γ B : ℝ}

/-- **Sparse sampling.** Let $S$ be a finite set of states and $A$ a finite nonempty set of $|A|$
actions, with transition probabilities $p(s, a, y)$, a discount $0 \le \gamma < 1$ and rewards
$0 \le r(s, a) \le (1 - \gamma) B$. Write $T$ for the Bellman operator,
$Tg(s) = \max_a Q_g(s, a)$ with $Q_g(s, a) = r(s, a) + \gamma \sum_y p(s, a, y) g(y)$, and $V^*$
for the optimal value. Let $m$ be a natural number, the width.

A sample tree of depth $0$ is empty; a sample tree $\omega$ of depth $h + 1$ assigns to every action
$a$ and index $1 \le i \le m$ a state $y_{a,i}$ and a sample tree $\omega_{a,i}$ of depth $h$. Its
probability from a state $s$ is $P_0(s, \omega) = 1$ and
$$P_{h+1}(s, \omega) = \prod_{a} \prod_{i=1}^m p(s, a, y_{a,i}) P_h(y_{a,i}, \omega_{a,i}),$$
that is, every action is tried $m$ times from $s$ and every sampled state is the root of an
independent tree. The estimates are $\hat V_0(s, \omega) = 0$, $\hat V_{h+1}(s, \omega) =
\max_a \hat Q_{h+1}(s, \omega, a)$ and
$$\hat Q_{h+1}(s, \omega, a) = r(s, a) + \frac{\gamma}{m} \sum_{i=1}^m
  \hat V_h(y_{a,i}, \omega_{a,i}),$$
with $x / 0 = 0$.

Let $\varepsilon \ge 0$, $e_h = \varepsilon \gamma (1 - \gamma^h) / (1 - \gamma)$ and
$$\delta_h = 2 |A| e^{-2 m \varepsilon^2 / B^2} \sum_{j=0}^{h-1} (|A| m)^j,$$
with the convention $x / 0 = 0$ in the exponent too when $B = 0$. Then for every depth $h \ge 1$
and every state $s$: the numbers $P_h(s, \omega)$ are nonnegative and sum to $1$ over the trees
$\omega$ of depth $h$; the trees with
$|\hat Q_h(s, \omega, a) - Q_{T^{h-1} 0}(s, a)| > e_h$ for some action $a$ have total probability
at most $\delta_h$; and the trees with $|\hat V_h(s, \omega) - V^*(s)| > e_h + \gamma^h B$ have
total probability at most $\delta_h$.

Source: derived here. Background: [M. Kearns, Y. Mansour and A. Y. Ng, *A Sparse Sampling
Algorithm for Near-Optimal Planning in Large Markov Decision Processes*, Machine Learning 49,
193–208, 2002][kearns2002sparse], read: Theorem 1 and Appendix A (Lemmas 3, 4 and 5). -/
theorem sparseSampling_error (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ℕ) (s : S) :
    (∀ ω : SampleTree S A m (h + 1), 0 ≤ treeMass M (h + 1) s ω) ∧
    ∑ ω : SampleTree S A m (h + 1), treeMass M (h + 1) s ω = 1 ∧
    ∑ ω ∈ univ.filter (fun ω : SampleTree S A m (h + 1) => ∃ a,
        ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) <
          |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a|),
        treeMass M (h + 1) s ω ≤ Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
          ∑ j ∈ range (h + 1), (Fintype.card A * m : ℝ) ^ j ∧
    ∑ ω ∈ univ.filter (fun ω : SampleTree S A m (h + 1) =>
        ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) + γ ^ (h + 1) * B <
          |sparseValue M γ (h + 1) s ω - optimalValue M γ hM hγ0 hγ1 s|),
        treeMass M (h + 1) s ω ≤ Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
          ∑ j ∈ range (h + 1), (Fintype.card A * m : ℝ) ^ j := by
  have hbad := (mass_bad_le (m := m) hM hγ0 hγ1 hr hε h).2 s
  refine ⟨treeMass_nonneg hM (h + 1) s, sum_treeMass hM (h + 1) s, hbad, ?_⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_)
    fun ω _ _ => treeMass_nonneg hM _ _ _) hbad
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  by_contra hne
  push Not at hne
  have h1 := abs_sparseValue_sub_le _ h s ω hne
  have h2 := abs_iterate_bellman_sub_le hM hγ0 hγ1 hr (h + 1) s
  rw [Function.iterate_succ_apply'] at h2
  have := abs_sub_le (sparseValue M γ (h + 1) s ω) (bellman M γ ((bellman M γ)^[h] 0) s)
    (optimalValue M γ hM hγ0 hγ1 s)
  linarith

omit [DecidableEq A] in
-- A stochastic policy whose expected gap `V* - Q*` is at most `c` in every state loses at most
-- `c / (1 - γ)`, by the performance difference lemma.
private theorem optimalValue_sub_stochPolicyValue_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {π : S → A → ℝ} (hπ : IsRowStochastic π) {c : ℝ}
    (hc : ∀ s, ∑ a, π s a * (optimalValue M γ hM hγ0 hγ1 s -
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) ≤ c) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - stochPolicyValue M γ hM hγ0 hγ1 π hπ s ≤ c / (1 - γ) := by
  classical
  set Vs := optimalValue M γ hM hγ0 hγ1
  set πs := greedy M γ Vs
  have hdet :
      stochPolicyValue M γ hM hγ0 hγ1 (detPolicy πs) (isRowStochastic_detPolicy πs) = Vs := by
    rw [stochPolicyValue_detPolicy, policyValue_greedy]
  let μ : S → ℝ := fun t => if t = s then 1 else 0
  have hμ0 : ∀ t, 0 ≤ μ t := fun t => by simp only [μ]; split_ifs <;> norm_num
  have hμ1 : ∑ t, μ t = 1 := by simp [μ]
  have hpd := performance_difference hM hγ0 hγ1 (isRowStochastic_detPolicy πs) hπ μ
  have hsum : ∀ V : S → ℝ, ∑ t, μ t * V t = V s := fun V => by simp [μ]
  rw [hsum, hsum, hdet] at hpd
  simp only [advantage, hdet] at hpd
  set P := stateKernel M π
  set d := chainOccupancy P (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 μ
  have hd0 : ∀ t, 0 ≤ d t := chainOccupancy_nonneg _ hγ0 hγ1 hμ0
  have hd1 : ∑ t, d t = 1 := sum_chainOccupancy _ hγ0 hγ1 hμ1
  have hocc : ∑ p : S × A, occupancy M γ hM hγ0 hγ1 π hπ μ p * (qValue M γ Vs p.1 p.2 - Vs p.1) =
      -∑ t, d t * ∑ a, π t a * (Vs t - qValue M γ Vs t a) := by
    rw [Fintype.sum_prod_type, ← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [occupancy, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hle : ∑ t, d t * ∑ a, π t a * (Vs t - qValue M γ Vs t a) ≤ c := by
    calc ∑ t, d t * ∑ a, π t a * (Vs t - qValue M γ Vs t a) ≤ ∑ t, d t * c :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hc t) (hd0 t)
      _ = c := by rw [← sum_mul, hd1, one_mul]
  rw [hocc] at hpd
  have h1γ : 0 < 1 - γ := by linarith
  rw [le_div_iff₀ h1γ]
  have : (1 - γ) * (Vs s - stochPolicyValue M γ hM hγ0 hγ1 π hπ s) =
      ∑ t, d t * ∑ a, π t a * (Vs t - qValue M γ Vs t a) := by
    have h' : stochPolicyValue M γ hM hγ0 hγ1 π hπ s - Vs s =
        (1 - γ)⁻¹ * -∑ t, d t * ∑ a, π t a * (Vs t - qValue M γ Vs t a) := hpd
    field_simp at h'
    linarith
  linarith

/-- **The policy that replans with sparse sampling.** Let $S$ be a finite set of states and $A$
a finite nonempty set of $|A|$ actions, with transition probabilities $p(s, a, y)$, a discount
$0 \le \gamma < 1$ and rewards $0 \le r(s, a) \le (1 - \gamma) B$; write $V^*$ for the optimal
value. Let $m$ be a natural number, the width. A sample tree of depth $0$ is empty, and a sample
tree $\omega$ of depth $k + 1$ assigns to every action $a$ and index $1 \le i \le m$ a state
$y_{a,i}$ and a sample tree $\omega_{a,i}$ of depth $k$. Its probability from a state $s$ is
$P_0(s, \omega) = 1$ and
$P_{k+1}(s, \omega) = \prod_{a} \prod_{i=1}^m p(s, a, y_{a,i}) P_k(y_{a,i}, \omega_{a,i})$, and its
estimates are $\hat V_0(s, \omega) = 0$,
$\hat V_{k+1}(s, \omega) = \max_a \hat Q_{k+1}(s, \omega, a)$ and
$\hat Q_{k+1}(s, \omega, a) = r(s, a) + \frac{\gamma}{m} \sum_{i=1}^m
\hat V_k(y_{a,i}, \omega_{a,i})$, with $x / 0 = 0$.

Let $\varepsilon \ge 0$, $e_h = \varepsilon \gamma (1 - \gamma^h) / (1 - \gamma)$ and
$\delta_h = 2 |A| e^{-2 m \varepsilon^2 / B^2} \sum_{j=0}^{h-1} (|A| m)^j$, with $x / 0 = 0$ in the
exponent too when $B = 0$. Fix a depth $h \ge 1$
and a rule that chooses, for every state $s$ and tree $\omega$ of depth $h$, an action
$a(s, \omega)$ with $\hat Q_h(s, \omega, a) \le \hat Q_h(s, \omega, a(s, \omega))$ for all actions
$a$. Let $\pi(a \mid s)$ be the total probability $P_h(s, \cdot)$ of the trees $\omega$ with
$a(s, \omega) = a$: the policy that, in state $s$, draws a tree and takes the chosen action. Then
$\pi$ is a stochastic policy, and its value $V^\pi$ satisfies, for every state $s$,
$$V^*(s) - V^\pi(s) \le \frac{2 (e_h + \gamma^h B) + \delta_h B}{1 - \gamma}.$$

Source: derived here. Background: [M. Kearns, Y. Mansour and A. Y. Ng, *A Sparse Sampling
Algorithm for Near-Optimal Planning in Large Markov Decision Processes*, Machine Learning 49,
193–208, 2002][kearns2002sparse], read: Theorem 1 and Appendix A (Lemmas 3, 4 and 5). -/
theorem sparseSampling_replanning (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ℕ) (sel : S → SampleTree S A m (h + 1) → A)
    (hsel : ∀ s ω a, sparseQ M γ h s ω a ≤ sparseQ M γ h s ω (sel s ω)) :
    ∃ hπ : IsRowStochastic (replanningPolicy M sel), ∀ s,
      optimalValue M γ hM hγ0 hγ1 s -
          stochPolicyValue M γ hM hγ0 hγ1 (replanningPolicy M sel) hπ s ≤
        (2 * (ε * γ * (1 - γ ^ (h + 1)) / (1 - γ) + γ ^ (h + 1) * B) +
          (Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
            ∑ j ∈ range (h + 1), (Fintype.card A * m : ℝ) ^ j) * B) / (1 - γ) := by
  classical
  set Vs := optimalValue M γ hM hγ0 hγ1
  set e := ε * γ * (1 - γ ^ (h + 1)) / (1 - γ)
  set δ := Fintype.card A * (2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2)) *
    ∑ j ∈ range (h + 1), (Fintype.card A * m : ℝ) ^ j
  -- the policy is stochastic
  have hπ : IsRowStochastic (replanningPolicy M sel) := by
    refine ⟨fun s a => sum_nonneg fun ω _ => treeMass_nonneg hM _ _ _, fun s => ?_⟩
    simp only [replanningPolicy]
    rw [sum_fiberwise univ (sel s) (treeMass M (h + 1) s), sum_treeMass hM (h + 1) s]
  refine ⟨hπ, optimalValue_sub_stochPolicyValue_le hM hγ0 hγ1 hπ fun s => ?_⟩
  have hB : 0 ≤ B := by
    obtain ⟨h0, h1⟩ := hr s (Classical.arbitrary A)
    nlinarith
  have he : 0 ≤ e := errBound_nonneg hγ0 hγ1 hε (h + 1)
  have hgB : 0 ≤ γ ^ (h + 1) * B := mul_nonneg (pow_nonneg hγ0 _) hB
  obtain ⟨-, -, hbad, -⟩ := sparseSampling_error hM hγ0 hγ1 hr m hε h s
  -- the expected gap as a sum over the trees
  have hfib : ∑ a, replanningPolicy M sel s a * (Vs s - qValue M γ Vs s a) =
      ∑ ω, treeMass M (h + 1) s ω * (Vs s - qValue M γ Vs s (sel s ω)) := by
    simp only [replanningPolicy, sum_mul]
    rw [← sum_fiberwise univ (sel s) fun ω => treeMass M (h + 1) s ω *
      (Vs s - qValue M γ Vs s (sel s ω))]
    refine sum_congr rfl fun a _ => sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.1 hω).2]
  rw [hfib]
  -- the gap of one tree
  have hVs := optimalValue_mem hM hγ0 hγ1 hr
  have hgap : ∀ ω, treeMass M (h + 1) s ω * (Vs s - qValue M γ Vs s (sel s ω)) ≤
      treeMass M (h + 1) s ω * (2 * (e + γ ^ (h + 1) * B)) +
        (if ∃ a, e < |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a| then
          treeMass M (h + 1) s ω else 0) * B := by
    intro ω
    have hm0 := treeMass_nonneg hM (h + 1) s ω
    have hQ0 : 0 ≤ qValue M γ Vs s (sel s ω) := by
      unfold qValue
      have := sum_nonneg fun y (_ : y ∈ univ) =>
        mul_nonneg (hM.1 s (sel s ω) y) (hVs y).1
      nlinarith [(hr s (sel s ω)).1]
    split_ifs with hbadω
    · nlinarith [(hVs s).2]
    · push Not at hbadω
      -- the action-value estimates are accurate, so the chosen action is nearly optimal
      have hQ : ∀ a, |qValue M γ ((bellman M γ)^[h] 0) s a - qValue M γ Vs s a| ≤ γ ^ (h + 1) * B :=
        fun a => by
          have := abs_qValue_sub_le hM hγ0 (abs_iterate_bellman_sub_le hM hγ0 hγ1 hr h) s a
          rw [pow_succ']
          linarith
      have hgreedy : qValue M γ Vs s (greedy M γ Vs s) = Vs s := by
        rw [qValue_greedy, bellman_optimalValue hM hγ0 hγ1]
      have h1 := abs_le.1 (hbadω (sel s ω))
      have h2 := abs_le.1 (hbadω (greedy M γ Vs s))
      have h3 := abs_le.1 (hQ (sel s ω))
      have h4 := abs_le.1 (hQ (greedy M γ Vs s))
      have h5 := hsel s ω (greedy M γ Vs s)
      have : Vs s - qValue M γ Vs s (sel s ω) ≤ 2 * (e + γ ^ (h + 1) * B) := by linarith
      nlinarith
  calc ∑ ω, treeMass M (h + 1) s ω * (Vs s - qValue M γ Vs s (sel s ω))
      ≤ ∑ ω, (treeMass M (h + 1) s ω * (2 * (e + γ ^ (h + 1) * B)) +
        (if ∃ a, e < |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a| then
          treeMass M (h + 1) s ω else 0) * B) := sum_le_sum fun ω _ => hgap ω
    _ = 2 * (e + γ ^ (h + 1) * B) + (∑ ω ∈ univ.filter (fun ω : SampleTree S A m (h + 1) =>
          ∃ a, e < |sparseQ M γ h s ω a - qValue M γ ((bellman M γ)^[h] 0) s a|),
          treeMass M (h + 1) s ω) * B := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_treeMass hM (h + 1) s, one_mul, sum_filter]
    _ ≤ 2 * (e + γ ^ (h + 1) * B) + δ * B := by
      have := mul_le_mul_of_nonneg_right hbad hB
      linarith

end Main

end Cslib.Algorithms.Lean.MarkovDecision
