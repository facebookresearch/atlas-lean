/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.StructuredUCB
public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Analysis
public import CSLibExt.MachineLearning.UCB.Basic

/-!
# Tests for structured UCB

* With a uniform margin, every optimistic tie rule has bounded regret.
* The tie rule of the bounded-regret theorem cannot be dropped: on the parameters
  `0 ≤ y < x ≤ 1` with means `x` and `y`, true parameter `(1/2, 0)` and constant rewards, the
  condition of that theorem holds for every `ε`, but the optimistic rule that breaks ties toward
  arm `1` has regret at least `min (α σ² log n, n - √n) / 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace CSLibExtTest.MachineLearning.Bandit.StructuredUCB

open Cslib.MachineLearning Cslib.MachineLearning.Bandit

/-- The plausible parameters after the history `h` of `t` rounds. -/
abbrev plausible {Θ : Type*} (μ : Fin 2 → Θ → ℝ) (α : ℝ) (σ2 : ℝ≥0) (t : ℕ)
    (h : History 2 t) : Set Θ :=
  {θ | ∀ j, pullCount j h ≠ 0 →
    |(pullCount j h : ℝ) * μ j θ - ∑ s, (if (h s).1 = j then (h s).2 else 0)| <
      √(2 * α * σ2 * pullCount j h * Real.log (t + 1))}

/-! ### A uniform margin -/

/-- Parameters `(x, y)` with `y + 1 ≤ x`; arm `0` has mean `x` and arm `1` has mean `y`. -/
abbrev Margin : Type := {p : ℝ × ℝ // p.2 + 1 ≤ p.1}

/-- The means of the two arms. -/
def marginMean (i : Fin 2) (θ : Margin) : ℝ := if i = 0 then θ.1.1 else θ.1.2

/-- With a margin `1` between the two means in every parameter, every optimistic rule has regret
bounded in the horizon. -/
example (ν : StochasticBandit 2) (θs : Margin) {σ2 : ℝ≥0} (hσ : 0 < σ2)
    (hν : ∀ i, HasSubgaussianMGF (fun x => x - marginMean i θs) σ2 (ν.law i)) {α : ℝ}
    (hα : 2 < α) (π : Policy 2) (f : ∀ t, History 2 t → Fin 2)
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h))
    (harg : ∀ t h j, ∀ θ ∈ plausible marginMean α σ2 t h, ∀ c < marginMean j θ,
      ∃ θ' ∈ plausible marginMean α σ2 t h, c < marginMean (f t h) θ') :
    ∃ C, ∀ n, regret ν π n ≤ C := by
  have hmargin : ∀ θ : Margin, |marginMean 0 θ - marginMean 0 θs| < 1 → ∀ i ≠ 0,
      marginMean i θ + 1 ≤ marginMean 0 θ := fun θ _ i hi => by
    match i, hi with
    | 1, _ => exact θ.2
  have hsep : ∀ θ : Margin, |marginMean 0 θ - marginMean 0 θs| < 1 → ∀ i ≠ 0,
      marginMean i θ < marginMean 0 θ := fun θ hθ i hi => by
    linarith [hmargin θ hθ i hi]
  exact ⟨_, ((structuredUCB_regret_bounded marginMean θs ν hσ hν hα π f hπ 0 one_pos hsep)
    harg).2 1 one_pos hmargin⟩

/-! ### Ties toward a worse arm -/

/-- The parameters `(x, y)` with `0 ≤ y < x ≤ 1`. -/
abbrev Tri : Type := {p : ℝ × ℝ // 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 1}

/-- Arm `0` has mean `x` and arm `1` has mean `y`. -/
def triMean (i : Fin 2) (θ : Tri) : ℝ := if i = 0 then θ.1.1 else θ.1.2

/-- The true parameter `(1/2, 0)`. -/
noncomputable def triTrue : Tri := ⟨(1 / 2, 0), by norm_num⟩

/-- The rule that plays arm `1` when it has been played at most `2 α σ² log (t + 1)` times and its
rewards have a nonnegative sum, and arm `0` otherwise. -/
noncomputable def tieArm (α : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : History 2 t) : Fin 2 :=
  if (pullCount 1 h : ℝ) ≤ 2 * α * σ2 * Real.log (t + 1) ∧
    0 ≤ ∑ s, (if (h s).1 = 1 then (h s).2 else 0) then 1 else 0

theorem measurable_tieArm (α : ℝ) (σ2 : ℝ≥0) (t : ℕ) : Measurable (tieArm α σ2 t) :=
  Measurable.ite ((measurableSet_le ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_pullCount 1)) measurable_const).inter
    (measurableSet_le measurable_const (UCB.measurable_rewardSum 1))) measurable_const
    measurable_const

/-- The rule exists as a policy. -/
noncomputable def tiePolicy (α : ℝ) (σ2 : ℝ≥0) : Policy 2 where
  kernel t := Kernel.deterministic (tieArm α σ2 t) (measurable_tieArm α σ2 t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_tieArm α σ2 t)

theorem tiePolicy_kernel (α : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : History 2 t) :
    (tiePolicy α σ2).kernel t h = Measure.dirac (tieArm α σ2 t h) :=
  Kernel.deterministic_apply (measurable_tieArm α σ2 t) h

/-- The condition of the bounded-regret theorem holds for every `ε`: arm `0` is strictly best in
every parameter. -/
example (ε : ℝ) : ∀ θ : Tri, |triMean 0 θ - triMean 0 triTrue| < ε → ∀ i ≠ 0,
    triMean i θ < triMean 0 θ := fun θ _ i hi => by
  match i, hi with
  | 1, _ => exact θ.2.2.1

/-- The rule is optimistic: it always plays an arm whose largest plausible mean is the largest. -/
theorem tieArm_optimistic (α : ℝ) (σ2 : ℝ≥0) :
    ∀ t h j, ∀ θ ∈ plausible triMean α σ2 t h, ∀ c < triMean j θ,
      ∃ θ' ∈ plausible triMean α σ2 t h, c < triMean (tieArm α σ2 t h) θ' := by
  intro t h j θ hθ c hc
  have hcx : c < θ.1.1 := by
    have : triMean j θ ≤ θ.1.1 := by
      fin_cases j
      · simp [triMean]
      · simp only [triMean, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact θ.2.2.1.le
    linarith
  by_cases hf : tieArm α σ2 t h = 1
  · -- A parameter with the same `x` and a larger `y`.
    obtain ⟨hT, hS⟩ : (pullCount 1 h : ℝ) ≤ 2 * α * σ2 * Real.log (t + 1) ∧
        0 ≤ ∑ s, (if (h s).1 = 1 then (h s).2 else 0) := by
      by_contra hc'
      simp only [tieArm, hc', ↓reduceIte, zero_ne_one] at hf
    set y' := (max c θ.1.2 + θ.1.1) / 2 with hy'
    have hm : max c θ.1.2 < θ.1.1 := max_lt hcx θ.2.2.1
    have hy1 : max c θ.1.2 < y' := by rw [hy']; linarith
    have hy2 : y' < θ.1.1 := by rw [hy']; linarith
    have hy0 : θ.1.2 ≤ y' := (le_max_right _ _).trans hy1.le
    refine ⟨⟨(θ.1.1, y'), θ.2.1.trans hy0, hy2, θ.2.2.2⟩, fun i hi => ?_, ?_⟩
    · fin_cases i
      · simpa [triMean] using hθ 0 hi
      · have h0 := abs_lt.1 (hθ 1 hi)
        simp only [triMean, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at h0 ⊢
        have hTpos : (0 : ℝ) < pullCount 1 h := by exact_mod_cast Nat.pos_of_ne_zero hi
        have hsq : (pullCount 1 h : ℝ) ≤
            √(2 * α * σ2 * pullCount 1 h * Real.log (t + 1)) := by
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith
        rw [abs_lt]
        constructor
        · nlinarith
        · have : (pullCount 1 h : ℝ) * y' < pullCount 1 h := by
            have := θ.2.2.2
            nlinarith
          linarith
    · rw [hf]
      simp only [triMean, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact (le_max_left _ _).trans_lt hy1
  · have hf0 : tieArm α σ2 t h = 0 := by
      unfold tieArm at hf ⊢
      split_ifs at hf ⊢ with hc'
      · exact absurd rfl hf
      · rfl
    refine ⟨θ, hθ, ?_⟩
    rw [hf0]
    simpa [triMean] using hcx

-- The number of plays of an arm is the number of earlier rounds that chose it.
private theorem pullCount_detRun_eq_card {f : ∀ t, History 2 t → Fin 2} (x : ℕ → Fin 2 → ℝ)
    (i : Fin 2) (n : ℕ) :
    pullCount i (detRun f x n) = ((range n).filter fun t => f t (detRun f x t) = i).card := by
  induction n with
  | zero => simp [pullCount]
  | succ n ih =>
    rw [detRun_succ, pullCount_snoc, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

/-- The constant reward stacks: `1/2` for arm `0` and `0` for arm `1`. -/
noncomputable def triStack : ℕ → Fin 2 → ℝ := fun _ j => if j = 0 then 1 / 2 else 0

/-- With constant rewards `1/2` and `0`, the optimistic rule that breaks ties toward arm `1` plays
arm `1` at least `min (α σ² log n, n - √n)` times in `n ≥ 1` rounds, so its regret is at least
half of that: it is not bounded in the horizon when `α σ² > 0`. -/
theorem regret_tiePolicy_ge (ν : StochasticBandit 2)
    (hν : ν.law 0 = Measure.dirac (1 / 2) ∧ ν.law 1 = Measure.dirac 0) (α : ℝ) (σ2 : ℝ≥0)
    {n : ℕ} (hn : 1 ≤ n) :
    min (α * σ2 * Real.log n) (n - √n) / 2 ≤ regret ν (tiePolicy α σ2) n := by
  have hm0 : ν.mean 0 = 1 / 2 := by rw [StochasticBandit.mean, hν.1, integral_dirac]
  have hm1 : ν.mean 1 = 0 := by rw [StochasticBandit.mean, hν.2, integral_dirac]
  have hint : ∀ a : ℝ, Integrable (fun x : ℝ => x) (Measure.dirac a) := fun a =>
    ⟨measurable_id.aestronglyMeasurable, by
      simp [HasFiniteIntegral, lintegral_dirac]⟩
  have hfin : ν.HasFiniteMeans := fun i => by
    match i with
    | 0 => rw [hν.1]; exact hint _
    | 1 => rw [hν.2]; exact hint _
  have hk : ∀ t, (tiePolicy α σ2).kernel t =
      Kernel.deterministic (tieArm α σ2 t) (measurable_tieArm α σ2 t) := fun t => rfl
  rw [GaussianCommitComparison.regret_two_eq ν _ n 0 1 (by rw [hm0, hm1]; norm_num) hfin, hm0, hm1,
    integral_canonicalLaw_eq_integral_detRun ν _ (measurable_tieArm α σ2) hk n
      (g := fun h => (pullCount 1 h : ℝ))
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount 1))]
  -- The stacks are constant almost surely.
  have hae : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Measure.pi ν.law), x = triStack := by
    have hkj : ∀ k j, ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Measure.pi ν.law),
        x k j = triStack k j := by
      intro k j
      have hmeas : Measurable fun x : ℕ → Fin 2 → ℝ => x k j :=
        (measurable_pi_apply j).comp (measurable_pi_apply k)
      have hj : ∀ᵐ r ∂(ν.law j), r = triStack k j := by
        match j with
        | 0 =>
          rw [hν.1]
          exact (ae_dirac_iff (measurableSet_singleton _)).2 (by simp [triStack])
        | 1 =>
          rw [hν.2]
          exact (ae_dirac_iff (measurableSet_singleton _)).2 (by simp [triStack])
      rw [← map_stack_apply ν k j] at hj
      exact ae_of_ae_map hmeas.aemeasurable hj
    filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun j => hkj k j] with x hx
    funext k j
    exact hx k j
  rw [integral_congr_ae (g := fun _ => (pullCount 1 (detRun (tieArm α σ2) triStack n) : ℝ))
    (hae.mono fun x hx => by simp only [hx]), integral_const, probReal_univ, one_smul]
  -- The run on the constant stacks.
  set H := fun t => detRun (tieArm α σ2) triStack t with hH
  have hS : ∀ t, UCB.rewardSum 1 (H t) = 0 := fun t => by
    rw [hH, UCB.rewardSum_detRun]
    simp [triStack]
  have hplay : ∀ t, (pullCount 1 (H t) : ℝ) ≤ 2 * α * σ2 * Real.log (t + 1) →
      tieArm α σ2 t (H t) = 1 := fun t ht => by
    have hS' := hS t
    unfold UCB.rewardSum at hS'
    simp only [tieArm, ht, hS', le_refl, and_self, ↓reduceIte]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : min (α * σ2 * Real.log n) (n - √n) ≤ pullCount 1 (H n) := by
    by_contra hlt
    push Not at hlt
    have hlt1 : (pullCount 1 (H n) : ℝ) < α * σ2 * Real.log n := hlt.trans_le (min_le_left _ _)
    have hlt2 : (pullCount 1 (H n) : ℝ) < n - √n := hlt.trans_le (min_le_right _ _)
    set m := ⌈√(n : ℝ)⌉₊ with hm
    have hsq0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
      rw [hm, ne_eq, Nat.ceil_eq_zero, not_le]
      exact Real.sqrt_pos.2 (by linarith))
    have hmn : m ≤ n := Nat.ceil_le.2 (by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith)
    have hsub : Ico (m - 1) n ⊆ (range n).filter fun t => tieArm α σ2 t (H t) = 1 := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_Ico.1 ht
      refine mem_filter.2 ⟨mem_range.2 ht2, hplay t ?_⟩
      have hmono : pullCount 1 (H t) ≤ pullCount 1 (H n) := by
        rw [hH, pullCount_detRun_eq_card, pullCount_detRun_eq_card]
        exact card_le_card (filter_subset_filter _ (range_subset_range.2 ht2.le))
      have hsqt : √(n : ℝ) ≤ t + 1 := by
        have : (m : ℝ) ≤ t + 1 := by exact_mod_cast (show m ≤ t + 1 by omega)
        exact (Nat.le_ceil _).trans this
      have hnt : Real.log n ≤ 2 * Real.log ((t : ℝ) + 1) := by
        rw [← Real.log_rpow (by positivity)]
        refine Real.log_le_log (by linarith) ?_
        have := pow_le_pow_left₀ hsq0 hsqt 2
        rw [Real.sq_sqrt (by linarith)] at this
        exact_mod_cast this
      have h1 : (pullCount 1 (H t) : ℝ) < α * σ2 * Real.log n :=
        lt_of_le_of_lt (by exact_mod_cast hmono) hlt1
      have hpos : (0 : ℝ) ≤ α * σ2 := by
        by_contra hneg
        push Not at hneg
        have : α * σ2 * Real.log n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.log_nonneg hnR)
        linarith [(Nat.cast_nonneg (pullCount 1 (H t)) : (0 : ℝ) ≤ _)]
      have : α * σ2 * Real.log n ≤ 2 * α * σ2 * Real.log ((t : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hnt hpos
        linarith
      linarith
    have hcard := card_le_card hsub
    rw [Nat.card_Ico, ← pullCount_detRun_eq_card] at hcard
    have hcard' : ((n - (m - 1) : ℕ) : ℝ) ≤ pullCount 1 (H n) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega), Nat.cast_sub hm1] at hcard'
    have hmlt : (m : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one hsq0
    push_cast at hcard'
    linarith
  have hT' : min (α * σ2 * Real.log n) (n - √n) ≤
      pullCount 1 (detRun (tieArm α σ2) triStack n) := hT
  linarith

end CSLibExtTest.MachineLearning.Bandit.StructuredUCB
