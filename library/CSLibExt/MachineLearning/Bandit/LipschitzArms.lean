/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticOptimization.PseudoRegret
public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.BretagnolleHuber
import MathlibExt.InformationTheory.ConditionalKLDivergence
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bandits with a Lipschitz mean on the unit interval

The arms are the points of `[0, 1]`: an evaluation at `x` returns a random reward of mean `f(x)`,
where `f` is `L`-Lipschitz, and the regret after `n` rounds compares the rewards with `n sup f`. The
two bounds below are of order `L^{1/3} n^{2/3}`, up to a factor `(log n)^{1/3}`; they are stated in
two models:

* for `L > 0`, `n ≥ L` and `L² n ≥ 125`, every strategy, possibly randomized and history-dependent,
  has expected pseudo-regret at least `L^{1/3} n^{2/3} / 48` for some `L`-Lipschitz `f` with values
  in `[1/4, 3/4]` and Bernoulli rewards (`exists_lipschitz_pseudoRegret_ge`, on the interaction of a
  strategy with noisy evaluations);
* for `L > 0`, `n ≥ 3`, `L² n ≥ log n`, an `L`-Lipschitz `f` with values in `[0, 1]` and
  `1`-sub-Gaussian rewards, UCB on the centres of `⌈(L² n / log n)^{1/3}⌉` cells of equal length has
  expected regret at most `18 L^{1/3} n^{2/3} (log n)^{1/3}` with respect to the best point of `[0,
  1]` (`ucb_grid_regret_le`, on the canonical model of the bandit of the centres).

## References

* R. Kleinberg, *Nearly Tight Bounds for the Continuum-Armed Bandit Problem*, Advances in Neural
  Information Processing Systems 17 (NIPS 2004) (not read; unverified): for a Lipschitz mean on $[0,
  1]$, regret bounds of order $n^{2/3}$ up to a logarithmic factor, from above by an index algorithm
  on a uniform grid and from below for every algorithm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

open Cslib.MachineLearning.UCB Cslib.MachineLearning.OptimisticOptimization

/-! ### Relative entropy between two interactions -/

section Divergence

variable {X : Type*} [MeasurableSpace X]

-- Splitting off the last round of a history.
private theorem measurable_splitLast (t : ℕ) :
    Measurable (fun h : OptimisticOptimization.History X (t + 1) ↦
      ((Fin.init h, (h (Fin.last t)).1), (h (Fin.last t)).2)) :=
  ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_apply _).fst).prodMk (measurable_pi_apply _).snd

-- The relative entropy between the interactions of one strategy with two noisy evaluations is
-- the sum over the rounds of the mean relative entropy of the reward laws at the point evaluated.
private theorem klDiv_interaction_eq (ν ν' : NoisyEvaluations X) (π : Strategy X) (n : ℕ) :
    InformationTheory.klDiv (interaction ν π n) (interaction ν' π n) =
      ∑ t : Fin n, ∫⁻ p, InformationTheory.klDiv (ν p.2) (ν' p.2)
        ∂(interaction ν π t ⊗ₘ π.kernel t) := by
  have hstep : ∀ m : ℕ, InformationTheory.klDiv (interaction ν π (m + 1))
      (interaction ν' π (m + 1)) = InformationTheory.klDiv (interaction ν π m)
        (interaction ν' π m) + ∫⁻ p, InformationTheory.klDiv (ν p.2) (ν' p.2)
          ∂(interaction ν π m ⊗ₘ π.kernel m) := by
    intro m
    set f := fun p : (OptimisticOptimization.History X m × X) × unitInterval ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : OptimisticOptimization.History X (m + 1))
    set g := fun h : OptimisticOptimization.History X (m + 1) ↦
      ((Fin.init h, (h (Fin.last m)).1), (h (Fin.last m)).2)
    have hf : Measurable f := OptimisticOptimization.History.measurable_snoc m
    have hg : Measurable g := measurable_splitLast m
    have hgf : g ∘ f = id := by
      funext p
      simp [f, g]
    have hmap : ∀ (μ μ' : Measure ((OptimisticOptimization.History X m × X) × unitInterval))
        [IsProbabilityMeasure μ]
        [IsProbabilityMeasure μ'], InformationTheory.klDiv (μ.map f) (μ'.map f) =
          InformationTheory.klDiv μ μ' := by
      intro μ μ' _ _
      refine le_antisymm (InformationTheory.klDiv_map_le μ μ' hf) ?_
      have h := InformationTheory.klDiv_map_le (μ.map f) (μ'.map f) hg
      rwa [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id,
        Measure.map_id] at h
    rw [interaction_succ, interaction_succ, hmap]
    rw [InformationTheory.klDiv_compProd_eq_add (interaction ν π m ⊗ₘ π.kernel m)
        (interaction ν' π m ⊗ₘ π.kernel m)
        (Kernel.prodMkLeft (OptimisticOptimization.History X m) ν.kernel)
        (Kernel.prodMkLeft (OptimisticOptimization.History X m) ν'.kernel),
      InformationTheory.klDiv_compProd_eq_add (interaction ν π m) (interaction ν' π m)
        (π.kernel m) (π.kernel m), InformationTheory.klDiv_self, add_zero]
    congr 1
    rw [InformationTheory.klDiv_compProd_eq_lintegral]
    rfl
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hstep, ih, Fin.sum_univ_castSucc]
    rfl

end Divergence

/-! ### Bernoulli rewards -/

section Bernoulli

-- The weight of a probability is measurable.
private theorem measurable_toNNReal : Measurable unitInterval.toNNReal :=
  (show Continuous unitInterval.toNNReal from
    continuous_induced_rng.2 continuous_subtype_val).measurable

-- Bernoulli rewards on `[0, 1]` with a measurable success probability.
private noncomputable def bernEval (g : unitInterval → unitInterval) (hg : Measurable g) :
    NoisyEvaluations unitInterval where
  kernel := ⟨fun x ↦ bernoulliMeasure 1 0 (g x), by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [bernoulliMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply]
    refine Measurable.add ?_ ?_
    · exact (measurable_coe_nnreal_ennreal.comp
        (measurable_toNNReal.comp hg)).mul_const _
    · exact (measurable_coe_nnreal_ennreal.comp
        (measurable_toNNReal.comp
          (unitInterval.continuous_symm.measurable.comp hg))).mul_const _⟩
  isMarkovKernel_kernel := ⟨fun x ↦ by
    change IsProbabilityMeasure (bernoulliMeasure 1 0 (g x))
    infer_instance⟩

-- The reward law at a point.
private theorem bernEval_apply (g : unitInterval → unitInterval) (hg : Measurable g)
    (x : unitInterval) : bernEval g hg x = bernoulliMeasure 1 0 (g x) := rfl

-- The mean payoff of Bernoulli rewards is their success probability.
private theorem meanPayoff_bernEval (g : unitInterval → unitInterval) (hg : Measurable g)
    (x : unitInterval) : meanPayoff (bernEval g hg) x = g x := by
  rw [meanPayoff, bernEval_apply, integral_bernoulliMeasure]
  simp

-- `kl(1/2, q) ≤ (8/3)(q - 1/2)²` for `q ∈ [1/2, 3/4]`.
private theorem klDiv_half_le (q : unitInterval) (hq1 : (1 / 2 : ℝ) ≤ q) (hq2 : (q : ℝ) ≤ 3 / 4) :
    InformationTheory.klDiv
      (bernoulliMeasure (1 : unitInterval) 0 ⟨1 / 2, by norm_num, by norm_num⟩)
      (bernoulliMeasure 1 0 q) ≤ ENNReal.ofReal (8 / 3 * ((q : ℝ) - 1 / 2) ^ 2) := by
  have h10 : (1 : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (q : ℝ) < 1 := by linarith
  rw [MathlibExt.InformationTheory.klDiv_bernoulliMeasure h10,
    MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal _ _
      (fun h ↦ by rw [h] at hq0; simp at hq0) (fun h ↦ by rw [h] at hq1; simp at hq1)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only
  set w : ℝ := 4 * q * (1 - q) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : 3 / 4 ≤ w := by nlinarith
  have hsum : (1 / 2 : ℝ) * Real.log (1 / 2 / q) + (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - q)) =
      -(1 / 2) * Real.log w := by
    have e1 : Real.log (1 / 2 / (q : ℝ)) + Real.log ((1 - 1 / 2) / (1 - q)) = -Real.log w := by
      rw [← Real.log_mul (by positivity) (by have : (0 : ℝ) < 1 - q := by linarith
                                             positivity), ← Real.log_inv]
      congr 1
      rw [hw]
      field_simp
      ring
    linarith
  rw [hsum]
  have hlog := Real.one_sub_inv_le_log_of_pos hw0
  have h1 : 1 / w - 1 = 4 * ((q : ℝ) - 1 / 2) ^ 2 / w := by
    rw [hw]; field_simp; ring
  have h2 : 4 * ((q : ℝ) - 1 / 2) ^ 2 / w ≤ 4 * ((q : ℝ) - 1 / 2) ^ 2 / (3 / 4) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hw1
  have h3 : w⁻¹ = 1 / w := (one_div w).symm
  nlinarith

end Bernoulli

/-! ### The hard functions -/

section Bumps

-- The centre of the `j`-th of `K` cells of `[0, 1]`.
private noncomputable def centre (K j : ℕ) : ℝ := (2 * j + 1) / (2 * K)

-- The bump of height `L/(2K)` and slope `L` on the `j`-th cell, above `1/2`.
private noncomputable def bump (L : ℝ) (K j : ℕ) (x : ℝ) : ℝ :=
  1 / 2 + max 0 (L / (2 * K) - L * |x - centre K j|)

-- The `j`-th open cell.
private def cell (K j : ℕ) : Set unitInterval := {x | |(x : ℝ) - centre K j| < 1 / (2 * K)}

-- The cells are measurable.
private theorem measurableSet_cell (K j : ℕ) : MeasurableSet (cell K j) :=
  measurableSet_lt (by fun_prop) measurable_const

-- The bump is at least `1/2`.
private theorem bump_ge (L : ℝ) (K j : ℕ) (x : ℝ) : 1 / 2 ≤ bump L K j x := by
  unfold bump; linarith [le_max_left 0 (L / (2 * K) - L * |x - centre K j|)]

-- The bump is at most `1/2 + L/(2K)`.
private theorem bump_le {L : ℝ} (hL : 0 ≤ L) (K j : ℕ) (x : ℝ) :
    bump L K j x ≤ 1 / 2 + L / (2 * K) := by
  unfold bump
  have h1 : L / (2 * K) - L * |x - centre K j| ≤ L / (2 * K) := by
    have := mul_nonneg hL (abs_nonneg (x - centre K j)); linarith
  have h2 : (0 : ℝ) ≤ L / (2 * K) := by positivity
  linarith [max_le h2 h1]

-- Outside its cell the bump is `1/2`.
private theorem bump_of_notMem {L : ℝ} (hL : 0 ≤ L) {K j : ℕ}
    {x : unitInterval} (hx : x ∉ cell K j) : bump L K j x = 1 / 2 := by
  unfold bump
  simp only [cell, Set.mem_ofPred_eq, not_lt] at hx
  have : L / (2 * K) - L * |(x : ℝ) - centre K j| ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hx hL
    have e : L * (1 / (2 * K)) = L / (2 * K) := by ring
    linarith
  rw [max_eq_left this, add_zero]

-- At the centre of its cell the bump is `1/2 + L/(2K)`.
private theorem bump_centre {L : ℝ} (hL : 0 ≤ L) (K j : ℕ) :
    bump L K j (centre K j) = 1 / 2 + L / (2 * K) := by
  unfold bump
  rw [sub_self, abs_zero, mul_zero, sub_zero, max_eq_right (by positivity)]

-- The bump is `L`-Lipschitz.
private theorem abs_bump_sub_le (L : ℝ) (hL : 0 ≤ L) (K j : ℕ) (x y : ℝ) :
    |bump L K j x - bump L K j y| ≤ L * |x - y| := by
  unfold bump
  rw [add_sub_add_left_eq_sub, max_comm (0 : ℝ), max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left ?_ hL
  have := abs_abs_sub_abs_le_abs_sub (y - centre K j) (x - centre K j)
  rwa [sub_sub_sub_cancel_right, abs_sub_comm y x] at this

-- The centres are in `[0, 1]`.
private theorem centre_mem {K j : ℕ} (hj : j < K) : centre K j ∈ Set.Icc (0 : ℝ) 1 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
  unfold centre
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

-- Two different cells are disjoint.
private theorem notMem_cell_of_mem {K j j' : ℕ} (hjj : j ≠ j') {x : unitInterval}
    (hx : x ∈ cell K j) : x ∉ cell K j' := by
  intro hx'
  simp only [cell, Set.mem_ofPred_eq] at hx hx'
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [CharP.cast_eq_zero, mul_zero, div_zero] at hx
    exact absurd hx (not_lt.2 (abs_nonneg _))
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 1 / (K : ℝ) ≤ |centre K j - centre K j'| := by
    have e : centre K j - centre K j' = ((j : ℝ) - j') / K := by
      unfold centre; field_simp; ring
    rw [e, abs_div, abs_of_pos hKR]
    refine div_le_div_of_nonneg_right ?_ hKR.le
    rcases lt_or_gt_of_ne hjj with h | h
    · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have htri : |centre K j - centre K j'| ≤ |(x : ℝ) - centre K j| + |(x : ℝ) - centre K j'| := by
    have := abs_sub_le (centre K j) (x : ℝ) (centre K j')
    rwa [abs_sub_comm (centre K j) (x : ℝ)] at this
  have e2 : 1 / (2 * (K : ℝ)) + 1 / (2 * K) = 1 / K := by field_simp; ring
  linarith

end Bumps

/-! ### The change of measure -/

section Change

-- The bump as a probability.
private noncomputable def bumpI (L : ℝ) (K j : ℕ) (x : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (bump L K j x)

-- The bump is measurable.
private theorem measurable_bumpI (L : ℝ) (K j : ℕ) : Measurable (bumpI L K j) := by
  refine (continuous_projIcc.comp ?_).measurable
  unfold bump
  fun_prop

-- For `L/(2K) ≤ 1/4` the bump is a probability.
private theorem coe_bumpI {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hΔ : L / (2 * K) ≤ 1 / 4) (j : ℕ)
    (x : unitInterval) : (bumpI L K j x : ℝ) = bump L K j x := by
  unfold bumpI
  rw [Set.projIcc_of_mem]
  constructor
  · linarith [bump_ge L K j x]
  · linarith [bump_le hL K j x]

-- The probability `1/2`.
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- The number of rounds that evaluate a point of the `j`-th cell.
private noncomputable def visits (K j : ℕ) {n : ℕ}
    (h : OptimisticOptimization.History unitInterval n) : ℝ :=
  ∑ t, (cell K j).indicator 1 (h t).1

-- The number of visits is measurable.
private theorem measurable_visits (K j n : ℕ) :
    Measurable (visits K j (n := n)) :=
  Finset.measurable_sum _ fun t _ ↦
    (measurable_one.indicator (measurableSet_cell K j)).comp (measurable_pi_apply t).fst

-- The number of visits is nonnegative.
private theorem visits_nonneg (K j : ℕ) {n : ℕ}
    (h : OptimisticOptimization.History unitInterval n) : 0 ≤ visits K j h :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

-- The number of visits is at most the number of rounds.
private theorem visits_le (K j : ℕ) {n : ℕ}
    (h : OptimisticOptimization.History unitInterval n) : visits K j h ≤ n := by
  calc visits K j h ≤ ∑ _t : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    _ = n := by simp

-- The cells are disjoint: the visits of the `K` cells add up to at most `n`.
private theorem sum_visits_le (K : ℕ) {n : ℕ}
    (h : OptimisticOptimization.History unitInterval n) : ∑ j : Fin K, visits K j h ≤ n := by
  unfold visits
  rw [Finset.sum_comm]
  calc ∑ t : Fin n, ∑ j : Fin K, (cell K j).indicator (1 : unitInterval → ℝ) (h t).1
      ≤ ∑ _t : Fin n, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        by_cases hx : ∃ j : Fin K, (h t).1 ∈ cell K j
        · obtain ⟨j, hj⟩ := hx
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro j' _ hj'
            have : (h t).1 ∉ cell K j' :=
              notMem_cell_of_mem (fun e ↦ hj' (Fin.ext e).symm) hj
            simp [this]
          · simp
        · push Not at hx
          simp [hx]
    _ = n := by simp

-- With `K` cells, `2L ≤ K`, `8L²n ≤ K³` and `K ≥ 10`, one of the bumps gives the strategy
-- expected pseudo-regret at least `Ln/(16K)`.
private theorem exists_bump_regret_ge {L : ℝ} (hL : 0 < L) {n K : ℕ} (hn : 0 < n)
    (hK10 : 10 ≤ K) (hLK : 2 * L ≤ K) (hK3 : 8 * L ^ 2 * n ≤ (K : ℝ) ^ 3)
    (π : Strategy unitInterval) :
    ∃ j < K, L * n / (16 * K) ≤ ∫ h, pseudoRegret (bernEval (bumpI L K j)
      (measurable_bumpI L K j)) n h ∂interaction (bernEval (bumpI L K j)
        (measurable_bumpI L K j)) π n := by
  have hKR : (10 : ℝ) ≤ K := by exact_mod_cast hK10
  have hK0 : (0 : ℝ) < K := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have : NeZero K := ⟨by omega⟩
  set Δ := L / (2 * K) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  have hΔ4 : Δ ≤ 1 / 4 := by
    rw [hΔ, div_le_iff₀ (by positivity)]; linarith
  set ν0 := bernEval (fun _ ↦ half) measurable_const with hν0
  set P := interaction ν0 π n with hP
  have hvint : ∀ j, Integrable (visits K j (n := n)) P := fun j ↦
    (integrable_const (n : ℝ)).mono' (measurable_visits K j n).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (visits_nonneg K j h)]; exact visits_le K j h)
  -- A cell visited at most `n/K` times on average under the flat function.
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin K)),
      ∫ h, visits K j h ∂P ≤ (n : ℝ) / K := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    have e : ∑ j : Fin K, ∫ h, visits K j h ∂P = ∫ h, ∑ j : Fin K, visits K j h ∂P :=
      (integral_finsetSum (Finset.univ : Finset (Fin K))
        (f := fun (j : Fin K) h ↦ visits K j h) fun j _ ↦ hvint j).symm
    rw [e]
    calc ∫ h, ∑ j : Fin K, visits K j h ∂P ≤ ∫ _h, (n : ℝ) ∂P :=
          integral_mono (integrable_finsetSum _ fun j _ ↦ hvint j) (integrable_const _)
            fun h ↦ sum_visits_le K h
      _ = ∑ _j : Fin K, (n : ℝ) / K := by
          simp only [integral_const, probReal_univ, one_smul, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
  refine ⟨j, j.2, ?_⟩
  set ν := bernEval (bumpI L K j) (measurable_bumpI L K j) with hν
  set Q := interaction ν π n with hQ
  have hcoe := coe_bumpI hL.le hΔ4 (K := K) j
  -- The expected number of visits as a sum of probabilities.
  have hvis : ∫ h, visits K j h ∂P = ∑ t : Fin n, P.real {h | (h t).1 ∈ cell K j} := by
    unfold visits
    have hi : ∀ t : Fin n, Integrable (fun h : OptimisticOptimization.History unitInterval n ↦
        (cell K j).indicator (1 : unitInterval → ℝ) (h t).1) P := fun t ↦
      (integrable_const (1 : ℝ)).mono' (((measurable_one.indicator
        (measurableSet_cell K j)).comp (measurable_pi_apply t).fst).aestronglyMeasurable)
        (ae_of_all _ fun h ↦ by
          by_cases hx : (h t).1 ∈ cell K j <;> simp [hx])
    rw [integral_finsetSum _ fun t _ ↦ hi t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hs : MeasurableSet {h : OptimisticOptimization.History unitInterval n |
        (h t).1 ∈ cell K j} := (measurable_pi_apply t).fst (measurableSet_cell K j)
    rw [← integral_indicator_one hs]
    rfl
  -- The relative entropy between the two interactions.
  have hKL : InformationTheory.klDiv P Q ≤ ENNReal.ofReal (1 / 12) := by
    rw [hP, hQ, klDiv_interaction_eq]
    have hpt : ∀ x : unitInterval, InformationTheory.klDiv (ν0 x) (ν x) ≤
        (cell K j).indicator (fun _ ↦ ENNReal.ofReal (8 / 3 * Δ ^ 2)) x := by
      intro x
      by_cases hx : x ∈ cell K j
      · rw [Set.indicator_of_mem hx, hν0, hν, bernEval_apply, bernEval_apply]
        refine (klDiv_half_le (bumpI L K j x) (by rw [hcoe]; exact bump_ge L K j x)
          (by rw [hcoe]; linarith [bump_le hL.le K j x])).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := bump_ge L K j x
        have h2 := bump_le hL.le K j x
        rw [hcoe]
        have : (bump L K j x - 1 / 2) ^ 2 ≤ Δ ^ 2 := by
          apply pow_le_pow_left₀ (by linarith); linarith
        linarith
      · rw [Set.indicator_of_notMem hx, nonpos_iff_eq_zero, hν0, hν, bernEval_apply,
          bernEval_apply]
        have : bumpI L K j x = half := by
          apply Subtype.ext
          rw [hcoe, bump_of_notMem hL.le hx]
          rfl
        rw [this]
        exact InformationTheory.klDiv_self _
    calc ∑ t : Fin n, ∫⁻ p, InformationTheory.klDiv (ν0 p.2) (ν p.2)
          ∂(interaction ν0 π t ⊗ₘ π.kernel t)
        ≤ ∑ t : Fin n, ∫⁻ p, (cell K j).indicator (fun _ ↦ ENNReal.ofReal (8 / 3 * Δ ^ 2)) p.2
          ∂(interaction ν0 π t ⊗ₘ π.kernel t) :=
          Finset.sum_le_sum fun t _ ↦ lintegral_mono fun p ↦ hpt p.2
      _ = ∑ t : Fin n, ENNReal.ofReal (8 / 3 * Δ ^ 2) * P {h | (h t).1 ∈ cell K j} := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hs : MeasurableSet {p : OptimisticOptimization.History unitInterval t ×
              unitInterval | p.2 ∈ cell K j} := measurable_snd (measurableSet_cell K j)
          have e : (fun p : OptimisticOptimization.History unitInterval t × unitInterval ↦
              (cell K j).indicator (fun _ ↦ ENNReal.ofReal (8 / 3 * Δ ^ 2)) p.2) =
              {p | p.2 ∈ cell K j}.indicator (fun _ ↦ ENNReal.ofReal (8 / 3 * Δ ^ 2)) := by
            funext p; by_cases hp : p.2 ∈ cell K j <;> simp [hp]
          rw [e, lintegral_indicator_const hs, ← map_take_point_interaction,
            Measure.map_apply (OptimisticOptimization.History.measurable_take_point t) hs]
          rfl
      _ = ENNReal.ofReal (8 / 3 * Δ ^ 2 * ∫ h, visits K j h ∂P) := by
          rw [← Finset.mul_sum, hvis, ENNReal.ofReal_mul (p := 8 / 3 * Δ ^ 2)
            (q := ∑ t : Fin n, P.real {h | (h t).1 ∈ cell K j}) (by positivity)]
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ measureReal_nonneg]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (1 / 12) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 8 / 3 * Δ ^ 2 * ∫ h, visits K j h ∂P ≤ 8 / 3 * Δ ^ 2 * (n / K) :=
                mul_le_mul_of_nonneg_left hj (by positivity)
            _ = 2 / 3 * (L ^ 2 * n) / K ^ 3 := by rw [hΔ]; field_simp; ring
            _ ≤ 1 / 12 := by
                rw [div_le_iff₀ (by positivity)]; linarith
  -- The event of few visits, and the Bretagnolle–Huber inequality.
  set A := {h : OptimisticOptimization.History unitInterval n | (n : ℝ) / 2 < visits K j h}
    with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (measurable_visits K j n)
  have hBH := InformationTheory.inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl P Q hAm
  have hexp : ENNReal.ofReal (Real.exp (-(1 / 12))) ≤
      EReal.exp (-(InformationTheory.klDiv P Q : EReal)) := by
    rw [← EReal.exp_coe]
    refine EReal.exp_monotone ?_
    have h1 : (InformationTheory.klDiv P Q : EReal) ≤ ((1 / 12 : ℝ) : EReal) := by
      have := EReal.coe_ennreal_le_coe_ennreal_iff.2 hKL
      rwa [EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)] at this
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.2 h1
  have hBHr : Real.exp (-(1 / 12)) / 2 ≤ P.real A + Q.real Aᶜ := by
    have h : 2⁻¹ * ENNReal.ofReal (Real.exp (-(1 / 12))) ≤ P A + Q Aᶜ :=
      (by gcongr : 2⁻¹ * ENNReal.ofReal (Real.exp (-(1 / 12))) ≤
        2⁻¹ * EReal.exp (-(InformationTheory.klDiv P Q : EReal))).trans hBH
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      at h'
    rw [measureReal_def, measureReal_def]
    linarith
  -- Markov's inequality under the flat function.
  have hPA : P.real A ≤ 2 / K := by
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun h ↦ visits_nonneg K j h)
      (hvint j) ((n : ℝ) / 2)
    have hsub : P.real A ≤ P.real {h | (n : ℝ) / 2 ≤ visits K j h} :=
      measureReal_mono (fun h (hh : (n : ℝ) / 2 < visits K j h) ↦
        show (n : ℝ) / 2 ≤ visits K j h from hh.le) (measure_ne_top _ _)
    have : (n : ℝ) / 2 * P.real A ≤ n / K := by
      nlinarith [mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ n / 2 by positivity)]
    rw [le_div_iff₀ hK0]
    have e : (n : ℝ) / 2 * P.real A * (2 * K / n) = P.real A * K := by field_simp
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 * K / n by positivity)
    rw [e, show (n : ℝ) / K * (2 * K / n) = 2 by field_simp] at this
    linarith
  have hexp' : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12)) := by
    have := Real.add_one_le_exp (-(1 / 12 : ℝ)); linarith
  have hQA : (1 / 4 : ℝ) ≤ Q.real Aᶜ := by
    have : 2 / (K : ℝ) ≤ 1 / 5 := by rw [div_le_iff₀ hK0]; linarith
    linarith
  -- The pseudo-regret under the bump.
  have hmean : ∀ x, meanPayoff ν x = bump L K j x := fun x ↦ by
    rw [hν, meanPayoff_bernEval, hcoe]
  have hbest : bestMeanPayoff ν = 1 / 2 + Δ := by
    have hc := centre_mem j.2
    refine le_antisymm (ciSup_le fun x ↦ by rw [hmean]; exact bump_le hL.le K j x) ?_
    refine le_ciSup_of_le (bddAbove_range_meanPayoff ν) ⟨centre K j, hc⟩ ?_
    rw [hmean, bump_centre hL.le]
  have hpath : ∀ h, Δ * (n / 2) * Aᶜ.indicator 1 h ≤ pseudoRegret ν n h := by
    intro h
    rw [pseudoRegret_eq_sum, hbest]
    have hle : Δ * (n - visits K j h) ≤ ∑ t : Fin n, (1 / 2 + Δ - meanPayoff ν (h t).1) := by
      unfold visits
      rw [mul_sub, Finset.mul_sum]
      have e : Δ * (n : ℝ) = ∑ _t : Fin n, Δ := by simp; ring
      rw [e, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [hmean]
      by_cases hx : (h t).1 ∈ cell K j
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one, sub_self]
        linarith [bump_le hL.le K j (h t).1]
      · simp only [Set.indicator_of_notMem hx, mul_zero, sub_zero]
        rw [bump_of_notMem hL.le hx]
        linarith
    by_cases hh : h ∈ Aᶜ
    · simp only [Set.indicator_of_mem hh, Pi.one_apply, mul_one]
      have : visits K j h ≤ n / 2 := by simpa [hA] using hh
      nlinarith
    · simp only [Set.indicator_of_notMem hh, mul_zero]
      have := visits_le K j h
      nlinarith
  have hRint : Integrable (pseudoRegret ν n) Q :=
    (integrable_const (n : ℝ)).mono' (measurable_pseudoRegret ν n).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (pseudoRegret_nonneg ν h)]
        rw [pseudoRegret]
        have h1 := (bestMeanPayoff_mem_Icc ν).2
        have h2 : 0 ≤ ∑ t : Fin n, meanPayoff ν (h t).1 :=
          Finset.sum_nonneg fun t _ ↦ meanPayoff_nonneg ν _
        nlinarith)
  calc L * n / (16 * K) = Δ * (n / 2) * (1 / 4) := by rw [hΔ]; field_simp; ring
    _ ≤ Δ * (n / 2) * Q.real Aᶜ := mul_le_mul_of_nonneg_left hQA (by positivity)
    _ = ∫ h, Δ * (n / 2) * Aᶜ.indicator 1 h ∂Q := by
        rw [integral_const_mul, integral_indicator_one hAm.compl]
    _ ≤ ∫ h, pseudoRegret ν n h ∂Q :=
        integral_mono (((integrable_const (1 : ℝ)).indicator hAm.compl).const_mul _) hRint hpath

end Change

/-- **For $L > 0$, $n \ge L$ and $L^2 n \ge 125$, every strategy has expected pseudo-regret at least
$L^{1/3} n^{2/3} / 48$ on some $L$-Lipschitz Bernoulli bandit on $[0, 1]$.** Let $L > 0$ and let $n$
be a number of rounds with $n \ge L$ and $L^2 n \ge 125$. Consider a strategy that, at each round
$t = 1, \dots, n$, chooses a point $X_t \in [0, 1]$ at random, with a law that may depend on the
earlier points and rewards. There is a function $f : [0, 1] \to [1/4, 3/4]$ with $|f(x) - f(y)| \le
L |x - y|$ for all $x, y$ such that, when an evaluation at $x$ returns the reward $1$ with
probability $f(x)$ and $0$ otherwise (so that its mean is $f(x)$), the pseudo-regret $n \sup f -
\sum_{t=1}^{n} f(X_t)$ is integrable and its expectation is at least $L^{1/3} n^{2/3} / 48$.

Source: for a fixed Lipschitz constant, a lower bound of order $n^{2/3}$ on the regret of every
algorithm for continuum-armed bandits with a Lipschitz mean on $[0, 1]$ is known: R. Kleinberg,
*Nearly Tight Bounds for the Continuum-Armed Bandit Problem*, Advances in Neural Information
Processing Systems 17 (NIPS 2004) (not read; unverified). Derived here: the dependence on $L$, the
constant $1/48$ and the conditions on $n$, with their proof. -/
theorem exists_lipschitz_pseudoRegret_ge {L : ℝ} (hL0 : 0 < L) {n : ℕ} (hLn : L ≤ n)
    (hn : 125 ≤ L ^ 2 * n) (π : Strategy unitInterval) :
    ∃ (f : unitInterval → unitInterval) (ν : NoisyEvaluations unitInterval),
      (∀ x, ν x = bernoulliMeasure 1 0 (f x)) ∧ (∀ x, meanPayoff ν x = f x) ∧
      (∀ x y, |(f x : ℝ) - f y| ≤ L * |(x : ℝ) - y|) ∧
      (∀ x, (f x : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧
      Integrable (pseudoRegret ν n) (interaction ν π n) ∧
      L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / 48 ≤
        ∫ h, pseudoRegret ν n h ∂interaction ν π n := by
  have hn0 : (0 : ℝ) < n := hL0.trans_le hLn
  -- `u = (L²n)^{1/3} = L^{2/3} n^{1/3}`, with `u³ = L²n`, `u ≥ 5` and `u ≥ L`.
  set u := (L ^ 2 * n) ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = L ^ 2 * n := by
    rw [hu, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hu5 : 5 ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 3 < 5 ^ 3 := by gcongr
    linarith
  have huL : L ≤ u := by
    by_contra h
    push Not at h
    have h1 : u ^ 3 < L ^ 3 := by gcongr
    have h2 := mul_le_mul_of_nonneg_left hLn (sq_nonneg L)
    nlinarith
  have hsplit : L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * u = L * n := by
    rw [hu, Real.mul_rpow (by positivity) hn0.le, show L ^ 2 = L ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hL0.le]
    calc L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (L ^ (2 * (1 / 3) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
        = (L ^ (1 / 3 : ℝ) * L ^ (2 * (1 / 3) : ℝ)) *
            ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = L ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hn0]; norm_num
      _ = L * n := by rw [Real.rpow_one, Real.rpow_one]
  -- The number of cells `K = ⌈2u⌉`.
  set K := ⌈2 * u⌉₊ with hK
  have hK1 : 2 * u ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 3 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * u by positivity)
    linarith
  have hK10 : 10 ≤ K := by
    have : (10 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hK3 : 8 * L ^ 2 * n ≤ (K : ℝ) ^ 3 := by
    have : (2 * u) ^ 3 ≤ (K : ℝ) ^ 3 := by gcongr
    nlinarith
  obtain ⟨j, hj, hreg⟩ := exists_bump_regret_ge hL0 (by exact_mod_cast hn0) hK10 (by linarith) hK3 π
  have hK0 : (0 : ℝ) < K := by linarith
  have hΔ4 : L / (2 * K) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hcoe := coe_bumpI hL0.le hΔ4 (K := K) j
  refine ⟨bumpI L K j, bernEval (bumpI L K j) (measurable_bumpI L K j), fun x ↦ rfl,
    meanPayoff_bernEval _ _, fun x y ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · rw [hcoe, hcoe]; exact abs_bump_sub_le L hL0.le K j x y
  · rw [hcoe]
    constructor
    · linarith [bump_ge L K j x]
    · linarith [bump_le hL0.le K j x]
  · set ν := bernEval (bumpI L K j) (measurable_bumpI L K j)
    exact (integrable_const (n : ℝ)).mono' (measurable_pseudoRegret ν n).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (pseudoRegret_nonneg ν h), pseudoRegret]
        have h1 := (bestMeanPayoff_mem_Icc ν).2
        have h2 : 0 ≤ ∑ t : Fin n, meanPayoff ν (h t).1 :=
          Finset.sum_nonneg fun t _ ↦ meanPayoff_nonneg ν _
        nlinarith)
  · refine le_trans ?_ hreg
    rw [div_le_div_iff₀ (by norm_num) (by positivity), ← hsplit]
    have hA : 0 ≤ L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hK2 hA]

/-! ### The upper bound -/

section Upper

-- Every point of `[0, 1]` is within `1/(2K)` of the centre of one of `K` cells.
private theorem exists_centre_near {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i : Fin K, |x - centre K i| ≤ 1 / (2 * K) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  set m := min ⌊x * K⌋₊ (K - 1) with hm
  have hmK : m < K := by omega
  refine ⟨⟨m, hmK⟩, ?_⟩
  simp only
  have hxK0 : 0 ≤ x * K := mul_nonneg hx.1 hKR.le
  have hfl := Nat.floor_le hxK0
  have hfl2 := Nat.lt_floor_add_one (x * K)
  unfold centre
  rw [show x - (2 * ((m : ℕ) : ℝ) + 1) / (2 * K) = (2 * (x * K) - (2 * m + 1)) / (2 * K) by
      field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K),
    div_le_div_iff_of_pos_right (by positivity), abs_le]
  rcases le_total ⌊x * K⌋₊ (K - 1) with h | h
  · have e : m = ⌊x * K⌋₊ := min_eq_left h
    rw [e]
    constructor <;> linarith
  · have e : m = K - 1 := min_eq_right h
    have hK1 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK]; simp
    rw [e, hK1]
    have hx1 : x * K ≤ K := by nlinarith [hx.2]
    have hlow : (K : ℝ) - 1 ≤ x * K := by
      have : ((K - 1 : ℕ) : ℝ) ≤ ⌊x * K⌋₊ := by exact_mod_cast h
      linarith
    constructor <;> linarith

-- The arithmetic of the upper bound:
-- `nL/(2K) + 8√(nK log n) + 3K ≤ 18 L^{1/3} n^{2/3} (log n)^{1/3}`.
private theorem arith_upper {L : ℝ} (hL0 : 0 < L) {n K : ℕ} (hn : 3 ≤ n)
    (hL : Real.log n ≤ L ^ 2 * n) (hLn : L ≤ n)
    (hK : K = ⌈(L ^ 2 * n / Real.log n) ^ (1 / 3 : ℝ)⌉₊) :
    n * (L / (2 * K)) + (8 * √(n * K * Real.log n) + 3 * K) ≤
      18 * L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : 0 < Real.log n := by linarith
  set l := Real.log n with hl
  set v := (L ^ 2 * n / l) ^ (1 / 3 : ℝ) with hv
  set T := L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * l ^ (1 / 3 : ℝ) with hT
  have hv0 : 0 < v := Real.rpow_pos_of_pos (by positivity) _
  have hT0 : 0 < T := by positivity
  have hv3 : v ^ 3 = L ^ 2 * n / l := by
    rw [hv, ← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hcube : ∀ x : ℝ, 0 ≤ x → ∀ a : ℝ, (x ^ (a / 3)) ^ 3 = x ^ a := fun x hx a ↦ by
    rw [← Real.rpow_mul_natCast hx]; congr 1; push_cast; ring
  have hT3 : T ^ 3 = L * n ^ 2 * l := by
    rw [hT, mul_pow, mul_pow, hcube L hL0.le 1, hcube n hn0.le 2, hcube l hl0.le 1,
      Real.rpow_one, Real.rpow_one]
    norm_cast
  have hvT : v * T = L * n := by
    have h3 : (v * T) ^ 3 = (L * n) ^ 3 := by
      rw [mul_pow, hv3, hT3]; field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).1 h3
  have hv1 : 1 ≤ v := by
    by_contra h
    push Not at h
    have h3 : v ^ 3 < 1 := pow_lt_one₀ hv0.le h (by norm_num)
    rw [hv3, div_lt_one hl0] at h3
    linarith
  -- `v ≤ T`, from `L ≤ n (log n)²`.
  have hvT2 : v ≤ T := by
    have h6 : v ^ 6 ≤ (L * n) ^ 3 := by
      have e : v ^ 6 = (v ^ 3) ^ 2 := by ring
      rw [e, hv3, div_pow, div_le_iff₀ (by positivity)]
      have : L ≤ n * l ^ 2 :=
        hLn.trans (le_mul_of_one_le_right hn0.le (by nlinarith))
      have h4 : L ^ 4 * n ^ 2 ≤ L ^ 3 * n ^ 3 * l ^ 2 := by
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ L ^ 3 * n ^ 2 by positivity)
        nlinarith
      nlinarith
    have h2 : v ^ 2 ≤ L * n := by
      have e : v ^ 6 = (v ^ 2) ^ 3 := by ring
      rw [e] at h6
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h6
    nlinarith
  have hKv : v ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * v := by
    rw [hK]; have := Nat.ceil_lt_add_one hv0.le; linarith
  have hK0 : (0 : ℝ) < K := by linarith
  -- The three terms.
  have t1 : n * (L / (2 * K)) ≤ T / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hKv hT0.le]
  have t2 : √(n * K * l) ≤ √2 * T := by
    have h1 : (n : ℝ) * K * l ≤ 2 * T ^ 2 := by
      have e : 2 * T ^ 2 = 2 * (n * v * l) := by
        have : T ^ 2 * v ^ 2 = (n * v * l) * v ^ 2 := by
          have h : v ^ 2 * T ^ 2 = (L * n) ^ 2 := by rw [← mul_pow, hvT]
          have : n * v * l * v ^ 2 = n * l * v ^ 3 := by ring
          rw [this, hv3]; field_simp; nlinarith
        have hv2 : v ^ 2 ≠ 0 := by positivity
        exact congrArg (2 * ·) (mul_right_cancel₀ hv2 this)
      rw [e]
      have := mul_le_mul_of_nonneg_left hK2 (show (0 : ℝ) ≤ n * l by positivity)
      nlinarith
    calc √(n * K * l) ≤ √(2 * T ^ 2) := Real.sqrt_le_sqrt h1
      _ = √2 * T := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT0.le]
  have hs2 : √2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have t3 : 3 * (K : ℝ) ≤ 6 * T := by linarith
  nlinarith

-- For `L ≥ n` the bound is at least `n`.
private theorem le_of_le_lipschitz {L : ℝ} {n : ℕ} (hn : 3 ≤ n) (hLn : (n : ℝ) ≤ L) :
    (n : ℝ) ≤ 18 * L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hn0.le hLn (by norm_num)
  have h2 : 1 ≤ Real.log n ^ (1 / 3 : ℝ) := Real.one_le_rpow hl1 (by norm_num)
  have h3 : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn0]
    norm_num
  have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h5 : (n : ℝ) ≤ L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
    h3.le.trans (mul_le_mul_of_nonneg_right h1 h4)
  nlinarith [mul_le_mul h5 h2 zero_le_one (hn0.le.trans h5)]

/-- **For $L > 0$, $n \ge 3$ and $L^2 n \ge \log n$, UCB on a grid of $[0, 1]$ has expected regret
at most $18 L^{1/3} n^{2/3} (\log n)^{1/3}$ for an $L$-Lipschitz mean with values in $[0, 1]$ and
$1$-sub-Gaussian rewards.** Let $L > 0$, let $n \ge 3$ be a number of rounds with $L^2 n \ge \log
n$, and let $K = \lceil (L^2 n / \log n)^{1/3} \rceil$. Let $f$ be a real function with values in
$[0, 1]$ on $[0, 1]$ and with $|f(x) - f(y)| \le L |x - y|$ for all $x, y \in [0, 1]$. Consider the
bandit with $K$ arms $i = 0, \dots, K - 1$, arm $i$ being the centre $c_i = (2i + 1)/(2K)$ of the
$i$-th of $K$ cells of length $1/K$, whose rewards have mean $f(c_i)$ and are $1$-sub-Gaussian:
$E[e^{\lambda (Y - f(c_i))}] \le e^{\lambda^2 / 2}$ for every real $\lambda$. Play UCB with
confidence parameter $\delta = 1/n^2$ for $n$ rounds, and let $A_t$ be the arm of round $t$. Then
the regret with respect to the best point of $[0, 1]$, $$R = \sum_{t=1}^{n} \Big(\sup_{x \in [0, 1]}
f(x) - f(c_{A_t})\Big),$$ is integrable and $E[R] \le 18 L^{1/3} n^{2/3} (\log n)^{1/3}$, with the
natural logarithm.

Source: for a fixed Lipschitz constant, an upper bound of order $n^{2/3} (\log n)^{1/3}$ for an
index algorithm run on a uniform grid of $[0, 1]$ is known: R. Kleinberg, *Nearly Tight Bounds for
the Continuum-Armed Bandit Problem*, Advances in Neural Information Processing Systems 17
(NIPS 2004) (not read; unverified). Derived here: the dependence on $L$, the size of the grid, the
constant $18$ and the conditions on $n$, with their proof. -/
theorem ucb_grid_regret_le {L : ℝ} (hL0 : 0 < L) {n K : ℕ} (hn : 3 ≤ n)
    (hL : Real.log n ≤ L ^ 2 * n) (hK : K = ⌈(L ^ 2 * n / Real.log n) ^ (1 / 3 : ℝ)⌉₊) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hf01 : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) (ν : StochasticBandit K)
    (hmean : ∀ i : Fin K, ν.mean i = f ((2 * i + 1) / (2 * K)))
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i)) :
    ∃ _ : NeZero K,
      let R : History K n → ℝ := fun h ↦
        ∑ t, ((⨆ x : Set.Icc (0 : ℝ) 1, f x) - f ((2 * (h t).1 + 1) / (2 * K)))
      Integrable R (canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n) ∧
        ∫ h, R h ∂canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n ≤
          18 * L ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) := by
  -- the grid is not empty
  have hK0 : 0 < K := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have h2 := Real.log_pos h1
    rw [hK, Nat.ceil_pos]
    positivity
  have : NeZero K := ⟨hK0.ne'⟩
  refine ⟨this, ?_⟩
  intro R
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  set P := canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n with hP
  set fs := ⨆ x : Set.Icc (0 : ℝ) 1, f x with hfs
  set g : Fin K → ℝ := fun i ↦ fs - f ((2 * (i : ℝ) + 1) / (2 * K)) with hg
  have hmean' : ∀ i : Fin K, ν.mean i = f (centre K i) := hmean
  have hRe : R = fun h ↦ ∑ i, (pullCount i h : ℝ) * g i :=
    funext fun h ↦ sum_comp_fst_eq_sum_pullCount_mul g h
  have hint : ∀ i, Integrable (fun h ↦ (pullCount i h : ℝ) * g i) P := fun i ↦
    (integrable_pullCount P i).mul_const _
  have hRi : Integrable R P := by
    rw [hRe]
    exact integrable_finsetSum _ fun i _ ↦ hint i
  refine ⟨hRi, ?_⟩
  rcases lt_or_ge (n : ℝ) L with hLn | hLn
  · -- the regret is at most `n`, because every gap is at most `1`
    have hfs1 : fs ≤ 1 := ciSup_le fun x ↦ (hf01 x x.2).2
    have hRle : ∀ h, R h ≤ n := fun h ↦ by
      calc R h ≤ ∑ _t : Fin n, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have h0 : 0 ≤ f ((2 * ((h t).1 : ℝ) + 1) / (2 * K)) :=
              (hf01 _ (centre_mem (h t).1.2)).1
            linarith
        _ = n := by simp
    calc ∫ h, R h ∂P ≤ ∫ _h, (n : ℝ) ∂P := integral_mono hRi (integrable_const _) hRle
      _ = n := by simp
      _ ≤ _ := le_of_le_lipschitz hn hLn.le
  have hfin : ν.HasFiniteMeans := fun i ↦ by
    exact ((hν i).integrable.add (integrable_const (ν.mean i))).congr
      (ae_of_all _ fun x ↦ by simp)
  have hsumT : ∑ i, ∫ h, (pullCount i h : ℝ) ∂P = n := by
    rw [← integral_finsetSum _ fun i _ ↦ integrable_pullCount P i]
    simp_rw [← Nat.cast_sum, sum_pullCount]
    simp
  -- The integral of `R`: the discretization plus the regret of UCB on the centres.
  have hRint : ∫ h, R h ∂P = n * (fs - ν.maxMean) + regret ν (ucb (1 / (n : ℝ) ^ 2)) n := by
    rw [hRe, integral_finsetSum _ fun i _ ↦ hint i,
      regret_eq_sum_sub_mul_integral_pullCount ν _ hfin]
    have e : ∀ i, ∫ h, (pullCount i h : ℝ) * g i ∂P = (∫ h, (pullCount i h : ℝ) ∂P) *
        (fs - ν.maxMean) + (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂P := by
      intro i
      rw [integral_mul_const, hg]
      simp only
      rw [show f ((2 * ((i : ℕ) : ℝ) + 1) / (2 * K)) = ν.mean i from (hmean' i).symm]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_add_distrib, ← Finset.sum_mul, hsumT]
  -- The discretization error.
  have hdisc : fs - ν.maxMean ≤ L / (2 * K) := by
    have : fs ≤ ν.maxMean + L / (2 * K) := by
      refine ciSup_le fun x ↦ ?_
      obtain ⟨i, hi⟩ := exists_centre_near hK0 x.2
      have hc := centre_mem i.2
      have h1 := hf x x.2 _ hc
      have h2 := mul_le_mul_of_nonneg_left hi (show 0 ≤ L by linarith)
      have h3 := ν.mean_le_maxMean i
      rw [hmean'] at h3
      have e : L * (1 / (2 * K)) = L / (2 * K) := by ring
      linarith [le_abs_self (f x - f (centre K i))]
    linarith
  -- The gaps are at most `1`.
  have hgaps : ∑ i, (ν.maxMean - ν.mean i) ≤ K := by
    obtain ⟨b, hb⟩ := ν.exists_mean_eq_maxMean
    calc ∑ i, (ν.maxMean - ν.mean i) ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [← hb, hmean', hmean']
          linarith [(hf01 _ (centre_mem b.2)).2, (hf01 _ (centre_mem i.2)).1]
      _ = K := by simp
  have hucb := regret_ucb_le_sqrt hν n
  have harith := arith_upper hL0 hn hL hLn hK
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hRint]
  nlinarith [mul_le_mul_of_nonneg_left hdisc hn0]

end Upper

end Cslib.MachineLearning.Bandit
