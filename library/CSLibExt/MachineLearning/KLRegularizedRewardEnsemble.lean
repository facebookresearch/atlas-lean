/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.Analysis.Convex.ConstrainedOptimization
import CSLibExt.MachineLearning.KLRegularizedSensitivity
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# KL-regularized reward maximization for the worst of several reward models

To avoid exploiting the errors of one reward model, a policy can be optimized for the worst of
`m` reward models `r_1, …, r_m`, with a relative-entropy penalty: at a prompt `x`, a response
distribution `δ` has the objective

`W(δ) = min_j ∑ y, δ(y) r_j(x, y) - β KL(δ ‖ π_ref(· | x))`.

For weights `λ` in the simplex, the mixed reward `r_λ = ∑ j, λ_j r_j` has the log-partition function
`F(λ) = β log ∑ y, π_ref(y | x) exp (r_λ(x, y) / β)` and the tilted policy `π_λ`. For a finite set
of responses, `β > 0` and `m ≥ 1`, the maximum of `W` is the minimum of `F` over the simplex, the
tilted policy of every minimizer is the unique maximizer of `W`, and the minimizers are the weights
that charge only the reward models that are the worst under their own tilted policy.

## Statement

* `ensemble_maxMin_eq_minMax`: weak duality, existence of a minimizer of `F`, the value and the
  unique maximizer of `W`, and the characterization of the minimizers of `F`.

## References

* T. Coste, U. Anwar, R. Kirk and D. Krueger, *Reward Model Ensembles Help Mitigate
  Overoptimization*, International Conference on Learning Representations (ICLR 2024)
  (arXiv:2310.02743v2) (not read; unverified).
* M. Sion, *On general minimax theorems*, Pacific Journal of Mathematics 8, 1958 (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory Finset MathlibExt.Analysis.Convex.ConstrainedOptimization

namespace Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype Y] {m : ℕ}

/-! ### The derivative of the log-partition function -/

-- The derivative of `t ↦ β log Z(λ + t d)` at `0` is `∑_j d_j E_{π_λ}[r_j]`, where `π_λ` is the
-- tilted policy of the mixed reward `∑_j λ_j r_j`.
private theorem hasDerivAt_logPartition (r : Fin m → X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : β ≠ 0) (x : X) (l d : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ β * Real.log
        (partitionFunction (fun p ↦ ∑ j, (l j + t * d j) * r j p) πref β x))
      (∑ j, d j * ∑ y, (optimalPolicy (fun p ↦ ∑ j, l j * r j p) πref β x y).toReal *
        r j (x, y)) 0 := by
  -- The rewards of the mixture along the line, as a function of the response.
  have hc : HasDerivAt (fun (t : ℝ) (y : Y) ↦ ∑ j, (l j + t * d j) * r j (x, y))
      (fun y ↦ ∑ j, d j * r j (x, y)) 0 := by
    refine hasDerivAt_pi.2 fun y ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add (l j)).mul_const (r j (x, y))
  have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasFDerivAt_mul_log_partitionFunction (fun p ↦ ∑ j, l j * r j p) πref hβ x) hc (by simp)
  refine h.congr_deriv ?_
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-! ### Objectives of mixtures -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- For a response distribution absolutely continuous with respect to `π_ref(· | x)`, the objective
-- of the mixed reward `∑_j λ_j r_j` is `∑_j λ_j E_δ[r_j] - β KL(δ ‖ π_ref(· | x))`.
private theorem promptObjective_mix (r : Fin m → X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    {δ : PMF Y} (hδ : δ.toMeasure ≪ (πref x).toMeasure) (l : Fin m → ℝ) :
    promptObjective (fun p ↦ ∑ j, l j * r j p) πref β x δ =
      ((∑ j, l j * ∑ y, (δ y).toReal * r j (x, y) -
        β * ∑ y, (δ y).toReal * Real.log ((δ y).toReal / (πref x y).toReal) : ℝ) : EReal) := by
  rw [promptObjective_eq_coe _ _ _ _ hδ]
  congr 3
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

-- The worst objective is at most the objective of every mixture of the rewards.
private theorem inf'_le_mix [NeZero m] (r : Fin m → X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) (δ : PMF Y) {l : Fin m → ℝ} (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∑ j, l j = 1) :
    univ.inf' univ_nonempty (fun j ↦ promptObjective (r j) πref β x δ) ≤
      promptObjective (fun p ↦ ∑ j, l j * r j p) πref β x δ := by
  by_cases hδ : δ.toMeasure ≪ (πref x).toMeasure
  · set a : Fin m → ℝ := fun j ↦ ∑ y, (δ y).toReal * r j (x, y) with ha
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image univ a univ_nonempty
    refine (Finset.inf'_le _ (mem_univ j0)).trans ?_
    rw [promptObjective_eq_coe _ _ _ _ hδ, promptObjective_mix r πref β x hδ]
    refine EReal.coe_le_coe_iff.2 ?_
    have : a j0 ≤ ∑ j, l j * a j := by
      calc a j0 = ∑ j, l j * a j0 := by rw [← Finset.sum_mul, hl1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hj0 j (mem_univ j)) (hl0 j)
    simp only [ha] at this
    linarith
  · refine (Finset.inf'_le _ (mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)).trans ?_
    rw [(promptObjective_eq_bot_iff _ _ hβ x δ).2 hδ]
    exact bot_le

-- If the weights charge only the worst models under their tilted policy, the worst objective of
-- that policy is `β log Z(λ)`.
private theorem inf'_optimalPolicy_eq [NeZero m] (r : Fin m → X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) (x : X) {l : Fin m → ℝ} (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∑ j, l j = 1)
    (hslack : ∀ j, 0 < l j →
      ∑ y, (optimalPolicy (fun p ↦ ∑ j, l j * r j p) πref β x y).toReal * r j (x, y) =
        univ.inf' univ_nonempty fun i ↦
          ∑ y, (optimalPolicy (fun p ↦ ∑ j, l j * r j p) πref β x y).toReal * r i (x, y)) :
    univ.inf' univ_nonempty (fun j ↦ promptObjective (r j) πref β x
        (optimalPolicy (fun p ↦ ∑ j, l j * r j p) πref β x)) =
      ((β * Real.log (partitionFunction (fun p ↦ ∑ j, l j * r j p) πref β x) : ℝ) : EReal) := by
  set π := optimalPolicy (fun p ↦ ∑ j, l j * r j p) πref β x with hπ
  set E : Fin m → ℝ := fun i ↦ ∑ y, (π y).toReal * r i (x, y) with hE
  set mE := univ.inf' univ_nonempty E with hmE
  have hac : π.toMeasure ≪ (πref x).toMeasure := by
    rw [PMF.toMeasure_absolutelyContinuous_iff]
    intro y hy
    rw [PMF.mem_support_iff] at hy ⊢
    exact fun h ↦ hy ((optimalPolicy_eq_zero_iff _ _ _ _ _).2 h)
  have hmix : ∑ j, l j * E j = mE := by
    calc ∑ j, l j * E j = ∑ j, l j * mE := Finset.sum_congr rfl fun j _ ↦ by
          rcases (hl0 j).lt_or_eq with h | h
          · have := hslack j h
            change l j * E j = l j * mE
            rw [show E j = mE from this]
          · rw [← h, zero_mul, zero_mul]
      _ = mE := by rw [← Finset.sum_mul, hl1, one_mul]
  have hval : promptObjective (fun p ↦ ∑ j, l j * r j p) πref β x π =
      ((β * Real.log (partitionFunction (fun p ↦ ∑ j, l j * r j p) πref β x) : ℝ) : EReal) :=
    (promptObjective_eq_iff _ _ hβ x π).2 rfl
  refine le_antisymm ((inf'_le_mix r πref hβ x π hl0 hl1).trans hval.le) ?_
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  rw [← hval, promptObjective_mix r πref β x hac, promptObjective_eq_coe _ _ _ _ hac]
  refine EReal.coe_le_coe_iff.2 ?_
  have h1 : mE ≤ E j := Finset.inf'_le _ (mem_univ j)
  change ∑ j, l j * E j - _ ≤ E j - _
  linarith

/-- **For a finite set of responses, $\beta > 0$ and $m \ge 1$ reward models, the policy that
maximizes the worst KL-regularized objective of the models is unique and is the tilted policy of
every mixture of them whose weights minimize the log-partition function over the simplex.** Let $Y$
be a finite set of responses, all of whose subsets are measurable, $x$ a prompt,
$\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability distribution on $Y$, $\beta > 0$, and $r_1, \dots,
r_m$ real rewards on pairs of a prompt and a response, $m \ge 1$. For a probability distribution
$\delta$ on $Y$, let $$W(\delta) = \min_j \sum_y \delta(y) r_j(x, y) - \beta \, \mathrm{KL}(\delta
\,\|\, \pi_{\mathrm{ref}}(\cdot \mid x)),$$ an extended real number. For weights $\lambda$ in
the simplex $\Delta = \{\lambda \in \mathbb{R}^m : \lambda_j \ge 0, \sum_j \lambda_j = 1\}$, let
$r_\lambda = \sum_j \lambda_j r_j$, $Z(\lambda) = \sum_y \pi_{\mathrm{ref}}(y \mid x)
\exp(r_\lambda(x, y)/\beta)$, $F(\lambda) = \beta \log Z(\lambda)$, let $\pi_\lambda(y) =
\pi_{\mathrm{ref}}(y \mid x) \exp(r_\lambda(x, y)/\beta) / Z(\lambda)$, and let $E_\lambda(j) =
\sum_y \pi_\lambda(y) r_j(x, y)$. Then:

1. $W(\delta) \le F(\lambda)$ for every $\delta$ and every $\lambda \in \Delta$;
2. $F$ has a minimizer on $\Delta$;
3. for every minimizer $\lambda^*$ of $F$ on $\Delta$: $W(\pi_{\lambda^*}) = F(\lambda^*)$,
   $\pi_{\lambda^*}$ is the only $\delta$ with $W(\delta) = F(\lambda^*)$, and $\lambda^*_j > 0$
   implies $E_{\lambda^*}(j) = \min_i E_{\lambda^*}(i)$;
4. every $\lambda \in \Delta$ such that $\lambda_j > 0$ implies
   $E_\lambda(j) = \min_i E_\lambda(i)$ minimizes $F$ on $\Delta$.

Source: T. Coste, U. Anwar, R. Kirk and D. Krueger, *Reward Model Ensembles Help Mitigate
Overoptimization*, ICLR 2024 (arXiv:2310.02743v2) (not read; unverified) is an empirical study of
reward model ensembles against overoptimization, with no theorem; its worst-case optimization takes
the minimum of the rewards of the models response by response, eq. (4), p. 4 (not read; unverified),
not the minimum of their expected rewards as $W$ does. The equality of the largest value of $W$ and
the smallest value of $F$, which items 1 to 3 give, is an instance of the minimax theorem of M.
Sion, *On general minimax theorems*, Pacific Journal of Mathematics 8, 1958 (not read; unverified),
applied to $\sum_j \lambda_j \sum_y \delta(y) r_j(x, y) - \beta\, \mathrm{KL}(\delta \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid x))$ with $\delta$ restricted to distributions supported on the
support of $\pi_{\mathrm{ref}}(\cdot \mid x)$. Derived here, with their proofs: items 1 to 4 in this
form, the uniqueness of the maximizer and the characterization of the minimizers of $F$. -/
theorem ensemble_maxMin_eq_minMax {X Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {m : ℕ} [NeZero m] (r : Fin m → X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) (x : X) :
    let W : PMF Y → EReal := fun δ ↦
      univ.inf' univ_nonempty fun j ↦ promptObjective (r j) πref β x δ
    let mix : (Fin m → ℝ) → X × Y → ℝ := fun l p ↦ ∑ j, l j * r j p
    let F : (Fin m → ℝ) → ℝ := fun l ↦ β * Real.log (partitionFunction (mix l) πref β x)
    let S : Set (Fin m → ℝ) := simplex m
    let E : (Fin m → ℝ) → Fin m → ℝ := fun l j ↦
      ∑ y, (optimalPolicy (mix l) πref β x y).toReal * r j (x, y)
    (∀ δ, ∀ l ∈ S, W δ ≤ F l) ∧ (∃ l ∈ S, IsMinOn F S l) ∧
    (∀ l ∈ S, IsMinOn F S l →
      W (optimalPolicy (mix l) πref β x) = F l ∧
      (∀ δ, W δ = F l → δ = optimalPolicy (mix l) πref β x) ∧
      ∀ j, 0 < l j → E l j = univ.inf' univ_nonempty (E l)) ∧
    ∀ l ∈ S, (∀ j, 0 < l j → E l j = univ.inf' univ_nonempty (E l)) → IsMinOn F S l := by
  intro W mix F S E
  have hweak : ∀ δ, ∀ l ∈ S, W δ ≤ F l := fun δ l hl ↦
    (inf'_le_mix r πref hβ x δ hl.1 hl.2).trans (promptObjective_le (mix l) πref hβ x δ)
  -- The vertices of the simplex.
  have hvert : ∀ k : Fin m, (Pi.single k 1 : Fin m → ℝ) ∈ S := fun k ↦
    mem_simplex.2 ⟨fun j ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  -- The value at the tilted policy of weights that charge only the worst models.
  have hconv : ∀ l ∈ S, (∀ j, 0 < l j → E l j = univ.inf' univ_nonempty (E l)) →
      IsMinOn F S l := by
    intro l hl hslack
    refine isMinOn_iff.2 fun l' hl' ↦ ?_
    have h := inf'_optimalPolicy_eq r πref hβ x hl.1 hl.2 hslack
    have h2 := hweak (optimalPolicy (mix l) πref β x) l' hl'
    change univ.inf' univ_nonempty (fun j ↦ promptObjective (r j) πref β x
      (optimalPolicy (mix l) πref β x)) ≤ (F l' : EReal) at h2
    rw [h] at h2
    exact EReal.coe_le_coe_iff.1 h2
  refine ⟨hweak, ?_, fun l hl hmin ↦ ?_, hconv⟩
  · -- A minimizer on the compact simplex.
    have hFc : Continuous F := by
      have hZ : Continuous fun l : Fin m → ℝ ↦ partitionFunction (mix l) πref β x := by
        unfold partitionFunction
        exact continuous_finsetSum _ fun y _ ↦ continuous_const.mul
          (Real.continuous_exp.comp ((continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul
            continuous_const).div_const β))
      exact continuous_const.mul (hZ.log fun l ↦ (partitionFunction_pos _ _ _ _).ne')
    exact exists_isMinOn_simplex (NeZero.ne m) hFc.continuousOn
  · -- The first-order condition at a minimizer.
    have hfirst : ∀ l' ∈ S, 0 ≤ ∑ j, (l' j - l j) * E l j := by
      intro l' hl'
      set d : Fin m → ℝ := fun j ↦ l' j - l j with hd
      have hder := hasDerivAt_logPartition r πref hβ.ne' x l d
      have hmem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (fun j ↦ l j + t * d j) ∈ S := by
        intro t ht
        have h := convex_simplex m hl hl' (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
        convert h using 1
        funext j
        simp only [hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hslope := hder.tendsto_slope_zero_right
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have h1 := (isMinOn_iff.1 hmin) _ (hmem t ht)
      have h0 : β * Real.log (partitionFunction (fun p ↦ ∑ j, (l j + 0 * d j) * r j p)
          πref β x) = F l := by simp [F, mix]
      have h1' : F l ≤ β * Real.log (partitionFunction
          (fun p ↦ ∑ j, (l j + (0 + t) * d j) * r j p) πref β x) := by
        simpa [F, mix] using h1
      rw [smul_eq_mul, h0]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (by linarith)
    -- Complementary slackness.
    set mE := univ.inf' univ_nonempty (E l) with hmE
    have hle : ∀ k, ∑ j, l j * E l j ≤ E l k := by
      intro k
      have h := hfirst _ (hvert k)
      simp only [sub_mul, Finset.sum_sub_distrib] at h
      have e : ∑ j, (Pi.single k 1 : Fin m → ℝ) j * E l j = E l k := by
        simp [Pi.single_apply]
      linarith
    have hge : mE ≤ ∑ j, l j * E l j := by
      calc mE = ∑ j, l j * mE := by rw [← Finset.sum_mul, hl.2, one_mul]
        _ ≤ ∑ j, l j * E l j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ j)) (hl.1 j)
    have heq : ∑ j, l j * E l j = mE := le_antisymm (Finset.le_inf' _ _ fun k _ ↦ hle k) hge
    have hslack : ∀ j, 0 < l j → E l j = mE := by
      have hsum : ∑ j, l j * (E l j - mE) = 0 := by
        rw [Finset.sum_congr rfl fun j _ ↦ mul_sub (l j) (E l j) mE, Finset.sum_sub_distrib,
          heq, ← Finset.sum_mul, hl.2, one_mul, sub_self]
      have hnn : ∀ j ∈ univ, 0 ≤ l j * (E l j - mE) := fun j _ ↦
        mul_nonneg (hl.1 j) (sub_nonneg.2 (Finset.inf'_le _ (mem_univ j)))
      intro j hj
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (mem_univ j)
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hj.ne'
      · linarith
    refine ⟨inf'_optimalPolicy_eq r πref hβ x hl.1 hl.2 hslack, fun δ hδ ↦ ?_, hslack⟩
    -- The unique maximizer.
    have h1 := inf'_le_mix r πref hβ x δ hl.1 hl.2
    have h2 := promptObjective_le (mix l) πref hβ x δ
    change univ.inf' univ_nonempty (fun j ↦ promptObjective (r j) πref β x δ) = (F l : EReal)
      at hδ
    rw [hδ] at h1
    exact (promptObjective_eq_iff (mix l) πref hβ x δ).1 (le_antisymm h2 h1)

end Cslib.MachineLearning.KLRegularizedReward
