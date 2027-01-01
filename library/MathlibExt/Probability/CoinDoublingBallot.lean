/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.BertrandBallot
import MathlibExt.Probability.Distributions.BinomialExpectation
import MathlibExt.Probability.Concentration.HoeffdingPi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The capped ballot estimator for doubling a coin bias

Here `false` denotes an up-step and `true` a down-step, so the failing trajectories are exactly
Bertrand's strict ballot words for the down-steps. Time zero does not count as a hit. In
particular the empty experiment never accepts and a step back to zero does count as a success.
-/

namespace ProbabilityTheory.BallotDoubling

open Finset MeasureTheory Real
open scoped unitInterval ENNReal

private abbrev ups {n : ℕ} (w : Fin n → Bool) := univ.filter fun i ↦ w i = false
private abbrev down {n : ℕ} (w : Fin n → Bool) := univ.filter fun i ↦ w i = true
/-- **Capped nonnegative-prefix test.** A word is accepted if at some nonempty prefix the
number of up-steps is at least the number of down-steps. Equality counts, but the initial
position at zero does not. A false bit encodes an up-step.

Source: Ş. Nacu and Y. Peres, *Fast simulation of new coins from old*,
[§6, Proposition 24 and the algorithm, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
@[expose] public def accepts {n : ℕ} (w : Fin n → Bool) : Prop := ∃ j : Fin n,
  (univ.filter fun i ↦ i ≤ j ∧ w i = true).card ≤ (univ.filter fun i ↦ i ≤ j ∧ w i = false).card

/-- **Finite decision procedure for the capped ballot test.** Inspect the nonempty prefixes.

Source: Nacu and Peres,
[§6, algorithm, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public instance instDecidableAccepts {n : ℕ} : DecidablePred (@accepts n) :=
  fun w ↦ by unfold accepts; infer_instance

private abbrev layer (n k : ℕ) := univ.filter fun w : Fin n → Bool ↦ (ups w).card = k
private abbrev wins (n k : ℕ) := (layer n k).filter accepts
private abbrev loss (n k : ℕ) := (layer n k).filter fun w ↦ ¬ accepts w

private lemma partition_bits {n : ℕ} (w : Fin n → Bool) : (ups w).card + (down w).card = n := by
  simpa [ups, down] using card_filter_add_card_filter_not (s := univ) (fun i ↦ w i = false)

private lemma size_layer (n k : ℕ) : (layer n k).card = n.choose k := by
  rw [← show ((univ : Finset (Fin n)).powersetCard k).card = n.choose k by simp]
  apply card_nbij' ups (fun u i ↦ decide (i ∉ u))
  · intro w hw; exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hw).2⟩
  · intro u hu; simp [ups, (mem_powersetCard.mp hu).2]
  · intro w _; ext i; cases h : w i <;> simp [ups, h]
  · intro u _; ext; simp [ups]

private lemma loss_size {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (loss n k).card * n = (n - 2 * k) * n.choose k := by
  by_cases zero : k = 0
  · subst k
    have all : loss n 0 = layer n 0 := by
      apply filter_true_of_mem; intro w hw jhit; obtain ⟨j, hj⟩ := jhit
      have e := card_eq_zero.mp (mem_filter.mp hw).2
      have v i : w i = true := by
        cases h : w i
        · have hi : i ∈ ups w := by simp [ups, h]
          rw [e] at hi; exact (notMem_empty _ hi).elim
        · rfl
      have h : ∀ x : Fin n, j < x := by simpa [v] using hj
      exact (lt_irrefl j) (h j)
    rw [all, size_layer]; simp
  by_cases more : n - k ≤ k
  · have no : loss n k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro w hw
      obtain ⟨l, bad⟩ := mem_filter.mp hw; have h := (mem_filter.mp l).2
      let j : Fin n := ⟨n - 1, by omega⟩
      have top (i : Fin n) : i ≤ j := by have := i.isLt; change i.val ≤ n - 1; omega
      apply bad; refine ⟨j, ?_⟩; simp only [top, true_and]
      have C := partition_bits w; dsimp only [ups, down] at C h; omega
    rw [no, card_empty, zero_mul, Nat.sub_eq_zero_of_le (by omega)]
    simp
  have recast (a b : ℕ) (eq : a + b = n) (ak : a = n - k) (bk : b = k) :
      (loss n k).card * n = (a - b) * n.choose k := by
    subst n; subst k
    have B := MetaMathlibExt.bertrand_ballot a b (by omega) (by omega)
    have sets : loss (a + b) b = univ.filter (fun w : Fin (a + b) → Bool ↦ (down w).card = a ∧
        ∀ j : Fin (a + b), (univ.filter fun i ↦ i ≤ j ∧ w i = true).card >
          (univ.filter fun i ↦ i ≤ j ∧ w i = false).card) := by
      ext w; simp only [loss, layer, mem_filter, mem_univ, true_and, accepts, not_exists, not_le]
      have h := partition_bits w; constructor <;> rintro ⟨left, right⟩ <;> exact ⟨by omega, right⟩
    rw [sets]; exact B
  simpa only [Nat.sub_sub, two_mul] using recast (n - k) k (by omega) rfl rfl

/-- **Accepted words in each binomial layer.** Of the length-$n$ words with $k$ up-steps,
the fraction accepted is $\min(2k/n,1)$ whenever the layer is nonempty and $n>0$.
The count identity avoids division, so also covers empty layers.

Source: Nacu and Peres,
[§6, proof of Proposition 24, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem accepted_layer_count (n k : ℕ) (hn : 0 < n) :
    ((univ.filter (fun w : Fin n → Bool ↦ (univ.filter fun i ↦ w i = false).card = k)).filter
      accepts).card * n =
      min (2 * k) n * n.choose k := by
  change (wins n k).card * n = _
  have split := card_filter_add_card_filter_not (s := layer n k) accepts
  rw [size_layer] at split
  by_cases hk : k ≤ n
  · have h := loss_size hn hk
    have c : (wins n k).card * n + (loss n k).card * n = n.choose k * n := by
      rw [← Nat.add_mul, split]
    have e : min (2 * k) n + (n - 2 * k) = n := by omega
    have d := congrArg (· * n.choose k) e; rw [Nat.add_mul] at d
    rw [h, Nat.mul_comm (n.choose k) n] at c; omega
  · have z := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk); rw [z] at split ⊢
    have : (wins n k).card = 0 := Nat.eq_zero_of_add_eq_zero_right split
    simp [this]

noncomputable section

private abbrev law (n : ℕ) (p : unitInterval) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure false true p
private abbrev score (n k : ℕ) : ℝ := min (2 * k / (n : ℝ)) 1
private abbrev likelihood (p : ℝ) (n k : ℕ) := p ^ k * (1 - p) ^ (n - k)

/-- **Response of the capped walk.** The output bias after at most $n$ tosses is the
probability of seeing a nonnegative height at a positive time no later than $n$.
Each up-step has probability $p$ and the coordinates are independent.

Source: Nacu and Peres,
[§6, Proposition 24 and algorithm, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
@[expose] public noncomputable def response (n : ℕ) (p : unitInterval) : ℝ :=
  (Measure.pi (fun _ : Fin n ↦ bernoulliMeasure false true p)).real {w | accepts w}

private lemma point {n} (p : unitInterval) (w : Fin n → Bool) :
    (law n p).real {w} = likelihood p n (ups w).card := by
  have cell i : (bernoulliMeasure false true p).real {w i} =
      if w i = false then (p : ℝ) else 1 - (p : ℝ) := by
    cases h : w i <;> simp
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; simp_rw [← measureReal_def, cell]
  rw [prod_ite]; simp only [prod_const]; congr 2
  have e : (univ.filter (fun i ↦ ¬w i = false)) = down w := by ext; simp [down]
  rw [e]; have h := partition_bits w; omega

private lemma by_layer {n} (g : (Fin n → Bool) → ℝ) (A : Finset (Fin n → Bool)) :
    ∑ w ∈ A, g w = ∑ k ∈ range (n + 1), ∑ w ∈ A.filter (fun w ↦ (ups w).card = k), g w := by
  symm; apply sum_fiberwise_of_maps_to; intro w _
  exact mem_range.mpr (Nat.lt_succ_of_le (by
    simpa using card_filter_le (s := univ) (p := fun i ↦ w i = false)))

private lemma integral_layers (n : ℕ) (p : unitInterval) (g : ℕ → ℝ) :
    (∫ w, g (ups w).card ∂law n p) = ∑ k ∈ range (n + 1), g k * n.choose k * likelihood p n k := by
  rw [integral_fintype Integrable.of_finite]; simp_rw [point]
  simp only [smul_eq_mul]; rw [by_layer]
  apply sum_congr rfl; intro k _
  rw [sum_congr rfl (fun w h ↦ congrArg (fun i ↦ likelihood p n i * g i) (mem_filter.mp h).2)]
  simp only [sum_const, nsmul_eq_mul]; change ((layer n k).card : ℝ) * _ = _; rw [size_layer]; ring

private lemma score_id (n k : ℕ) (hn : 0 < n) : score n k = (min (2 * k) n : ℕ) / (n : ℝ) := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases e : 2 * k ≤ n
  · rw [min_eq_left e]; push_cast; apply min_eq_left; rw [div_le_iff₀ h]
    exact_mod_cast (by simpa using e : 2 * k ≤ 1 * n)
  · rw [min_eq_right (le_of_not_ge e), div_self h.ne']; apply min_eq_right
    rw [le_div_iff₀ h, one_mul]; exact_mod_cast (le_of_not_ge e)

/-- **Ballot estimator as a Bernstein polynomial.** For $n>0$, the response is the
$n$th Bernstein polynomial of $x\mapsto\min(2x,1)$ evaluated at the up-step bias $p$.
The finite sum includes the fair coin and both deterministic endpoints.

Source: Nacu and Peres,
[§6, Proposition 24, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20),
for $p<1/2$. The same finite count gives the identity for all biases. -/
public theorem response_eq_bernstein (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    response n p = ∑ k ∈ range (n + 1),
      min (2 * (k : ℝ) / n) 1 * n.choose k * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  let A := univ.filter (@accepts n)
  have eq : (A : Set (Fin n → Bool)) = {w | accepts w} := by ext; simp [A]
  rw [response, ← eq, ← sum_measureReal_singleton, by_layer]; apply sum_congr rfl; intro k _
  have e : A.filter (fun w ↦ (ups w).card = k) = wins n k := by ext; simp [A, wins, layer, and_comm]
  simp_rw [point]
  rw [sum_congr rfl (fun w h ↦ congrArg (likelihood (p : ℝ) n) (mem_filter.mp h).2),
    e, sum_const, nsmul_eq_mul]
  have H := accepted_layer_count n k hn
  have c : ((wins n k).card : ℝ) * n = ((min (2 * k) n : ℕ) : ℝ) * n.choose k := by exact_mod_cast H
  have N : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change _ = score n k * _ * _ * _; rw [score_id n k hn]
  unfold likelihood; field_simp [N.ne']
  linear_combination c * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)

private lemma response_integral (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    response n p = ∫ w, score n (ups w).card ∂law n p := by
  rw [response_eq_bernstein n hn, integral_layers]; apply sum_congr rfl
  intro k _; unfold score likelihood; ring

private def step (b : Bool) : ℝ := if b = false then 1 else 0
private lemma sum_step {n} (w : Fin n → Bool) : ∑ i, step (w i) = ((ups w).card : ℝ) := by
  simp [step, ups]
private lemma mean_step (p : unitInterval) : (∫ b, step b ∂bernoulliMeasure false true p) = p := by
  rw [integral_bernoulliMeasure]; simp [step]
private lemma mean_count (n : ℕ) (p : unitInterval) :
    (∫ w, ((ups w).card : ℝ) ∂law n p) = n * (p : ℝ) := by
  simp_rw [← sum_step]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have H i : (∫ w : Fin n → Bool, step (w i) ∂law n p) = p := by
    have mp := measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure false true p) i
    have E := integral_map (μ := law n p) mp.measurable.aemeasurable (f := step)
      ((measurable_of_countable step).aestronglyMeasurable)
    rw [mp.map_eq] at E; exact E.symm.trans (mean_step p)
  simp_rw [H]; simp

private abbrev scaled (n k : ℕ) : ℝ := 2 * k / (n : ℝ)
private lemma scaling (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    (∫ w, scaled n (ups w).card ∂law n p) = 2 * (p : ℝ) := by
  unfold scaled; rw [integral_div, integral_const_mul, mean_count]
  field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

/-- **Exact finite-cap shortfall below the doubling threshold.** For a positive cap $n$,
subtract the response from $2p$. The difference is the expected excess of twice the empirical
up-step frequency
over one, counting only positive excess. In particular the estimator never overestimates
$2p$. The equality itself holds even above $p=1/2$.

Source: derived here from Nacu and Peres,
[§6, Proposition 24, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem shortfall (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    2 * (p : ℝ) - response n p =
      ∫ w : Fin n → Bool, max (2 * ((univ.filter fun i ↦ w i = false).card : ℝ) / n - 1) 0
        ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure false true p) := by
  rw [← scaling n hn p, response_integral n hn,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  apply integral_congr_ae; filter_upwards with w; change _ - min _ _ = _; grind

private lemma other_shortfall (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    1 - response n p = ∫ w, max (1 - scaled n (ups w).card) 0 ∂law n p := by
  rw [response_integral n hn]
  conv_lhs => lhs; rw [← show (∫ _ : Fin n → Bool, (1 : ℝ) ∂law n p) = 1 by simp]
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  apply integral_congr_ae; filter_upwards with w; change 1 - min _ _ = _; grind

private lemma tails_bound (n : ℕ) (hn : 0 < n) (p : unitInterval) (sgn : ℝ)
    (sign : sgn = 1 ∨ sgn = -1) (dir : 0 ≤ sgn * ((p : ℝ) - 1 / 2)) :
    (law n p).real {w | 0 ≤ sgn * ((n : ℝ) / 2 - ((ups w).card : ℝ))} ≤
      Real.exp (-2 * (n : ℝ) * ((p : ℝ) - 1 / 2) ^ 2) := by
  let f := fun b ↦ sgn * step b
  have bounds b : f b ∈ Set.Icc (min 0 sgn) (max 0 sgn) := by
    rcases sign with rfl | rfl <;> cases b <;> norm_num [f, step]
  have m : (∫ b, f b ∂bernoulliMeasure false true p) = sgn * (p : ℝ) := by
    rw [show (∫ b, f b ∂_) = sgn * (∫ b, step b ∂bernoulliMeasure false true p) from
      integral_const_mul .., mean_step]
  have H := measure_pi_le_neg_sum_sub_integral_le (μ := bernoulliMeasure false true p)
    (measurable_of_countable f) bounds (univ : Finset (Fin n)) (mul_nonneg (Nat.cast_nonneg n) dir)
  have e : {x : Fin n → Bool | (n : ℝ) * (sgn * ((p : ℝ) - 1 / 2)) ≤
      -∑ i, (f (x i) - ∫ y, f y ∂bernoulliMeasure false true p)} =
      {w | 0 ≤ sgn * ((n : ℝ) / 2 - ((ups w).card : ℝ))} := by
    ext w; simp only [Set.mem_ofPred_eq, m, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold f; rw [← mul_sum, sum_step]; constructor <;> intro B <;> linarith
  rw [e, card_univ, Fintype.card_fin] at H
  have exponent : -2 * ((n : ℝ) * (sgn * ((p : ℝ) - 1 / 2))) ^ 2 /
      ((n : ℝ) * (max 0 sgn - min 0 sgn) ^ 2) =
      -2 * n * ((p : ℝ) - 1 / 2) ^ 2 := by
    rcases sign with rfl | rfl <;> norm_num <;> field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
    ring
  rw [exponent] at H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- **Exponential error on either side of the kink.** The capped response is at most
$\min(2p,1)$, with error at most $\exp(-2n(p-1/2)^2)$. The proof charges the excess only
to the binomial tail on the opposite side of $1/2$ and uses one-sided Hoeffding.

Source: Nacu and Peres,
[§6, paragraph following the algorithm, p. 21](https://arxiv.org/pdf/math/0309222v5#page=21),
give $2\exp(-2n(1/2-p)^2)$ for $p<1/2$. The one-tail version covers both sides. -/
public theorem approximation_error (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    0 ≤ min (2 * (p : ℝ)) 1 - response n p ∧
      min (2 * (p : ℝ)) 1 - response n p ≤ Real.exp (-2 * (n : ℝ) * ((p : ℝ) - 1 / 2) ^ 2) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have bound (sgn : ℝ) (sign : sgn = 1 ∨ sgn = -1) (dir : 0 ≤ sgn * ((p : ℝ) - 1 / 2)) :
      (∫ w, max (sgn * (1 - scaled n (ups w).card)) 0 ∂law n p) ≤
        Real.exp (-2 * (n : ℝ) * ((p : ℝ) - 1 / 2) ^ 2) := by
    let S := {w : Fin n → Bool | 0 ≤ sgn * ((n : ℝ) / 2 - ((ups w).card : ℝ))}
    have cmp (w : Fin n → Bool) : max (sgn * (1 - scaled n (ups w).card)) 0 ≤
        S.indicator (fun _ ↦ (1 : ℝ)) w := by
      have h : ((ups w).card : ℝ) ≤ n := by
        exact_mod_cast (show (ups w).card ≤ n by
          simpa using card_filter_le (s := univ) (p := fun i ↦ w i = false))
      have k := Nat.cast_nonneg (α := ℝ) (ups w).card
      rw [Set.indicator_apply]; split_ifs with mem
      · apply max_le _ zero_le_one
        rcases sign with rfl | rfl <;> unfold scaled <;> field_simp <;> linarith
      · change ¬ 0 ≤ sgn * ((n : ℝ) / 2 - _) at mem; apply max_le _ le_rfl
        rcases sign with rfl | rfl <;> unfold scaled <;> field_simp <;> linarith
    refine (integral_mono Integrable.of_finite Integrable.of_finite cmp).trans ?_
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const]
    simpa [S] using tails_bound n hn p sgn sign dir
  rcases le_total (2 * (p : ℝ)) 1 with h | h
  · rw [min_eq_left h, shortfall n hn]; refine ⟨integral_nonneg (fun _ ↦ le_max_right _ _), ?_⟩
    simpa [scaled] using bound (-1) (Or.inr rfl) (by linarith)
  · rw [min_eq_right h, other_shortfall n hn]
    refine ⟨integral_nonneg (fun _ ↦ le_max_right _ _), ?_⟩
    simpa using bound 1 (Or.inl rfl) (by linarith)

private lemma telescope (N : ℕ) (F : ℕ → ℝ) : ∑ j ∈ range N, (F j - F (j + 1)) = F 0 - F N := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

private lemma fair_layer (m j : ℕ) :
    max (2 * ((j + 1 : ℕ) : ℝ) / (m + 1 : ℕ) - 1) 0 * (m + 1).choose (j + 1) =
      (m.choose (max j ((m + 1) / 2)) : ℝ) - m.choose (max (j + 1) ((m + 1) / 2)) := by
  have N : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  by_cases small : j < (m + 1) / 2
  · rw [max_eq_right small.le, max_eq_right (show j + 1 ≤ (m + 1) / 2 by omega)]
    have e : 2 * ((j + 1 : ℕ) : ℝ) / (m + 1 : ℕ) ≤ 1 := by
      rw [div_le_iff₀ N, one_mul]; exact_mod_cast (show 2 * (j + 1) ≤ m + 1 by omega)
    rw [max_eq_right (sub_nonpos.mpr e)]; ring
  rw [max_eq_left (by omega : (m + 1) / 2 ≤ j), max_eq_left (by omega : (m + 1) / 2 ≤ j + 1)]
  have e : 1 ≤ 2 * ((j + 1 : ℕ) : ℝ) / (m + 1 : ℕ) := by
    rw [le_div_iff₀ N, one_mul]; exact_mod_cast (show m + 1 ≤ 2 * (j + 1) by omega)
  rw [max_eq_left (sub_nonneg.mpr e)]
  have A : ((j + 1 : ℕ) : ℝ) * (m + 1).choose (j + 1) = ((m + 1 : ℕ) : ℝ) * m.choose j := by
    rw [mul_comm (↑(j + 1) : ℝ)]; exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
  have B : ((m + 1).choose (j + 1) : ℝ) = m.choose j + m.choose (j + 1) := by
    exact_mod_cast Nat.choose_succ_succ m j
  field_simp [N.ne']; linear_combination 2 * A - ((m + 1 : ℕ) : ℝ) * B

/-- **Exact error at the fair coin.** With cap $m+1$ and fair input, the gap from one is
$2^{-(m+1)}\binom{m}{\lfloor(m+1)/2\rfloor}$. Thus at the kink the gap is a central
binomial mass divided by two, not the exponentially small error away from it.

Source: derived here by summing the binomial excess in Nacu and Peres,
[§6, Proposition 24, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem fair_error (m : ℕ) (p : unitInterval) (fair : (p : ℝ) = 1 / 2) :
    1 - response (m + 1) p = (m.choose ((m + 1) / 2) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
  have H := shortfall (m + 1) (Nat.succ_pos _) p
  rw [show 2 * (p : ℝ) = 1 by rw [fair]; norm_num] at H; rw [H]
  change (∫ w, (fun k : ℕ ↦ max (2 * (k : ℝ) / (m + 1 : ℕ) - 1) 0) (ups w).card ∂law (m + 1) p) = _
  rw [integral_layers (m + 1) p (fun k : ℕ ↦ max (2 * (k : ℝ) / (m + 1 : ℕ) - 1) 0)]
  have atom (k) (hk : k ∈ range (m + 1 + 1)) : likelihood p (m + 1) k = (1 / 2 : ℝ) ^ (m + 1) := by
    have h := mem_range.mp hk; unfold likelihood
    rw [fair, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
      show k + (m + 1 - k) = m + 1 by omega]
  rw [sum_congr rfl (fun i hi ↦ congrArg (_ * ·) (atom i hi)), ← sum_mul]
  congr 1; rw [sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, max_neg_zero]
  simp_rw [fair_layer]; rw [telescope (m + 1) (fun j ↦ (m.choose (max j ((m + 1) / 2)) : ℝ))]
  simp [Nat.choose_eq_zero_of_lt (show m < max (m + 1) ((m + 1) / 2) by omega)]

private lemma increasing_mean (n : ℕ) (g : ℕ → ℝ) (mono : ∀ k < n, g k ≤ g (k + 1))
    (nonconst : g 0 < g n) : StrictMono fun p : unitInterval ↦ ∫ w, g (ups w).card ∂law n p := by
  intro p q lt
  have H := strictMonoOn_sum_binomial_mul mono nonconst p.property q.property lt
  simp only [integral_layers]; simpa only [likelihood, mul_comm, mul_left_comm, mul_assoc] using H

/-- **The fair input is the unique worst bias.** At every positive cap, the approximation
error is strictly smaller off $p=1/2$ than the exact fair-coin error. Thus the central
binomial expression is the sharp uniform error, not just a bound on one input.

Source: derived here from Nacu and Peres,
[§6, Proposition 24, pp. 20–21](https://arxiv.org/pdf/math/0309222v5#page=20), using strict
monotonicity of nonconstant, nondecreasing binomial scores. -/
public theorem worst_bias (m : ℕ) (p : unitInterval) (off : (p : ℝ) ≠ 1 / 2) :
    min (2 * (p : ℝ)) 1 - response (m + 1) p <
      (m.choose ((m + 1) / 2) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
  let f : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hf : (f : ℝ) = 1 / 2 := rfl
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have eqN : scaled n n = 2 := by
    unfold scaled; field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  have incr (k) : scaled n k ≤ scaled n (k + 1) := by
    unfold scaled; gcongr; exact_mod_cast Nat.le_succ k
  rw [← fair_error m f hf]
  change min (2 * (p : ℝ)) 1 - response n p < 1 - response n f
  rcases lt_or_gt_of_ne off with lo | hi
  · let g (k : ℕ) := max (scaled n k - 1) 0
    have lt := increasing_mean n g (fun k _ ↦ max_le_max (sub_le_sub_right (incr k) _) le_rfl)
      (by simp [g, eqN, show scaled n 0 = 0 by simp [scaled]]) (show p < f from lo)
    rw [min_eq_left (by linarith), show (1 : ℝ) = 2 * (f : ℝ) by rw [hf]; norm_num,
      shortfall n hn p, shortfall n hn f]; exact lt
  · have lt := increasing_mean n (score n) (fun k _ ↦ min_le_min (incr k) le_rfl)
      (by change min (scaled n 0) 1 < min (scaled n n) 1
          simp [eqN, show scaled n 0 = 0 by simp [scaled]])
      (show f < p from hi)
    rw [min_eq_right (by linarith), response_integral n hn p, response_integral n hn f]; linarith

end

end ProbabilityTheory.BallotDoubling
