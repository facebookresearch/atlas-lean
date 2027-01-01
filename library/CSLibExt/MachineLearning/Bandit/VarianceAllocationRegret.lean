/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.VarianceAllocation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.UniformOn
import MathlibExt.Probability.Concentration.HoeffdingPi

/-!
# Adaptive allocation with an arm of zero variance: the regret

The allocation rule with Chernoff–Hoeffding indices of `VarianceAllocation` estimates the means of
two arms from `n` samples; the second arm always gives the same reward. For `n` large enough, the
loss of the rule, the mean squared error of its estimate of the first mean, exceeds `1 / (4 (n -
1))` by an amount between `(c n)^{2/3} / (20 n²)` and `2 (c n)^{2/3} / n²`.

* `loss_sub_mem_Icc`: the run that pulls the first arm on ties does not look ahead, and every run
  that does not look ahead has regret between `(c n)^{2/3} / (20 n²)` and `2 (c n)^{2/3} / n²`
  when `n ≥ 157464 c²` and `(c n)^{2/3} ≥ 64 log n + 200`.

The reward sequences are the `2^n` elements of `{0, 1}^n`, all with the same probability, so the
expectations are finite averages.

## References

* A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos, *Upper-confidence-bound
  algorithms for active learning in multi-armed bandits*, arXiv:1507.04523, 2015
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.VarianceAllocation

variable {n : ℕ}

/-- **The rewards given by a sequence of coin tosses.** For a natural number $n$ and $\omega \in
\{\mathrm{true}, \mathrm{false}\}^n$, the rewards are $x_i = 1$ if $\omega_i$ is true and $x_i = 0$
if it is false, for $i < n$, and $x_i = 0$ for $i \ge n$.

Source: introduced here as notation. -/
def bern (ω : Fin n → Bool) : ℕ → ℝ := fun i ↦
  if h : i < n then (if ω ⟨i, h⟩ then 1 else 0) else 0

/-! ### Flips of one coordinate -/

-- The flip of the coordinate `j`.
private def flipAt (j : Fin n) (ω : Fin n → Bool) : Fin n → Bool :=
  Function.update ω j (!ω j)

private theorem flipAt_involutive (j : Fin n) : Function.Involutive (flipAt j) := fun ω ↦ by
  funext i
  by_cases h : i = j
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update, h]

-- The flip changes the reward of the coordinate `j` into its complement.
private theorem bern_flipAt_self {j : ℕ} (hj : j < n) (ω : Fin n → Bool) :
    bern (flipAt ⟨j, hj⟩ ω) j = 1 - bern ω j := by
  simp only [flipAt, bern, hj, ↓reduceDIte, Function.update_self]
  cases ω ⟨j, hj⟩ <;> norm_num

-- The flip does not change the other rewards.
private theorem bern_flipAt_ne {j i : ℕ} (hj : j < n) (hij : i ≠ j) (ω : Fin n → Bool) :
    bern (flipAt ⟨j, hj⟩ ω) i = bern ω i := by
  unfold bern
  by_cases h : i < n
  · have e : flipAt ⟨j, hj⟩ ω ⟨i, h⟩ = ω ⟨i, h⟩ :=
      Function.update_of_ne (show (⟨i, h⟩ : Fin n) ≠ ⟨j, hj⟩ from
        fun e ↦ hij (congrArg Fin.val e)) _ _
    simp only [h, ↓reduceDIte, e]
  · simp only [h, ↓reduceDIte]

-- The rewards are `0` or `1`.
private theorem bern_sq (ω : Fin n → Bool) (i : ℕ) : bern ω i ^ 2 = bern ω i := by
  unfold bern
  split_ifs <;> norm_num

private theorem bern_mem (ω : Fin n → Bool) (i : ℕ) : bern ω i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bern
  split_ifs <;> norm_num

-- The centred reward squared is `1/4` for `i < n`.
private theorem centred_sq (ω : Fin n → Bool) {i : ℕ} (hi : i < n) :
    (bern ω i - 1 / 2) ^ 2 = 1 / 4 := by
  unfold bern
  simp only [hi, ↓reduceDIte]
  split_ifs <;> norm_num

-- If `g` does not change under the flip of the coordinate `j`, then `g` times the centred reward
-- of `j` sums to `0`.
private theorem sum_mul_centred (j : ℕ) (hj : j < n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ ω, g (flipAt ⟨j, hj⟩ ω) = g ω) :
    ∑ ω, g ω * (bern ω j - 1 / 2) = 0 := by
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ (flipAt_involutive ⟨j, hj⟩))
    (fun ω ↦ g ω * (bern ω j - 1 / 2))
  simp only [Function.Involutive.coe_toPerm, hg, bern_flipAt_self hj] at h
  have e : ∑ ω, g ω * (1 - bern ω j - 1 / 2) = -∑ ω, g ω * (bern ω j - 1 / 2) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun ω _ ↦ by ring
  linarith

/-! ### Centred sums and their moments -/

-- The centred sum `∑_{i < t} (x_i - 1/2)`.
private noncomputable def csum (t : ℕ) (ω : Fin n → Bool) : ℝ :=
  ∑ i ∈ range t, (bern ω i - 1 / 2)

private theorem csum_succ (t : ℕ) (ω : Fin n → Bool) :
    csum (t + 1) ω = csum t ω + (bern ω t - 1 / 2) := by
  rw [csum, csum, sum_range_succ]

-- The centred sum of the first `t` rewards does not change under the flip of a coordinate `j ≥ t`.
private theorem csum_flipAt {t j : ℕ} (hj : j < n) (htj : t ≤ j) (ω : Fin n → Bool) :
    csum t (flipAt ⟨j, hj⟩ ω) = csum t ω :=
  sum_congr rfl fun i hi ↦ by
    rw [bern_flipAt_ne hj (by have := mem_range.1 hi; omega)]

-- The number of reward sequences.
private theorem card_cube : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
  simp

-- The centred sum of `s` rewards is at most `s / 2` in absolute value.
private theorem abs_csum_le (s : ℕ) (ω : Fin n → Bool) : |csum s ω| ≤ s / 2 := by
  have h : ∀ i, |bern ω i - 1 / 2| = 1 / 2 := fun i ↦ by
    unfold bern
    split_ifs <;> norm_num
  calc |csum s ω| ≤ ∑ i ∈ range s, |bern ω i - 1 / 2| := abs_sum_le_sum_abs _ _
    _ = s / 2 := by rw [sum_congr rfl fun i _ ↦ h i, sum_const, card_range, nsmul_eq_mul]; ring

/-! ### Wald's second identity -/

-- If `N ≤ n` and the event `t < N` does not depend on the reward `t`, then
-- `∑_ω (∑_{i < N} (x_i - 1/2))² = ∑_ω N / 4`.
private theorem sum_csum_stop_sq (N : (Fin n → Bool) → ℕ) (hN : ∀ ω, N ω ≤ n)
    (hstop : ∀ t (ht : t < n) ω, (t < N ω ↔ t < N (flipAt ⟨t, ht⟩ ω))) :
    ∑ ω, csum (N ω) ω ^ 2 = ∑ ω, (N ω : ℝ) / 4 := by
  -- the stopped sums
  set Z : ℕ → (Fin n → Bool) → ℝ := fun t ω ↦ csum (min t (N ω)) ω ^ 2 - (min t (N ω) : ℕ) / 4
    with hZ
  have hstep : ∀ t, t < n → ∑ ω, Z (t + 1) ω = ∑ ω, Z t ω := by
    intro t ht
    have h0 := sum_mul_centred t ht (fun ω ↦ if t < N ω then 2 * csum t ω else 0) fun ω ↦ by
      simp only [← hstop t ht ω, csum_flipAt (j := t) ht le_rfl]
    have e : ∀ ω, Z (t + 1) ω = Z t ω +
        (if t < N ω then 2 * csum t ω else 0) * (bern ω t - 1 / 2) := fun ω ↦ by
      simp only [hZ]
      split_ifs with h
      · rw [show min (t + 1) (N ω) = t + 1 by omega, show min t (N ω) = t by omega, csum_succ]
        have hy := centred_sq ω ht
        push_cast
        linear_combination hy
      · rw [show min (t + 1) (N ω) = N ω by omega, show min t (N ω) = N ω by omega]
        ring
    simp_rw [e, sum_add_distrib, h0, add_zero]
  have hall : ∀ t, t ≤ n → ∑ ω, Z t ω = 0 := by
    intro t ht
    induction t with
    | zero => simp [hZ, csum]
    | succ t ih => rw [hstep t (by omega), ih (by omega)]
  have h := hall n le_rfl
  simp only [hZ, show ∀ ω, min n (N ω) = N ω from fun ω ↦ min_eq_right (hN ω),
    sum_sub_distrib] at h
  linarith

/-! ### Deviations of the centred sums -/

-- Hoeffding's inequality: at most `2 · 2^n e^{-s/32}` sequences have
-- `|∑_{i < s} (x_i - 1/2)| > s/8`, for `s ≤ n`.
open MeasureTheory ProbabilityTheory in
private theorem card_dev_le {s : ℕ} (hsn : s ≤ n) :
    ((univ.filter fun ω : Fin n → Bool ↦ (s : ℝ) / 8 < |csum s ω|).card : ℝ) ≤
      2 * 2 ^ n * Real.exp (-(s / 32)) := by
  classical
  set μ : Measure Bool := uniformOn Set.univ
  set f : Bool → ℝ := fun b ↦ if b then 1 else 0
  set S := univ.filter fun c : Fin n ↦ c.val < s
  have hmap : S.map Fin.valEmbedding = range s := by
    ext i
    simp only [S, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨c, hc, he⟩ ↦ he ▸ hc, fun hi ↦ ⟨⟨i, by omega⟩, hi, rfl⟩⟩
  have hS : (#S : ℝ) = s := by rw [← card_map Fin.valEmbedding, hmap, card_range]
  have hint : ∫ y, f y ∂μ = 1 / 2 := by
    have hμ : μ.real {true} = 1 / 2 := by
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
      simp
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ]
    simp [f]
  have hcs : ∀ ω, csum s ω = ∑ c ∈ S, (f (ω c) - ∫ y, f y ∂μ) := fun ω ↦ by
    rw [hint, csum, ← hmap, sum_map]
    exact sum_congr rfl fun c _ ↦ by simp [bern, f]
  have h := measure_pi_le_abs_sum_sub_integral_le (μ := μ) (f := f) Measurable.of_discrete
    (a := 0) (b := 1) (fun y ↦ by simp only [f]; split_ifs <;> norm_num) S
    (t := s / 8) (by positivity)
  have hpi : (Measure.pi fun _ : Fin n ↦ μ) = uniformOn Set.univ := by
    rw [← Set.pi_univ, uniformOn_pi]
  set F' := univ.filter fun x : Fin n → Bool ↦ (s : ℝ) / 8 ≤ |∑ c ∈ S, (f (x c) - ∫ y, f y ∂μ)|
  have hset : {x : Fin n → Bool | (s : ℝ) / 8 ≤ |∑ c ∈ S, (f (x c) - ∫ y, f y ∂μ)|} = ↑F' := by
    ext x; simp [F']
  rw [hpi, hset, uniformOn_univ, Measure.count_apply_finset] at h
  have he : -2 * ((s : ℝ) / 8) ^ 2 / (#S * (1 - 0) ^ 2) = -((s : ℝ) / 32) := by
    rw [hS]
    rcases eq_or_ne (s : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  rw [he] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow] at h'
  have hsub : (univ.filter fun ω : Fin n → Bool ↦ (s : ℝ) / 8 < |csum s ω|) ⊆ F' :=
    fun ω hω ↦ mem_filter.2 ⟨mem_univ _, by rw [← hcs]; exact (mem_filter.1 hω).2.le⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc ((univ.filter fun ω : Fin n → Bool ↦ (s : ℝ) / 8 < |csum s ω|).card : ℝ)
      ≤ F'.card := by exact_mod_cast card_le_card hsub
    _ ≤ 2 * 2 ^ n * Real.exp (-(s / 32)) := by
        rw [div_le_iff₀ h2] at h'
        linarith

-- The sequences with `|∑_{i < s} (x_i - 1/2)| > s/8` for some `s` with `s₀ ≤ s ≤ n`.
private noncomputable def badSet (n s₀ : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact univ.filter fun ω : Fin n → Bool ↦ ∃ s ∈ Icc s₀ n, (s : ℝ) / 8 < |csum s ω|

private theorem mem_badSet {s₀ : ℕ} {ω : Fin n → Bool} :
    ω ∈ badSet n s₀ ↔ ∃ s ∈ Icc s₀ n, (s : ℝ) / 8 < |csum s ω| := by
  classical
  simp [badSet]

-- The union bound: at most `66 · 2^n e^{-s₀/32}` sequences have `|∑_{i < s} (x_i - 1/2)| > s/8`
-- for some `s` with `s₀ ≤ s ≤ n`.
private theorem card_bad_le (s₀ : ℕ) :
    ((badSet n s₀).card : ℝ) ≤ 66 * 2 ^ n * Real.exp (-(s₀ / 32)) := by
  classical
  have hsub : badSet n s₀ ⊆
      (Icc s₀ n).biUnion fun s ↦ univ.filter fun ω : Fin n → Bool ↦ (s : ℝ) / 8 < |csum s ω| := by
    intro ω hω
    obtain ⟨s, hs, h⟩ := mem_badSet.1 hω
    exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h1' : ((badSet n s₀).card : ℝ) ≤
      ∑ s ∈ Icc s₀ n, ((univ.filter fun ω : Fin n → Bool ↦
        (s : ℝ) / 8 < |csum s ω|).card : ℝ) := by exact_mod_cast h1
  set r := Real.exp (-(1 / 32))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hrs : ∀ s : ℕ, Real.exp (-((s : ℝ) / 32)) = r ^ s := fun s ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 : ∑ s ∈ Icc s₀ n, ((univ.filter fun ω : Fin n → Bool ↦
      (s : ℝ) / 8 < |csum s ω|).card : ℝ) ≤ ∑ s ∈ Icc s₀ n, 2 * 2 ^ n * r ^ s :=
    sum_le_sum fun s hs ↦ by
      rw [← hrs]
      exact card_dev_le (mem_Icc.1 hs).2
  have h3 : ∑ s ∈ Icc s₀ n, r ^ s ≤ r ^ s₀ / (1 - r) := by
    rw [show Icc s₀ n = Ico s₀ (n + 1) from rfl]
    exact geom_sum_Ico_le_of_lt_one hr0 hr1
  have h4 : 1 / (1 - r) ≤ 33 := by
    have hx : 1 + 1 / 32 ≤ Real.exp (1 / 32) := by
      have := Real.add_one_le_exp (1 / 32 : ℝ)
      linarith
    have hr : r * Real.exp (1 / 32) = 1 := by rw [← Real.exp_add]; norm_num
    have : r ≤ 32 / 33 := by
      rw [div_eq_mul_inv]
      have h33 : (0 : ℝ) < 1 + 1 / 32 := by norm_num
      nlinarith [Real.exp_pos (1 / 32 : ℝ)]
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← mul_sum] at h2
  calc _ ≤ _ := h1'
    _ ≤ 2 * 2 ^ n * ∑ s ∈ Icc s₀ n, r ^ s := h2
    _ ≤ 2 * 2 ^ n * (r ^ s₀ / (1 - r)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * 2 ^ n * r ^ s₀ * (1 / (1 - r)) := by ring
    _ ≤ 2 * 2 ^ n * r ^ s₀ * 33 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 66 * 2 ^ n * Real.exp (-(s₀ / 32)) := by rw [hrs]; ring

/-! ### Bernoulli rewards -/

-- The empirical mean minus `1/2` is the centred sum over `s`.
private theorem empMean_bern (ω : Fin n → Bool) {s : ℕ} (hs : 1 ≤ s) :
    empMean (bern ω) s - 1 / 2 = csum s ω / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [empMean, UCB.empMean, csum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp

-- For rewards `0` or `1`, the empirical variance is `1/4 - (empirical mean - 1/2)²`.
private theorem empVar_bern (ω : Fin n → Bool) (s : ℕ) :
    empVar (bern ω) s = 1 / 4 - (empMean (bern ω) s - 1 / 2) ^ 2 := by
  have hsq : ∑ i ∈ range s, bern ω i ^ 2 = ∑ i ∈ range s, bern ω i :=
    sum_congr rfl fun i _ ↦ bern_sq ω i
  rw [empVar, hsq, show (∑ i ∈ range s, bern ω i) / s = empMean (bern ω) s from rfl]
  ring

/-! ### Runs -/

-- After the first four rounds, both arms have been pulled at least twice.
private theorem IsRun.bounds' {x : ℕ → ℝ} {c : ℝ} {T : ℕ → ℕ} (hrun : IsRun x c T) :
    ∀ t, 4 ≤ t → 2 ≤ T t ∧ T t + 2 ≤ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rw [hrun.init]; omega
  | succ t ht ih =>
    rcases hrun.step t ht with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

-- Two sequences of rewards that agree below `k` have the same empirical variance of `k` rewards.
private theorem empVar_congr {x x' : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, x i = x' i) :
    empVar x k = empVar x' k := by
  have h1 : ∑ i ∈ range k, x i = ∑ i ∈ range k, x' i :=
    sum_congr rfl fun i hi ↦ h i (mem_range.1 hi)
  have h2 : ∑ i ∈ range k, x i ^ 2 = ∑ i ∈ range k, x' i ^ 2 :=
    sum_congr rfl fun i hi ↦ by rw [h i (mem_range.1 hi)]
  simp only [empVar, UCB.empMean, h1, h2]

-- The run that pulls the first arm on ties pulls it `t / 2` times in the first `t ≤ 4` rounds.
private theorem run_le_four (x : ℕ → ℝ) (c : ℝ) : ∀ t, t ≤ 4 → run x c t = t / 2
  | 0, _ => rfl
  | t + 1, ht => by
    rw [run]
    simp only [ht, ↓reduceIte]

-- The run that pulls the first arm on ties never decreases.
private theorem run_le_succ (x : ℕ → ℝ) (c : ℝ) (t : ℕ) : run x c t ≤ run x c (t + 1) := by
  by_cases ht : t + 1 ≤ 4
  · rw [run_le_four x c t (by omega), run_le_four x c (t + 1) ht]
    omega
  · rw [run.eq_2]
    simp only [ht, ↓reduceIte]
    split_ifs <;> omega

-- If two sequences of rewards agree below `j`, the two runs that pull the first arm on ties agree
-- as long as the first arm has at most `j` samples.
private theorem run_agree (x x' : ℕ → ℝ) (c : ℝ) (j : ℕ) (h : ∀ i < j, x i = x' i) :
    ∀ t, run x c t = run x' c t ∨ (j < run x c t ∧ j < run x' c t)
  | 0 => Or.inl rfl
  | t + 1 => by
    rcases run_agree x x' c j h t with he | ⟨h1, h2⟩
    · by_cases ht : t + 1 ≤ 4
      · exact Or.inl (by rw [run_le_four x c _ ht, run_le_four x' c _ ht])
      by_cases hk : run x c t ≤ j
      · left
        have hv : empVar x (run x c t) = empVar x' (run x c t) :=
          empVar_congr fun i hi ↦ h i (by omega)
        rw [run.eq_2, run.eq_2]
        simp only [ht, ↓reduceIte, ← he, hv]
      · right
        push Not at hk
        exact ⟨hk.trans_le (run_le_succ x c t), (he ▸ hk).trans_le (run_le_succ x' c t)⟩
    · exact Or.inr ⟨h1.trans_le (run_le_succ x c t), h2.trans_le (run_le_succ x' c t)⟩

/-! ### The bounds on the counts for Bernoulli rewards -/

-- The sure lower bound: the second arm is pulled `N₂` times with `N₂³ ≥ (27/8) c² n²`.
private theorem lower {c : ℝ} (hc : 0 < c) {T : ℕ → ℕ} (ω : Fin n → Bool)
    (hrun : IsRun (bern ω) c T) (hn : (10800 : ℝ) ≤ n) (hn1 : 8192 * c ^ 2 + 3 ≤ n) :
    27 / 8 * c ^ 2 * (n : ℝ) ^ 2 ≤ ((n - T n : ℕ) : ℝ) ^ 3 := by
  have hn4 : 4 ≤ n := by exact_mod_cast (show (4 : ℝ) ≤ n by linarith)
  have hn7 : 7 ≤ n := by exact_mod_cast (show (7 : ℝ) ≤ n by linarith)
  obtain ⟨hb1, hb2⟩ := hrun.bounds' n hn4
  obtain ⟨h2, h3, -⟩ := (count_le (bern ω) hc).2 T hrun n hn4
  have hT3 : 3 ≤ T n := by omega
  have hA := h3 hT3
  have hmr : ((n : ℝ) - 3) / 2 ≤ ((T n - 1 : ℕ) : ℝ) := by
    have : n ≤ 2 * (T n - 1) + 3 := by omega
    have : (n : ℝ) ≤ 2 * ((T n - 1 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith
  set m := T n - 1 with hm
  set N₂ := n - T n with hN₂
  have hv : empVar (bern ω) m ≤ 1 / 4 := by
    rw [empVar_bern]
    nlinarith [sq_nonneg (empMean (bern ω) m - 1 / 2)]
  have hsq : 64 * c ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hcm : c / √(m : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by nlinarith)]
    linarith
  set q := (N₂ : ℝ) * √(N₂ : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ^ 2 = (N₂ : ℝ) ^ 3 := by
    rw [hq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hqm : 64 / 17 * c * m ≤ q := by
    have : q * (empVar (bern ω) m + c / √(m : ℝ)) ≤ q * (17 / 64) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0
    nlinarith
  have hqn : 32 / 17 * c * ((n : ℝ) - 3) ≤ q := by nlinarith
  have hsqr : (32 / 17 * c * ((n : ℝ) - 3)) ^ 2 ≤ q ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) hqn 2
  have hnn : 27 / 8 * (n : ℝ) ^ 2 ≤ 1024 / 289 * ((n : ℝ) - 3) ^ 2 := by nlinarith
  rw [← hq2]
  nlinarith [mul_le_mul_of_nonneg_left hnn (sq_nonneg c)]

-- The upper bound on the good event: if every centred sum of `s` rewards with
-- `⌊w²⌋ ≤ s ≤ n` is at most `s/8` in absolute value, then `N₂ ≤ 1 + (8/3) w²`, for `w³ = c n`.
private theorem upper {c : ℝ} (hc : 0 < c) {T : ℕ → ℕ} (ω : Fin n → Bool)
    (hrun : IsRun (bern ω) c T) (hn6 : 6 ≤ n) {w : ℝ} (hw : 0 < w) (hw3 : w ^ 3 = c * n)
    (hw48 : 48 ≤ w ^ 2) (hG : ∀ s ∈ Icc ⌊w ^ 2⌋₊ n, |csum s ω| ≤ s / 8) :
    ((n - T n : ℕ) : ℝ) ≤ 1 + 8 / 3 * w ^ 2 := by
  have hs₀ : 48 ≤ ⌊w ^ 2⌋₊ := Nat.le_floor (by exact_mod_cast hw48)
  have hv : ∀ s, ⌊w ^ 2⌋₊ ≤ s → s ≤ n → 15 / 64 ≤ empVar (bern ω) s := by
    intro s h1 h2
    have hs1 : 1 ≤ s := by omega
    have hg := hG s (mem_Icc.2 ⟨h1, h2⟩)
    rw [empVar_bern, empMean_bern ω hs1]
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs1
    have h8 : |csum s ω / s| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos hs', div_le_iff₀ hs']
      linarith
    obtain ⟨h8a, h8b⟩ := abs_le.1 h8
    nlinarith
  have hw6 : c ^ 2 * (n : ℝ) ^ 2 = (w ^ 2) ^ 3 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hw3]
    ring
  rcases (hrun.count_ge (fun i ↦ bern_mem ω i) hc hn6).2.2 (15 / 64) ⌊w ^ 2⌋₊ (by norm_num) hv
    with h | h
  · have h' : ((n - T n : ℕ) : ℝ) ≤ ⌊w ^ 2⌋₊ := by exact_mod_cast h
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ w ^ 2)
    nlinarith
  · have hN : 2 ≤ n - T n := by have := hrun.bounds' n (by omega); omega
    have hcast : ((n - T n - 1 : ℕ) : ℝ) = ((n - T n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast, hw6] at h
    have hpos : 0 ≤ ((n - T n : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n - T n : ℕ) : ℝ) := by exact_mod_cast hN
      linarith
    have h' : (((n - T n : ℕ) : ℝ) - 1) ^ 3 ≤ (8 / 3 * w ^ 2) ^ 3 := by
      have : (0 : ℝ) ≤ (w ^ 2) ^ 3 := by positivity
      nlinarith
    have := (pow_le_pow_iff_left₀ hpos (by positivity) (by norm_num : 3 ≠ 0)).1 h'
    linarith

-- The final inequality of the lower bound.
private theorem final_alg {n w E M : ℝ} (hn : 10800 ≤ n) (hw48 : 48 ≤ w ^ 2)
    (hwn : w ^ 2 ≤ n / 54) (hM : M = n - 3 / 2 * w ^ 2) (hE0 : 0 ≤ E)
    (hE : E ≤ 1 + 8 / 3 * w ^ 2 + w ^ 2 / 24) :
    w ^ 2 / (20 * n ^ 2) + 1 / (4 * (n - 1)) ≤ (n - E) / (4 * M ^ 2) := by
  have hMpos : 0 < M := by rw [hM]; nlinarith
  have hMn : M ≤ n := by rw [hM]; nlinarith
  have hn1 : 0 < n - 1 := by linarith
  have hnum : 5 / 24 * n * w ^ 2 ≤ (n - E) * (n - 1) - M ^ 2 := by
    rw [hM]
    nlinarith [mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ n by linarith),
      mul_le_mul_of_nonneg_left hwn (sq_nonneg w),
      mul_le_mul_of_nonneg_left hw48 (show (0 : ℝ) ≤ n by linarith)]
  have h1 : (n - E) / (4 * M ^ 2) - 1 / (4 * (n - 1)) =
      ((n - E) * (n - 1) - M ^ 2) / (4 * M ^ 2 * (n - 1)) := by
    field_simp
  have h2 : 4 * M ^ 2 * (n - 1) ≤ 4 * n ^ 3 := by
    have : M ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hMpos.le hMn 2
    nlinarith
  have hn0 : 0 < n := by linarith
  have h3 : w ^ 2 / (20 * n ^ 2) ≤ 5 / 24 * n * w ^ 2 / (4 * n ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ w ^ 2 * n ^ 3 := by positivity
    nlinarith
  have h4 : 5 / 24 * n * w ^ 2 / (4 * n ^ 3) ≤ 5 / 24 * n * w ^ 2 / (4 * M ^ 2 * (n - 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  have h5 : 5 / 24 * n * w ^ 2 / (4 * M ^ 2 * (n - 1)) ≤
      ((n - E) * (n - 1) - M ^ 2) / (4 * M ^ 2 * (n - 1)) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  linarith

-- The final inequality of the upper bound.
private theorem final_upper {n w M m B : ℝ} (hn : 10800 ≤ n) (hw : 200 ≤ w ^ 2)
    (hwn : w ^ 2 ≤ n / 54) (hM : M = n - 3 / 2 * w ^ 2) (hm : m = n - 1 - 8 / 3 * w ^ 2)
    (hB : B ≤ 1 / n ^ 2) :
    M / (4 * m ^ 2) + B / 4 - 1 / (4 * (n - 1)) ≤ 2 * w ^ 2 / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hm9 : 9 / 10 * n ≤ m := by rw [hm]; nlinarith
  have hm0 : 0 < m := by linarith
  have h4m : 3 * n ^ 2 ≤ 4 * m ^ 2 := by nlinarith
  have e : M / (4 * m ^ 2) - 1 / (4 * (n - 1)) = (M * (n - 1) - m ^ 2) / (4 * m ^ 2 * (n - 1)) := by
    field_simp
  have hnum : M * (n - 1) - m ^ 2 ≤ (n - 1) * (1 + 23 / 6 * w ^ 2) := by
    have e2 : M * (n - 1) - m ^ 2 = (n - 1) * (1 + 23 / 6 * w ^ 2) - (8 / 3 * w ^ 2) ^ 2 := by
      rw [hM, hm]; ring
    nlinarith [sq_nonneg (8 / 3 * w ^ 2)]
  have h1 : (M * (n - 1) - m ^ 2) / (4 * m ^ 2 * (n - 1)) ≤ (1 + 23 / 6 * w ^ 2) / (3 * n ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA : 0 ≤ 1 + 23 / 6 * w ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h4m (mul_nonneg hn1.le hA)
    nlinarith [mul_le_mul_of_nonneg_left hnum (show (0 : ℝ) ≤ 3 * n ^ 2 by positivity)]
  have h2 : B / 4 ≤ 1 / (4 * n ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hB
    nlinarith
  have h3 : (1 + 23 / 6 * w ^ 2) / (3 * n ^ 2) + 1 / (4 * n ^ 2) ≤ 2 * w ^ 2 / n ^ 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : 0 < n ^ 2 := by positivity
    nlinarith [mul_pos this this]
  linarith

/-! ### The regret -/

-- Numerical consequences of the hypotheses on `n`, with `w = (c n)^{1/3}`.
private theorem numeric {c : ℝ} (hc : 0 < c) (hn1 : 157464 * c ^ 2 ≤ n)
    (hlog : 64 * Real.log n + 200 ≤ (c * n) ^ ((2 : ℝ) / 3)) :
    (10800 : ℝ) ≤ n ∧ 8192 * c ^ 2 + 3 ≤ n ∧ ∃ w : ℝ, 0 < w ∧ w ^ 3 = c * n ∧
      (c * n) ^ ((2 : ℝ) / 3) = w ^ 2 ∧ 200 ≤ w ^ 2 ∧ w ^ 2 ≤ n / 54 ∧
      64 * Real.log n + 200 ≤ w ^ 2 := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hcn : 0 < c * n := mul_pos hc hn0
  set w := (c * n) ^ ((1 : ℝ) / 3) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hcn _
  have hw3 : w ^ 3 = c * n := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hcn.le]
    norm_num
  have hw2sq : (c * n) ^ ((2 : ℝ) / 3) = w ^ 2 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hcn.le]
    norm_num
  have hlogn : 0 ≤ Real.log n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      rintro h; rw [h] at hn0; simp at hn0)
    exact Real.log_nonneg this
  rw [hw2sq] at hlog
  have hw200 : 200 ≤ w ^ 2 := by linarith
  have hw6 : (w ^ 2) ^ 3 = (c * n) ^ 2 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hw3]
  have hwn : w ^ 2 ≤ n / 54 := by
    have : (w ^ 2) ^ 3 ≤ ((n : ℝ) / 54) ^ 3 := by
      rw [hw6, div_pow, mul_pow]
      have : 0 ≤ (n : ℝ) ^ 2 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
  have hn : (10800 : ℝ) ≤ n := by linarith
  exact ⟨hn, by nlinarith, w, hw0, hw3, hw2sq, hw200, hwn, hlog⟩

-- At most `2^n / n²` sequences leave the good event, when `64 log n + 200 ≤ w²`.
private theorem card_bad_le_inv (hn : (1 : ℝ) ≤ n) {w : ℝ} (hlog : 64 * Real.log n + 200 ≤ w ^ 2) :
    ((badSet n ⌊w ^ 2⌋₊).card : ℝ) ≤ 2 ^ n / (n : ℝ) ^ 2 := by
  have hc := card_bad_le (n := n) ⌊w ^ 2⌋₊
  have hs : 64 * Real.log n + 199 ≤ (⌊w ^ 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (w ^ 2)
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have he1 : Real.exp (-((⌊w ^ 2⌋₊ : ℝ) / 32)) ≤ Real.exp (-(2 * Real.log n + 199 / 32)) :=
    Real.exp_le_exp.2 (by linarith)
  have he2 : Real.exp (-(2 * Real.log n + 199 / 32)) =
      1 / ((n : ℝ) ^ 2 * Real.exp (199 / 32)) := by
    rw [Real.exp_neg, Real.exp_add, show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log hn0, one_div]
  have he3 : (66 : ℝ) ≤ Real.exp (199 / 32) := by
    have h6 : Real.exp 1 ^ 6 ≤ Real.exp (199 / 32) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by norm_num)
    have h1 := Real.exp_one_gt_d9
    have : (66 : ℝ) ≤ Real.exp 1 ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 6)
    linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc ((badSet n ⌊w ^ 2⌋₊).card : ℝ) ≤ 66 * 2 ^ n * Real.exp (-((⌊w ^ 2⌋₊ : ℝ) / 32)) := hc
    _ ≤ 66 * 2 ^ n * (1 / ((n : ℝ) ^ 2 * Real.exp (199 / 32))) := by
        rw [← he2]
        exact mul_le_mul_of_nonneg_left he1 (by positivity)
    _ ≤ 2 ^ n / (n : ℝ) ^ 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < (n : ℝ) ^ 2 := by positivity
        nlinarith [mul_pos h2n this]

-- The mean number of pulls of the second arm is at most `1 + (8/3 + 1/24) w²`.
private theorem mean_count_le {c : ℝ} (hc : 0 < c) (hn : (10800 : ℝ) ≤ n) {w : ℝ} (hw0 : 0 < w)
    (hw3 : w ^ 3 = c * n) (hw200 : 200 ≤ w ^ 2) (hlog : 64 * Real.log n + 200 ≤ w ^ 2)
    (N : (Fin n → Bool) → ℕ) (hrun : ∀ ω, ∃ T, IsRun (bern ω) c T ∧ T n = N ω) :
    (∑ ω, ((n - N ω : ℕ) : ℝ)) / 2 ^ n ≤ 1 + 8 / 3 * w ^ 2 + w ^ 2 / 24 := by
  have hn6 : 6 ≤ n := by exact_mod_cast (show (6 : ℝ) ≤ n by linarith)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hcard := card_bad_le_inv (by linarith) hlog
  have hsure : ∀ ω, ((n - N ω : ℕ) : ℝ) ≤ (n + 1) / 2 := fun ω ↦ by
    obtain ⟨T, hT, hTN⟩ := hrun ω
    have h := ((count_le (bern ω) hc).2 _ hT n (by omega)).1
    have hb := hT.bounds' n (by omega)
    rw [hTN] at h hb
    have hc' : ((n - N ω : ℕ) : ℝ) = n - N ω := by rw [Nat.cast_sub (by omega)]
    have h' : ((n - N ω : ℕ) : ℝ) ≤ N ω + 1 := by exact_mod_cast h
    rw [hc'] at h' ⊢
    linarith
  have hpt : ∀ ω, ((n - N ω : ℕ) : ℝ) ≤ (1 + 8 / 3 * w ^ 2) +
      (if ω ∈ badSet n ⌊w ^ 2⌋₊ then ((n : ℝ) + 1) / 2 else 0) := fun ω ↦ by
    split_ifs with hb
    · have := hsure ω
      nlinarith
    · have hG : ∀ s ∈ Icc ⌊w ^ 2⌋₊ n, |csum s ω| ≤ s / 8 := fun s hs ↦ by
        by_contra hcon
        push Not at hcon
        exact hb (mem_badSet.2 ⟨s, hs, hcon⟩)
      obtain ⟨T, hT, hTN⟩ := hrun ω
      have := upper hc ω hT hn6 hw0 hw3 (by linarith) hG
      rw [hTN] at this
      linarith
  set B := (badSet n ⌊w ^ 2⌋₊).card
  have hsum : ∑ ω, ((n - N ω : ℕ) : ℝ) ≤ 2 ^ n * (1 + 8 / 3 * w ^ 2) + B * (((n : ℝ) + 1) / 2) :=
    calc _ ≤ _ := sum_le_sum fun ω _ ↦ hpt ω
      _ = 2 ^ n * (1 + 8 / 3 * w ^ 2) + B * (((n : ℝ) + 1) / 2) := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube, sum_ite_mem,
            univ_inter, sum_const, nsmul_eq_mul]
  have htail : (B : ℝ) * (((n : ℝ) + 1) / 2) ≤ 2 ^ n * 1 := by
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 : (B : ℝ) * (n : ℝ) ^ 2 ≤ 2 ^ n := by
      rwa [le_div_iff₀ (by positivity)] at hcard
    have h2 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (B : ℝ) * (((n : ℝ) + 1) / 2) ≤ B * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ 2 ^ n * 1 := by linarith
  rw [div_le_iff₀ h2n]
  nlinarith

-- The mean loss is at least `(n - E) / (4 M²)`, for a sure upper bound `M` of the count of the
-- first arm and the mean count `E` of the second arm.
private theorem loss_ge_of (N : (Fin n → Bool) → ℕ) (hN2 : ∀ ω, 2 ≤ N ω)
    (hNle : ∀ ω, N ω ≤ n)
    (hstop : ∀ t (ht : t < n) ω, (t < N ω ↔ t < N (flipAt ⟨t, ht⟩ ω))) {M : ℝ}
    (hNM : ∀ ω, (N ω : ℝ) ≤ M) :
    (n - (∑ ω, ((n - N ω : ℕ) : ℝ)) / 2 ^ n) / (4 * M ^ 2) ≤
      (∑ ω : Fin n → Bool, (empMean (bern ω) (N ω) - 1 / 2) ^ 2) / 2 ^ n := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hwald := sum_csum_stop_sq N hNle hstop
  have hMpos : 0 < M := by
    have := hNM (fun _ ↦ false)
    have : (2 : ℝ) ≤ N (fun _ ↦ false) := by exact_mod_cast hN2 _
    linarith
  have hloss : ∀ ω, csum (N ω) ω ^ 2 * (M ^ 2)⁻¹ ≤ (empMean (bern ω) (N ω) - 1 / 2) ^ 2 :=
    fun ω ↦ by
      have hN1 : 1 ≤ N ω := by have := hN2 ω; omega
      rw [empMean_bern ω hN1, div_pow, ← div_eq_mul_inv]
      have hNpos : (0 : ℝ) < N ω := by exact_mod_cast (show 0 < N ω by omega)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hNpos.le (hNM ω) 2)
  have hsumloss : (∑ ω : Fin n → Bool, (N ω : ℝ) / 4) * (M ^ 2)⁻¹ ≤
      ∑ ω, (empMean (bern ω) (N ω) - 1 / 2) ^ 2 := by
    rw [← hwald, sum_mul]
    exact sum_le_sum fun ω _ ↦ hloss ω
  have e1 : ∑ ω, ((n - N ω : ℕ) : ℝ) = 2 ^ n * n - ∑ ω, (N ω : ℝ) := by
    simp_rw [fun ω ↦ Nat.cast_sub (R := ℝ) (hNle ω)]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube]
  have e2 : ∑ ω : Fin n → Bool, (N ω : ℝ) / 4 = (∑ ω, (N ω : ℝ)) / 4 := by
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [e2] at hsumloss
  rw [e1, le_div_iff₀ h2n]
  have e3 : (n - (2 ^ n * n - ∑ ω, (N ω : ℝ)) / 2 ^ n) / (4 * M ^ 2) * 2 ^ n =
      (∑ ω, (N ω : ℝ)) / 4 * (M ^ 2)⁻¹ := by
    field_simp
    ring
  rw [e3]
  exact hsumloss

-- The mean loss is at most `M / (4 m²) + B / (4 · 2^n)`, for a sure upper bound `M` of the count
-- of the first arm and a lower bound `m > 0` of this count outside a set of `B` sequences.
private theorem loss_le_of (N : (Fin n → Bool) → ℕ) (hN2 : ∀ ω, 2 ≤ N ω)
    (hNle : ∀ ω, N ω ≤ n)
    (hstop : ∀ t (ht : t < n) ω, (t < N ω ↔ t < N (flipAt ⟨t, ht⟩ ω))) {M m : ℝ}
    (hNM : ∀ ω, (N ω : ℝ) ≤ M) (hm : 0 < m) (Bad : Finset (Fin n → Bool))
    (hgood : ∀ ω ∉ Bad, m ≤ N ω) :
    (∑ ω : Fin n → Bool, (empMean (bern ω) (N ω) - 1 / 2) ^ 2) / 2 ^ n ≤
      M / (4 * m ^ 2) + Bad.card / (4 * 2 ^ n) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hwald := sum_csum_stop_sq N hNle hstop
  have hpt : ∀ ω, (empMean (bern ω) (N ω) - 1 / 2) ^ 2 ≤
      csum (N ω) ω ^ 2 / m ^ 2 + (if ω ∈ Bad then 1 / 4 else 0) := fun ω ↦ by
    have hN1 : 1 ≤ N ω := by have := hN2 ω; omega
    have hNpos : (0 : ℝ) < N ω := by exact_mod_cast (show 0 < N ω by omega)
    rw [empMean_bern ω hN1, div_pow]
    have h0 : 0 ≤ csum (N ω) ω ^ 2 / m ^ 2 := by positivity
    split_ifs with hb
    · have habs := abs_csum_le (N ω) ω
      have : csum (N ω) ω ^ 2 ≤ ((N ω : ℝ) / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have : csum (N ω) ω ^ 2 / (N ω : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · rw [add_zero]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hm.le (hgood ω hb) 2)
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) ↦ hpt ω
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← sum_div, hwald] at hsum
  have hNsum : ∑ ω : Fin n → Bool, (N ω : ℝ) / 4 ≤ 2 ^ n * M / 4 := by
    calc ∑ ω : Fin n → Bool, (N ω : ℝ) / 4 ≤ ∑ _ω : Fin n → Bool, M / 4 :=
          sum_le_sum fun ω _ ↦ by linarith [hNM ω]
      _ = 2 ^ n * M / 4 := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube]; ring
  rw [div_le_iff₀ h2n]
  have e : (M / (4 * m ^ 2) + Bad.card / (4 * 2 ^ n)) * 2 ^ n =
      2 ^ n * M / 4 / m ^ 2 + Bad.card * (1 / 4) := by
    field_simp
  rw [e]
  have : (∑ ω : Fin n → Bool, (N ω : ℝ) / 4) / m ^ 2 ≤ 2 ^ n * M / 4 / m ^ 2 :=
    div_le_div_of_nonneg_right hNsum (by positivity)
  linarith

/-- **Chernoff–Hoeffding allocation has regret of order $(c n)^{2/3} / n^2$ when one arm has
variance $0$ and the other variance $1/4$.** Consider two arms: the second always gives the same
reward, and the first gives the rewards $x_0, x_1, \dots$ in the order of its pulls. For $s \ge 1$
let $\bar x_s$ and $v_s$ be the empirical mean and variance (with divisor $s$) of its first $s$
rewards. For $c > 0$, the index of an arm with $s$ samples and empirical variance $v$ is
$B(v, s) = (v + c/\sqrt s)/s$; the second arm has empirical variance $0$. A run is a sequence
$T(t)$, the number of pulls of the first arm in the first $t$ rounds, with $T(4) = 2$ and, for
$t \ge 4$, $T(t+1) = T(t) + 1$ if $B(0, t - T(t)) < B(v_{T(t)}, T(t))$ and $T(t+1) = T(t)$ if
the reverse strict inequality holds, ties being broken in any way. A family of runs, one for
each sequence of rewards, does not look ahead if, for every $j$, whether the first arm is pulled
more than $j$ times in $n$ rounds depends only on its first $j$ rewards. Let the rewards of the
first arm be independent and equal to $0$ or $1$ with probability $1/2$ each, so that its mean is
$1/2$ and its variance $1/4$, let $N_1 = T(n)$, and let
$R_n = \mathbb{E}\bigl[(\bar x_{N_1} - 1/2)^2\bigr] - \frac{1}{4(n-1)}$ be the regret. Then:

1. the run that pulls the first arm on ties does not look ahead;
2. if $n \ge 157464\, c^2$ and $(c n)^{2/3} \ge 64 \log n + 200$, every family of runs that does
   not look ahead satisfies $(c n)^{2/3} / (20 n^2) \le R_n \le 2 (c n)^{2/3} / n^2$.

The term $1 / (4(n - 1))$ is the loss of the best static allocation, which samples the first arm
$n - 1$ times and the second once, and it differs from $1/(4n)$ by less than $1/(2n^2)$ for $n \ge
3$ (neither is formalized).

Source: A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos,
*Upper-confidence-bound algorithms for active learning in multi-armed bandits*, arXiv:1507.04523,
2015 (Section 3.1, Figure 1, p. 4; Remark 3, Section 3.2, p. 5; Section 5.1; Appendix A.3). The rule
is their CH-AS for two arms, with $c = 3\sqrt{\log(1/\delta)/2}$; their regret is the loss minus
that of the best static allocation. Their Remark 3 considers this pair of arms, for which the bound
of their Theorem 1 is vacuous when an arm has variance $0$, and says that the regret would then have
a rate of $n^{-4/3}$; their Section 5.1, which refers to Remark 3, writes the conjectured bound as
$\min\{\lambda_{\min}^{-5/2} \tilde O(n^{-3/2}), \tilde O(n^{-4/3})\}$. For a fixed $c$ the regret
here is of order $n^{-4/3}$. With their $\delta = n^{-5/2}$ it is of order $n^{-4/3} (\log
n)^{1/3}$, which is $\tilde O(n^{-4/3})$: the conjecture on the regret holds up to a logarithmic
factor. The upper bound follows the route of their bound (A.13) (Appendix A.3, p. 16): a lower bound
of the number of pulls on an event of high probability and Wald's second identity for a stopping
time, their Proposition 2 (p. 15). The lower bound uses the same identity with a sure upper bound of
the number of pulls. Derived here: both bounds and their proofs, with sure bounds of the numbers of
pulls and a bound on the probability that the empirical variances leave $[15/64, 1/4]$. -/
theorem loss_sub_mem_Icc {c : ℝ} (hc : 0 < c) :
    (∀ (x x' : ℕ → ℝ) (j t : ℕ), (∀ i < j, x i = x' i) → (j < run x c t ↔ j < run x' c t)) ∧
    ∀ n : ℕ, 157464 * c ^ 2 ≤ n → 64 * Real.log n + 200 ≤ (c * n) ^ ((2 : ℝ) / 3) →
    ∀ T : (ℕ → ℝ) → ℕ → ℕ, (∀ x, IsRun x c (T x)) →
      (∀ (x x' : ℕ → ℝ) (j : ℕ), (∀ i < j, x i = x' i) → (j < T x n ↔ j < T x' n)) →
      (∑ ω : Fin n → Bool, (empMean (bern ω) (T (bern ω) n) - 1 / 2) ^ 2) / 2 ^ n -
          1 / (4 * ((n : ℝ) - 1)) ∈
        Set.Icc ((c * n) ^ ((2 : ℝ) / 3) / (20 * (n : ℝ) ^ 2))
          (2 * (c * n) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ 2) := by
  refine ⟨fun x x' j t h ↦ ?_, fun n hn1 hlog T hT hna ↦ ?_⟩
  · rcases run_agree x x' c j h t with he | ⟨h1, h2⟩
    · rw [he]
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  obtain ⟨hn, hn8192, w, hw0, hw3, hw2sq, hw200, hwn, hlogw⟩ := numeric hc hn1 hlog
  have hn4 : 4 ≤ n := by exact_mod_cast (show (4 : ℝ) ≤ n by linarith)
  have hn6 : 6 ≤ n := by exact_mod_cast (show (6 : ℝ) ≤ n by linarith)
  have hNle : ∀ ω : Fin n → Bool, T (bern ω) n + 2 ≤ n := fun ω ↦ ((hT (bern ω)).bounds' n hn4).2
  have hN2 : ∀ ω : Fin n → Bool, 2 ≤ T (bern ω) n := fun ω ↦ ((hT (bern ω)).bounds' n hn4).1
  have hNM : ∀ ω : Fin n → Bool, (T (bern ω) n : ℝ) ≤ n - 3 / 2 * w ^ 2 := fun ω ↦ by
    have h := lower hc ω (hT (bern ω)) hn hn8192
    have h' : (3 / 2 * w ^ 2) ^ 3 ≤ ((n - T (bern ω) n : ℕ) : ℝ) ^ 3 := by
      have hw6 : (w ^ 2) ^ 3 = c ^ 2 * (n : ℝ) ^ 2 := by
        rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hw3]
        ring
      rw [mul_pow, hw6]
      linarith
    have h'' := (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by norm_num)).1 h'
    rw [Nat.cast_sub (by have := hNle ω; omega)] at h''
    linarith
  have hstop : ∀ t (ht : t < n) (ω : Fin n → Bool),
      (t < T (bern ω) n ↔ t < T (bern (flipAt ⟨t, ht⟩ ω)) n) := fun t ht ω ↦
    hna (bern ω) (bern (flipAt ⟨t, ht⟩ ω)) t fun i hi ↦ (bern_flipAt_ne ht (by omega) ω).symm
  rw [hw2sq]
  constructor
  · -- the lower bound
    have hE := mean_count_le hc hn hw0 hw3 hw200 hlogw (fun ω ↦ T (bern ω) n)
      fun ω ↦ ⟨T (bern ω), hT (bern ω), rfl⟩
    have hL := loss_ge_of (fun ω ↦ T (bern ω) n) hN2 (fun ω ↦ by have := hNle ω; omega) hstop
      hNM
    have hE0 : 0 ≤ (∑ ω : Fin n → Bool, ((n - T (bern ω) n : ℕ) : ℝ)) / 2 ^ n := by positivity
    have hfin := final_alg hn (by linarith) hwn rfl hE0 hE
    linarith
  · -- the upper bound
    have hgood : ∀ ω ∉ badSet n ⌊w ^ 2⌋₊, n - 1 - 8 / 3 * w ^ 2 ≤ (T (bern ω) n : ℝ) :=
      fun ω hb ↦ by
        have hG : ∀ s ∈ Icc ⌊w ^ 2⌋₊ n, |csum s ω| ≤ s / 8 := fun s hs ↦ by
          by_contra hcon
          push Not at hcon
          exact hb (mem_badSet.2 ⟨s, hs, hcon⟩)
        have h := upper hc ω (hT (bern ω)) hn6 hw0 hw3 (by linarith) hG
        rw [Nat.cast_sub (by have := hNle ω; omega)] at h
        linarith
    have hm0 : 0 < (n : ℝ) - 1 - 8 / 3 * w ^ 2 := by nlinarith
    have hU := loss_le_of (fun ω ↦ T (bern ω) n) hN2 (fun ω ↦ by have := hNle ω; omega) hstop
      hNM hm0 (badSet n ⌊w ^ 2⌋₊) hgood
    have hB := card_bad_le_inv (n := n) (by linarith) hlogw
    have hB' : ((badSet n ⌊w ^ 2⌋₊).card : ℝ) / 2 ^ n ≤ 1 / (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hB
        _ = 1 / (n : ℝ) ^ 2 * 2 ^ n := by ring
    have hfin := final_upper hn hw200 hwn rfl rfl hB'
    have e : ((badSet n ⌊w ^ 2⌋₊).card : ℝ) / (4 * 2 ^ n) =
        ((badSet n ⌊w ^ 2⌋₊).card : ℝ) / 2 ^ n / 4 := by ring
    rw [e] at hU
    linarith

end Cslib.MachineLearning.Bandit.VarianceAllocation
