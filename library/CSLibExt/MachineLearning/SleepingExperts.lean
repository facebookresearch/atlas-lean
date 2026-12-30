/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeHoeffding

/-!
# Sleeping experts

Prediction with expert advice on $N$ experts when, in each round $t$, only the experts of a set
$A_t$ are awake. The weights start at $1/N$. In round $t$ the learner plays the weights of the
awake experts, normalized, and suffers their average loss $\hat\ell_t$. The weights of the awake
experts are multiplied by $e^{-\eta \ell_{t,i}}$ and rescaled so that their total is unchanged; the
weights of the sleeping experts are unchanged. The total weight stays $1$, and over the rounds in
which an expert is awake the learner's loss exceeds the expert's loss by at most
$\log N/\eta + \eta T_i/8$, where $T_i$ is the number of those rounds.

## Main results

* The total weight is $1$ in every round, and the regret against each expert over the rounds in
  which it is awake is at most $\log N/\eta + \eta T_i/8$.

When every expert is awake in every round, the regret bound is the Hoeffding bound of
`CSLibExt.MachineLearning.HedgeHoeffding`, which this module does not restate; its one-round step
is applied here to the awake experts.

## References

* Y. Freund, R. E. Schapire, Y. Singer and M. K. Warmuth, *Using and combining predictors that
  specialize*, STOC 1997 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.MachineLearning.SleepingExperts

open Finset Real

variable {N : ℕ}

-- One round: the awake weights are multiplied by `exp (-η ℓᵢ)` and rescaled to keep their total;
-- the sleeping weights are unchanged.
@[nolint docBlame]
noncomputable def step (η : ℝ) (A : Finset (Fin N)) (ℓ w : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if i ∈ A then
    w i * exp (-η * ℓ i) * ((∑ j ∈ A, w j) / ∑ j ∈ A, w j * exp (-η * ℓ j)) else w i

-- The weights at the start of round `t`, from `1 / N`.
@[nolint docBlame]
noncomputable def weights (η : ℝ) (A : ℕ → Finset (Fin N)) (ℓ : ℕ → Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | 0 => fun _ => 1 / N
  | t + 1 => step η (A t) (ℓ t) (weights η A ℓ t)

-- The learner's loss in round `t`: the average loss of the awake experts under the awake weights.
@[nolint docBlame]
noncomputable def learnerLoss (η : ℝ) (A : ℕ → Finset (Fin N)) (ℓ : ℕ → Fin N → ℝ) (t : ℕ) : ℝ :=
  (∑ i ∈ A t, weights η A ℓ t i * ℓ t i) / ∑ i ∈ A t, weights η A ℓ t i

private theorem weights_pos (hN : 0 < N) (η : ℝ) (A : ℕ → Finset (Fin N)) (ℓ : ℕ → Fin N → ℝ) :
    ∀ t i, 0 < weights η A ℓ t i := by
  intro t
  induction t with
  | zero => intro i; simp only [weights]; positivity
  | succ t ih =>
    intro i
    simp only [weights, step]
    split_ifs with hi
    · have hW : 0 < ∑ j ∈ A t, weights η A ℓ t j := sum_pos (fun j _ => ih j) ⟨i, hi⟩
      have hW' : 0 < ∑ j ∈ A t, weights η A ℓ t j * exp (-η * ℓ t j) :=
        sum_pos (fun j _ => mul_pos (ih j) (exp_pos _)) ⟨i, hi⟩
      exact mul_pos (mul_pos (ih i) (exp_pos _)) (div_pos hW hW')
    · exact ih i

private theorem sum_step {η : ℝ} {A : Finset (Fin N)} {ℓ w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    ∑ i, step η A ℓ w i = ∑ i, w i := by
  rw [← sum_add_sum_compl A (step η A ℓ w), ← sum_add_sum_compl A w]
  congr 1
  · rcases A.eq_empty_or_nonempty with hA | hA
    · simp [hA]
    · have hW' : 0 < ∑ j ∈ A, w j * exp (-η * ℓ j) :=
        sum_pos (fun j _ => mul_pos (hw j) (exp_pos _)) hA
      have hA' : ∑ i ∈ A, step η A ℓ w i = ∑ i ∈ A, w i * exp (-η * ℓ i) *
          ((∑ j ∈ A, w j) / ∑ j ∈ A, w j * exp (-η * ℓ j)) :=
        sum_congr rfl fun i hi => by simp only [step, hi, ↓reduceIte]
      rw [hA', ← sum_mul, mul_div_cancel₀ _ hW'.ne']
  · exact sum_congr rfl fun i hi => by simp only [step, mem_compl.1 hi, ↓reduceIte]

private theorem sum_weights (hN : 0 < N) (η : ℝ) (A : ℕ → Finset (Fin N)) (ℓ : ℕ → Fin N → ℝ)
    (t : ℕ) : ∑ i, weights η A ℓ t i = 1 := by
  induction t with
  | zero =>
    simp only [weights, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  | succ t ih => rw [weights, sum_step (weights_pos hN η A ℓ t), ih]

-- Hoeffding's one-round step of Hedge, applied to the experts of a nonempty set `s`.
private theorem awake_hoeffding {η : ℝ} (hη : 0 ≤ η) {s : Finset (Fin N)} (hs : s.Nonempty)
    {w ℓ : Fin N → ℝ} (hw : ∀ i, 0 < w i) (hℓ : ∀ i ∈ s, 0 ≤ ℓ i ∧ ℓ i ≤ 1) :
    ∑ i ∈ s, w i * exp (-η * ℓ i) ≤
      (∑ i ∈ s, w i) * exp (-η * ((∑ i ∈ s, w i * ℓ i) / ∑ i ∈ s, w i) + η ^ 2 / 8) := by
  set e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  have htr : ∀ f : Fin N → ℝ, ∑ j, f (e.symm j) = ∑ i ∈ s, f i := fun f =>
    (Equiv.sum_comp e.symm (fun x : s => f x)).trans (sum_coe_sort s f)
  have h := Hedge.total_update_le_hoeffding (n := s.card) (w := fun j => w (e.symm j))
    (ℓ := fun j => ℓ (e.symm j)) (fun j => hw _) (card_pos.2 hs) hη
    (fun j => (hℓ _ (e.symm j).2).1) (fun j => (hℓ _ (e.symm j).2).2)
  simp only [Hedge.total, Hedge.update, Hedge.roundLoss] at h
  rwa [htr (fun i => w i * exp (-η * ℓ i)), htr w, htr (fun i => w i * ℓ i)] at h

-- One round in which expert `i` is awake raises the logarithm of its weight by at least
-- `η (learner's loss - its loss) - η² / 8`.
private theorem log_weights_succ (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η) {A : ℕ → Finset (Fin N)}
    {ℓ : ℕ → Fin N → ℝ} {t : ℕ} {i : Fin N} (hi : i ∈ A t)
    (hℓ : ∀ j ∈ A t, 0 ≤ ℓ t j ∧ ℓ t j ≤ 1) :
    log (weights η A ℓ t i) + η * (learnerLoss η A ℓ t - ℓ t i) - η ^ 2 / 8 ≤
      log (weights η A ℓ (t + 1) i) := by
  have hw := weights_pos hN η A ℓ t
  set W := ∑ j ∈ A t, weights η A ℓ t j with hWdef
  set W' := ∑ j ∈ A t, weights η A ℓ t j * exp (-η * ℓ t j) with hW'def
  have hW : 0 < W := sum_pos (fun j _ => hw j) ⟨i, hi⟩
  have hW' : 0 < W' := sum_pos (fun j _ => mul_pos (hw j) (exp_pos _)) ⟨i, hi⟩
  have hH := awake_hoeffding hη ⟨i, hi⟩ hw hℓ
  rw [← hWdef, ← hW'def] at hH
  have hlogH := log_le_log hW' hH
  rw [log_mul hW.ne' (exp_pos _).ne', log_exp] at hlogH
  have heq : weights η A ℓ (t + 1) i = weights η A ℓ t i * exp (-η * ℓ t i) * (W / W') := by
    simp only [weights, step, hi, ↓reduceIte, hWdef, hW'def]
  rw [heq, log_mul (mul_pos (hw i) (exp_pos _)).ne' (div_pos hW hW').ne',
    log_mul (hw i).ne' (exp_pos _).ne', log_exp, log_div hW.ne' hW'.ne']
  simp only [learnerLoss]
  rw [← hWdef]
  linarith

/-- **Regret of the sleeping-experts algorithm.** Let $N \ge 1$ experts face, in rounds
$t = 0, 1, 2, \dots$, a set $A_t$ of awake experts and losses $\ell_{t,j}$, and let $\eta > 0$. The
weights start at $w_{0,j} = 1/N$. In round $t$ the learner suffers
$\hat\ell_t = \sum_{j \in A_t} w_{t,j}\, \ell_{t,j} / \sum_{j \in A_t} w_{t,j}$ (zero when $A_t$ is
empty), and the weights become

$$w_{t+1,j} = w_{t,j}\, e^{-\eta \ell_{t,j}} \,
  \frac{\sum_{k \in A_t} w_{t,k}}{\sum_{k \in A_t} w_{t,k}\, e^{-\eta \ell_{t,k}}}$$

for $j \in A_t$ and $w_{t+1,j} = w_{t,j}$ otherwise. Then $\sum_j w_{t,j} = 1$ for every $t$. If
moreover $\ell_{t,j} \in [0, 1]$ for every $t < T$ and every $j \in A_t$, then for every expert $i$,

$$\sum_{t < T,\ i \in A_t} \bigl(\hat\ell_t - \ell_{t,i}\bigr)
  \le \frac{\log N}{\eta} + \frac{\eta\, T_i}{8},$$

where $T_i$ is the number of rounds $t < T$ with $i \in A_t$ and $\log$ is the natural logarithm.

Source: derived here. Background: Y. Freund, R. E. Schapire, Y. Singer and M. K. Warmuth, *Using
and combining predictors that specialize*, STOC 1997 (not read; unverified). -/
theorem sum_weights_eq_one_and_regret_le (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    (A : ℕ → Finset (Fin N)) (ℓ : ℕ → Fin N → ℝ) :
    (∀ t, ∑ j, weights η A ℓ t j = 1) ∧
    ∀ T, (∀ t < T, ∀ j ∈ A t, 0 ≤ ℓ t j ∧ ℓ t j ≤ 1) → ∀ i : Fin N,
      ∑ t ∈ (range T).filter (fun t => i ∈ A t), (learnerLoss η A ℓ t - ℓ t i) ≤
        log N / η + η * ((range T).filter (fun t => i ∈ A t)).card / 8 := by
  refine ⟨sum_weights hN η A ℓ, fun T hℓ i => ?_⟩
  -- the logarithm of the weight of expert `i` after `T` rounds
  have hgrow : ∀ T', T' ≤ T → log (1 / N) + η * ∑ t ∈ (range T').filter (fun t => i ∈ A t),
      (learnerLoss η A ℓ t - ℓ t i) - η ^ 2 / 8 * ((range T').filter (fun t => i ∈ A t)).card ≤
      log (weights η A ℓ T' i) := by
    intro T' hT'
    induction T' with
    | zero => simp [weights]
    | succ T' ih =>
      have ih' := ih (Nat.le_of_succ_le hT')
      rw [range_add_one, filter_insert]
      by_cases hi : i ∈ A T'
      · simp only [hi, ↓reduceIte]
        rw [sum_insert (by simp), card_insert_of_notMem (by simp)]
        have hstep := log_weights_succ hN hη.le hi (hℓ T' hT')
        push_cast
        nlinarith
      · simp only [hi, ↓reduceIte]
        have heq : weights η A ℓ (T' + 1) i = weights η A ℓ T' i := by
          simp only [weights, step, hi, ↓reduceIte]
        rw [heq]
        exact ih'
  have hlow := hgrow T le_rfl
  -- the weight of expert `i` is at most the total weight `1`
  have hle : weights η A ℓ T i ≤ 1 := by
    rw [← sum_weights hN η A ℓ T]
    exact single_le_sum (fun j _ => (weights_pos hN η A ℓ T j).le) (mem_univ i)
  have hlog0 : log (weights η A ℓ T i) ≤ 0 :=
    log_nonpos (weights_pos hN η A ℓ T i).le hle
  rw [one_div, log_inv] at hlow
  set R := ∑ t ∈ (range T).filter (fun t => i ∈ A t), (learnerLoss η A ℓ t - ℓ t i)
  set Ti : ℝ := (((range T).filter (fun t => i ∈ A t)).card : ℝ)
  have key : η * R ≤ η * (log N / η + η * Ti / 8) := by
    rw [mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hη

end Cslib.MachineLearning.SleepingExperts
