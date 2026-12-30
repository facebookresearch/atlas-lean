/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AveragedValueIteration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Averaged value iteration with a generative model: sample complexity

With a generative model, every iteration of averaged value iteration draws `m` next states from
every state-action pair and replaces `P v_k` by their average. The samples are modelled by the
product law on the finite set of sample arrays: the probability of a set of arrays is the sum, over
its arrays, of the products of the transition probabilities.

The proof uses one exponential inequality. For weights `c_j ∈ [-1, 1]`, a weighted sum `S` of the
errors of the first `K` iterations at one pair, the matching sum `W` of conditional variances, and
`|λ| ≤ m/(2H)`, one has `E exp(λ S - λ² W) ≤ 1`, by induction over the batches. It gives
`P(S ≥ 2√(Vι) + 4Hι/m and W ≤ V) ≤ e^{-ι}` for every number `V`, which is used three times: for the
discounted sums of errors, for single errors, and, with a bound `V` that the first two events
make valid, for the discounted sums again. The bounds of
`CSLibExt.Algorithms.Lean.MDP.AveragedValueIteration` then give the result.

## References

* [T. Kozuno, W. Yang, N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi Azar,
  M. Valko, R. Munos, O. Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with a
  Generative Model is Minimax Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and
  Appendices C to E)][kozuno2022kl]
* M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model*, Machine Learning 91 (2013) (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-! ### Weighted sums under a transition law -/

section Weighted

variable {M : MDP S A ℝ} (hM : M.Stochastic)
include hM

-- A weighted sum of a function bounded above by `c` is at most `c`.
private theorem wsum_lec {x : S} {a : A} {f : S → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c) :
    ∑ y, M.prob x a y * f y ≤ c := by
  calc ∑ y, M.prob x a y * f y ≤ ∑ y, M.prob x a y * c :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hM.1 x a y)
    _ = c := by rw [← sum_mul, hM.2 x a, one_mul]

-- A weighted sum of a function bounded below by `c` is at least `c`.
private theorem cwsum_le {x : S} {a : A} {f : S → ℝ} {c : ℝ} (h : ∀ y, c ≤ f y) :
    c ≤ ∑ y, M.prob x a y * f y := by
  calc c = ∑ y, M.prob x a y * c := by rw [← sum_mul, hM.2 x a, one_mul]
    _ ≤ ∑ y, M.prob x a y * f y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hM.1 x a y)

end Weighted

/-! ### Products of transition probabilities -/

section Product

variable [Fintype A] [DecidableEq S] [DecidableEq A] {M : MDP S A ℝ} (hM : M.Stochastic)
include hM

-- The marginal of one coordinate of a product of transition laws.
private theorem sum_prod_prob_mul (x : S) (a : A) (G : S → ℝ) :
    ∑ c : S → A → S, (∏ x', ∏ a', M.prob x' a' (c x' a')) * G (c x a) =
      ∑ s, M.prob x a s * G s := by
  set h : S → A → S → ℝ := fun x' a' s => M.prob x' a' s * if x' = x ∧ a' = a then G s else 1
  have e1 : ∀ c : S → A → S, (∏ x', ∏ a', M.prob x' a' (c x' a')) * G (c x a) =
      ∏ x', ∏ a', h x' a' (c x' a') := fun c => by
    simp only [h, prod_mul_distrib]
    congr 1
    rw [prod_eq_single x (fun x' _ hx' => prod_eq_one fun a' _ => by simp [hx'])
      (by simp), prod_eq_single a (fun a' _ ha' => by simp [ha']) (by simp)]
    simp
  have e2 : ∑ c : S → A → S, ∏ x', ∏ a', h x' a' (c x' a') =
      ∏ x', ∏ a', ∑ s, h x' a' s := by
    have h1 := Fintype.prod_sum (fun x' (c' : A → S) => ∏ a', h x' a' (c' a'))
    beta_reduce at h1
    rw [← h1]
    exact prod_congr rfl fun x' _ => (Fintype.prod_sum (fun a' s => h x' a' s)).symm
  have e3 : ∀ x' a', ∑ s, h x' a' s = if x' = x ∧ a' = a then ∑ s, M.prob x a s * G s else 1 :=
    fun x' a' => by
      by_cases hxa : x' = x ∧ a' = a
      · obtain ⟨rfl, rfl⟩ := hxa; simp [h]
      · simp only [h, hxa, ↓reduceIte, mul_one]; exact hM.2 x' a'
  rw [sum_congr rfl fun c _ => e1 c, e2]
  simp only [e3]
  rw [prod_eq_single x (fun x' _ hx' => prod_eq_one fun a' _ => by simp [hx']) (by simp),
    prod_eq_single a (fun a' _ ha' => by simp [ha']) (by simp)]
  simp

-- The law of one batch of samples: `m` samples from every pair.
private theorem sum_batch_prod (m : ℕ) (x : S) (a : A) (G : S → ℝ) :
    ∑ b : Fin m → S → A → S, (∏ i, ∏ x', ∏ a', M.prob x' a' (b i x' a')) * ∏ i, G (b i x a) =
      (∑ s, M.prob x a s * G s) ^ m := by
  have h1 := Fintype.prod_sum (fun (_ : Fin m) (c : S → A → S) =>
    (∏ x', ∏ a', M.prob x' a' (c x' a')) * G (c x a))
  beta_reduce at h1
  rw [show (fun b : Fin m → S → A → S => (∏ i, ∏ x', ∏ a', M.prob x' a' (b i x' a')) *
      ∏ i, G (b i x a)) = fun b => ∏ i, ((∏ x', ∏ a', M.prob x' a' (b i x' a')) * G (b i x a))
      from funext fun b => (prod_mul_distrib).symm, ← h1]
  simp only [sum_prod_prob_mul hM, prod_const, card_univ, Fintype.card_fin]

-- The batch laws have total mass one.
private theorem sum_batch [Nonempty S] [Nonempty A] (m : ℕ) :
    ∑ b : Fin m → S → A → S, ∏ i, ∏ x', ∏ a', M.prob x' a' (b i x' a') = 1 := by
  have := sum_batch_prod hM m (Classical.arbitrary S) (Classical.arbitrary A) (fun _ => 1)
  simp only [prod_const_one, mul_one, hM.2, one_pow] at this
  exact this

end Product

/-! ### The sampled iteration -/

section Sampled

variable [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- The sampled update rule: iteration `k + 1` averages `v_k` over batch `k`.
private noncomputable def sampleQ (M : MDP S A ℝ) (γ : ℝ) {K m : ℕ}
    (y : Fin K → Fin m → S → A → S) : ℕ → (S → ℝ) → S → A → ℝ :=
  fun k v x a => M.reward x a + γ / m * ∑ i, if h : k < K then v (y ⟨k, h⟩ i x a) else 0

omit [Fintype S] in
-- The iteration after `k` steps depends only on the first `k` update rules.
private theorem avgIter_congr {Q Q' : ℕ → (S → ℝ) → S → A → ℝ} :
    ∀ k, (∀ j < k, Q j = Q' j) → avgIter γ Q k = avgIter γ Q' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have e := ih fun j hj => h j (by omega)
    have hk := h k (by omega)
    simp only [avgIter, e, hk]

omit [Fintype S] in
-- Adding a batch does not change the first `K` iterations.
private theorem avgIter_snoc {K m : ℕ} (z : Fin K → Fin m → S → A → S)
    (b : Fin m → S → A → S) {k : ℕ} (hk : k ≤ K) :
    avgIter γ (sampleQ M γ (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S)) k =
      avgIter γ (sampleQ M γ z) k := by
  refine avgIter_congr k fun j hj => ?_
  funext v x a
  simp only [sampleQ]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [show j < K + 1 by omega, show j < K by omega, ↓reduceDIte]
  congr 1
  have : (⟨j, by omega⟩ : Fin (K + 1)) = Fin.castSucc ⟨j, by omega⟩ := rfl
  rw [this, Fin.snoc_castSucc]

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The update rule of the last batch.
private theorem sampleQ_snoc_last {K m : ℕ} (z : Fin K → Fin m → S → A → S)
    (b : Fin m → S → A → S) (v : S → ℝ) (x : S) (a : A) :
    sampleQ M γ (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) K v x a =
      M.reward x a + γ / m * ∑ i, v (b i x a) := by
  simp only [sampleQ]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [show K < K + 1 by omega, ↓reduceDIte]
  have : (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K := rfl
  rw [this, Fin.snoc_last]

variable (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [Fintype S] in
include hγ0 in
-- If the update rule preserves the bound `H`, so do the values `v_k`.
private theorem abs_avg_snd_le {Q : ℕ → (S → ℝ) → S → A → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hQ : ∀ k (f : S → ℝ) x a, (∀ y, |f y| ≤ H) → |Q k f x a| ≤ H) :
    ∀ k x, |(avgIter γ Q k).2 x| ≤ H := by
  intro k
  induction k with
  | zero => intro x; simp [avgIter, hH]
  | succ k ih =>
    intro x
    obtain ⟨b1, -, hb1⟩ := exists_mem_eq_sup' univ_nonempty
      (fun a => Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a)
    obtain ⟨b0, -, hb0⟩ := exists_mem_eq_sup' univ_nonempty ((avgIter γ Q k).1 x)
    have h1 : (avgIter γ Q k).1 x b1 ≤ univ.sup' univ_nonempty ((avgIter γ Q k).1 x) :=
      le_sup' _ (mem_univ _)
    have h2 : Q k (avgIter γ Q k).2 x b0 + γ * (avgIter γ Q k).1 x b0 ≤ univ.sup' univ_nonempty
        (fun a => Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a) :=
      le_sup' (fun a => Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a) (mem_univ _)
    have q1 := abs_le.1 (hQ k _ x b1 ih)
    have q0 := abs_le.1 (hQ k _ x b0 ih)
    change |univ.sup' univ_nonempty
      (fun a => Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a) -
        γ * univ.sup' univ_nonempty ((avgIter γ Q k).1 x)| ≤ H
    rw [abs_le]
    constructor
    · rw [hb0]; linarith
    · rw [hb1]; nlinarith

omit [Fintype S] in
include hr hγ0 hγ1 in
-- The values `v_k` of the sampled iteration are bounded by `H`.
private theorem abs_sample_snd_le {K m : ℕ} (y : Fin K → Fin m → S → A → S) (k : ℕ) (x : S) :
    |(avgIter γ (sampleQ M γ y) k).2 x| ≤ 1 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hH1 : 1 ≤ 1 / (1 - γ) := by rw [le_div_iff₀ h1γ]; linarith
  have hγH : γ * (1 / (1 - γ)) = 1 / (1 - γ) - 1 := by field_simp; ring
  refine abs_avg_snd_le hγ0 (by linarith) (fun k f x a hf => ?_) k x
  simp only [sampleQ]
  have hs : |∑ i : Fin m, (if h : k < K then f (y ⟨k, h⟩ i x a) else 0)| ≤ m * (1 / (1 - γ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin m, |(if h : k < K then f (y ⟨k, h⟩ i x a) else 0)|
        ≤ ∑ _i : Fin m, 1 / (1 - γ) := sum_le_sum fun i _ => by
          split_ifs
          · exact hf _
          · simp only [abs_zero]; linarith
      _ = m * (1 / (1 - γ)) := by simp
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.cast_zero, div_zero, zero_mul, add_zero]
    linarith [hr x a]
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    calc |M.reward x a + γ / m * ∑ i, (if h : k < K then f (y ⟨k, h⟩ i x a) else 0)|
        ≤ |M.reward x a| + γ / m * |∑ i, (if h : k < K then f (y ⟨k, h⟩ i x a) else 0)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / m)]
      _ ≤ 1 + γ / m * (m * (1 / (1 - γ))) := by
          gcongr
          exact hr x a
      _ = 1 / (1 - γ) := by field_simp; ring

end Sampled

/-! ### One exponential bound for weighted sums of errors -/

section Exponential

variable [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] {M : MDP S A ℝ} {γ : ℝ}

-- The variance of `f` under the transition law from `(x, a)`.
private noncomputable def var (M : MDP S A ℝ) (f : S → ℝ) (x : S) (a : A) : ℝ :=
  ∑ s, M.prob x a s * (f s - ∑ z, M.prob x a z * f z) ^ 2

-- The probability of one batch.
private noncomputable def batchW (M : MDP S A ℝ) {m : ℕ} (b : Fin m → S → A → S) : ℝ :=
  ∏ i, ∏ x', ∏ a', M.prob x' a' (b i x' a')

-- The probability of `K` batches.
private noncomputable def sampleW (M : MDP S A ℝ) {K m : ℕ} (y : Fin K → Fin m → S → A → S) :
    ℝ :=
  ∏ k, batchW M (y k)

-- The error of iteration `j + 1` of the sampled iteration.
private noncomputable def sErr (M : MDP S A ℝ) (γ : ℝ) {K m : ℕ}
    (y : Fin K → Fin m → S → A → S) (j : ℕ) (x : S) (a : A) : ℝ :=
  sampleQ M γ y j (avgIter γ (sampleQ M γ y) j).2 x a -
    qValue M γ (avgIter γ (sampleQ M γ y) j).2 x a

-- The weighted sum of the errors of the first `K` iterations.
private noncomputable def errS (M : MDP S A ℝ) (γ : ℝ) {K m : ℕ} (c : ℕ → ℝ)
    (y : Fin K → Fin m → S → A → S) (x : S) (a : A) : ℝ :=
  ∑ j ∈ range K, c j * sErr M γ y j x a

-- The matching weighted sum of conditional variances.
private noncomputable def errW (M : MDP S A ℝ) (γ : ℝ) {K m : ℕ} (c : ℕ → ℝ)
    (y : Fin K → Fin m → S → A → S) (x : S) (a : A) : ℝ :=
  ∑ j ∈ range K, c j ^ 2 * (γ ^ 2 / m) * var M (avgIter γ (sampleQ M γ y) j).2 x a

variable (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [Nonempty A] in
include hM in
-- One batch: `E exp(t ∑_i (f(Y_i) - P f)) ≤ exp(m t² Var f)` when `2 H |t| ≤ 1` and `|f| ≤ H`.
private theorem sum_batch_exp_le {m : ℕ} (x : S) (a : A) (f : S → ℝ) {H t : ℝ}
    (hf : ∀ s, |f s| ≤ H) (ht : |t| * (2 * H) ≤ 1) :
    ∑ b : Fin m → S → A → S, batchW M b *
        Real.exp (∑ i, t * (f (b i x a) - ∑ z, M.prob x a z * f z)) ≤
      Real.exp (m * t ^ 2 * var M f x a) := by
  set mu := ∑ z, M.prob x a z * f z with hmudef
  have hmu : |mu| ≤ H := by
    rw [abs_le]
    exact ⟨cwsum_le hM fun s => (abs_le.1 (hf s)).1, wsum_lec hM fun s => (abs_le.1 (hf s)).2⟩
  have hu : ∀ s, |t * (f s - mu)| ≤ 1 := fun s => by
    rw [abs_mul]
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hf s]))
      (abs_nonneg t)
  have hexp : ∀ s, Real.exp (t * (f s - mu)) ≤ 1 + t * (f s - mu) + (t * (f s - mu)) ^ 2 :=
    fun s => by
      have := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hu s))
      linarith [this.2]
  have hsum : ∑ s, M.prob x a s * Real.exp (t * (f s - mu)) ≤ Real.exp (t ^ 2 * var M f x a) := by
    calc ∑ s, M.prob x a s * Real.exp (t * (f s - mu))
        ≤ ∑ s, M.prob x a s * (1 + t * (f s - mu) + (t * (f s - mu)) ^ 2) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hexp s) (hM.1 x a s)
      _ = 1 + t ^ 2 * var M f x a := by
          have h1 : ∑ s, M.prob x a s * (f s - mu) = 0 := by
            simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM.2 x a, one_mul, hmudef, sub_self]
          have e : ∀ s, M.prob x a s * (1 + t * (f s - mu) + (t * (f s - mu)) ^ 2) =
              M.prob x a s + t * (M.prob x a s * (f s - mu)) +
                t ^ 2 * (M.prob x a s * (f s - mu) ^ 2) := fun s => by ring
          rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_add_distrib, ← mul_sum,
            ← mul_sum, h1, hM.2 x a, var]
          ring
      _ ≤ Real.exp (t ^ 2 * var M f x a) := by
          have := Real.add_one_le_exp (t ^ 2 * var M f x a); linarith
  have e : ∀ b : Fin m → S → A → S, Real.exp (∑ i, t * (f (b i x a) - mu)) =
      ∏ i, Real.exp (t * (f (b i x a) - mu)) := fun b => Real.exp_sum _ _
  simp only [e, batchW]
  rw [sum_batch_prod hM m x a (fun s => Real.exp (t * (f s - mu)))]
  calc (∑ s, M.prob x a s * Real.exp (t * (f s - mu))) ^ m
      ≤ Real.exp (t ^ 2 * var M f x a) ^ m :=
        pow_le_pow_left₀ (sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (Real.exp_pos _).le)
          hsum m
    _ = Real.exp (m * t ^ 2 * var M f x a) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] in
-- Adding a batch does not change the update rules of the first `K` iterations.
private theorem sampleQ_snoc_lt {K m : ℕ} (z : Fin K → Fin m → S → A → S)
    (b : Fin m → S → A → S) {j : ℕ} (hj : j < K) :
    sampleQ M γ (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) j = sampleQ M γ z j := by
  funext v x a
  simp only [sampleQ]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [show j < K + 1 by omega, hj, ↓reduceDIte]
  have : (⟨j, by omega⟩ : Fin (K + 1)) = Fin.castSucc ⟨j, hj⟩ := rfl
  rw [this, Fin.snoc_castSucc]

include hM hr hγ0 hγ1 in
-- The single exponential bound: `E exp(λ ∑_j c_j ε_j - λ² ∑_j c_j² (γ²/m) Var(v_j)) ≤ 1` for
-- `|c_j| ≤ 1` and `|λ| ≤ m/(2H)`.
private theorem sum_exp_errS_le {m : ℕ} (hm : 0 < m) (x : S) (a : A) {c : ℕ → ℝ}
    (hc : ∀ j, |c j| ≤ 1) {lam : ℝ} (hlam : |lam| ≤ m / (2 * (1 / (1 - γ)))) :
    ∀ K, ∑ y : Fin K → Fin m → S → A → S, sampleW M y *
      Real.exp (lam * errS M γ c y x a - lam ^ 2 * errW M γ c y x a) ≤ 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hH1 : 1 ≤ 1 / (1 - γ) := by rw [le_div_iff₀ h1γ]; linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro K
  induction K with
  | zero => simp [sampleW, errS, errW]
  | succ K ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin m → S → A → S) _ _ (fun p => rfl),
      Fintype.sum_prod_type, sum_comm]
    refine le_trans (sum_le_sum fun z _ => ?_) ih
    set f := (avgIter γ (sampleQ M γ z) K).2
    set mu := ∑ s, M.prob x a s * f s
    set t := lam * c K * γ / m
    have hf : ∀ s, |f s| ≤ 1 / (1 - γ) := fun s => abs_sample_snd_le hr hγ0 hγ1 z K s
    have ht : |t| * (2 * (1 / (1 - γ))) ≤ 1 := by
      have h2 : |t| = |lam| * |c K| * γ / m := by
        simp only [t, abs_div, abs_mul, abs_of_nonneg hγ0, abs_of_pos hmR]
      rw [h2]
      have := mul_le_mul (mul_le_mul hlam (hc K) (abs_nonneg _) (by positivity)) hγ1.le
        (by positivity) (by positivity)
      rw [div_mul_eq_mul_div, div_le_one hmR]
      calc |lam| * |c K| * γ * (2 * (1 / (1 - γ))) ≤ m / (2 * (1 / (1 - γ))) * 1 * 1 *
            (2 * (1 / (1 - γ))) := by gcongr
        _ = m := by field_simp
    have hS : ∀ b, errS M γ c (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) x a =
        errS M γ c z x a + c K * ∑ i, γ / m * (f (b i x a) - mu) := fun b => by
      rw [errS, sum_range_succ, errS]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [sErr, avgIter_snoc z b hj.le, sampleQ_snoc_lt z b hj]
      · simp only [sErr, avgIter_snoc z b le_rfl, sampleQ_snoc_last, qValue]
        rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    have hW : ∀ b, errW M γ c (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) x a =
        errW M γ c z x a + c K ^ 2 * (γ ^ 2 / m) * var M f x a := fun b => by
      rw [errW, sum_range_succ, errW]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [avgIter_snoc z b hj.le]
      · simp only [avgIter_snoc z b le_rfl, f]
    have hw : ∀ b, sampleW M (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) =
        sampleW M z * batchW M b := fun b => by
      simp only [sampleW, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit : ∀ b, sampleW M (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) *
        Real.exp (lam * errS M γ c (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) x a -
          lam ^ 2 * errW M γ c (Fin.snoc z b : Fin (K + 1) → Fin m → S → A → S) x a) =
        sampleW M z * Real.exp (lam * errS M γ c z x a - lam ^ 2 * errW M γ c z x a) *
          Real.exp (-(lam ^ 2 * (c K ^ 2 * (γ ^ 2 / m) * var M f x a))) *
          (batchW M b * Real.exp (∑ i, t * (f (b i x a) - mu))) := fun b => by
      rw [hw, hS, hW]
      have e : lam * (errS M γ c z x a + c K * ∑ i, γ / m * (f (b i x a) - mu)) -
          lam ^ 2 * (errW M γ c z x a + c K ^ 2 * (γ ^ 2 / m) * var M f x a) =
          (lam * errS M γ c z x a - lam ^ 2 * errW M γ c z x a) +
            (-(lam ^ 2 * (c K ^ 2 * (γ ^ 2 / m) * var M f x a))) +
            ∑ i, t * (f (b i x a) - mu) := by
        have hsum : ∑ i, t * (f (b i x a) - mu) =
            lam * (c K * ∑ i, γ / m * (f (b i x a) - mu)) := by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by simp only [t]; ring
        rw [hsum]
        ring
      rw [e, Real.exp_add, Real.exp_add]
      ring
    simp only [Fin.snocEquiv_apply, hsplit]
    rw [← mul_sum]
    have hb := sum_batch_exp_le hM (m := m) x a f hf ht
    have hpos : 0 ≤ sampleW M z * Real.exp (lam * errS M γ c z x a - lam ^ 2 * errW M γ c z x a) *
        Real.exp (-(lam ^ 2 * (c K ^ 2 * (γ ^ 2 / m) * var M f x a))) := by
      refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
      exact prod_nonneg fun k _ => prod_nonneg fun i _ => prod_nonneg fun x' _ =>
        prod_nonneg fun a' _ => hM.1 _ _ _
    calc _ ≤ sampleW M z * Real.exp (lam * errS M γ c z x a - lam ^ 2 * errW M γ c z x a) *
          Real.exp (-(lam ^ 2 * (c K ^ 2 * (γ ^ 2 / m) * var M f x a))) *
          Real.exp (m * t ^ 2 * var M f x a) := mul_le_mul_of_nonneg_left hb hpos
      _ = sampleW M z * Real.exp (lam * errS M γ c z x a - lam ^ 2 * errW M γ c z x a) := by
        rw [mul_assoc, ← Real.exp_add]
        have : -(lam ^ 2 * (c K ^ 2 * (γ ^ 2 / m) * var M f x a)) +
            m * t ^ 2 * var M f x a = 0 := by
          simp only [t]; field_simp; ring
        rw [this, Real.exp_zero, mul_one]

end Exponential

/-! ### From the exponential bound to tail bounds -/

-- If `E exp(λ S - λ² W) ≤ 1` for `|λ| ≤ Λ`, then `P(S ≥ 2√(Vι) + 2ι/Λ and W ≤ V) ≤ e^{-ι}`.
private theorem sum_indicator_le {Y : Type*} [Fintype Y] (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y)
    (Sf Wf : Y → ℝ) {Λ ι V : ℝ} (hΛ : 0 < Λ) (hι : 0 < ι) (hV : 0 ≤ V)
    (h : ∀ lam, |lam| ≤ Λ → ∑ y, ρ y * Real.exp (lam * Sf y - lam ^ 2 * Wf y) ≤ 1) :
    ∑ y, ρ y * (if 2 * √(V * ι) + 2 * ι / Λ ≤ Sf y ∧ Wf y ≤ V then 1 else 0) ≤
      Real.exp (-ι) := by
  have hsι : 0 < √ι := Real.sqrt_pos.2 hι
  have hsV : 0 ≤ √V := Real.sqrt_nonneg V
  have hVι : √(V * ι) = √V * √ι := Real.sqrt_mul hV ι
  -- A good choice of `λ`.
  obtain ⟨lam, hlam0, hlamΛ, hkey⟩ : ∃ lam, 0 ≤ lam ∧ lam ≤ Λ ∧
      ι ≤ lam * (2 * √(V * ι) + 2 * ι / Λ) - lam ^ 2 * V := by
    by_cases hc : Λ * √V ≤ √ι
    · refine ⟨Λ, hΛ.le, le_rfl, ?_⟩
      rw [hVι]
      have h1 : Λ * (2 * ι / Λ) = 2 * ι := by field_simp
      have h2 : Λ ^ 2 * V = (Λ * √V) ^ 2 := by rw [mul_pow, Real.sq_sqrt hV]
      have h3 : (Λ * √V) ^ 2 ≤ Λ * √V * √ι := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hc (by positivity)
      nlinarith [mul_pos hΛ hsι]
    · push Not at hc
      have hV0 : 0 < √V := by
        by_contra h0; push Not at h0
        have : √V = 0 := le_antisymm h0 hsV
        rw [this, mul_zero] at hc; linarith
      refine ⟨√ι / √V, by positivity, by rw [div_le_iff₀ hV0]; linarith, ?_⟩
      rw [hVι]
      have h1 : √ι / √V * (2 * (√V * √ι)) = 2 * ι := by
        field_simp; rw [Real.sq_sqrt hι.le]
      have h2 : (√ι / √V) ^ 2 * V = ι := by
        have hVpos : 0 < V := Real.sqrt_pos.1 hV0
        rw [div_pow, Real.sq_sqrt hι.le, Real.sq_sqrt hV]; field_simp
      have h3 : 0 ≤ √ι / √V * (2 * ι / Λ) := by positivity
      nlinarith
  have hpt : ∀ y, ρ y * (if 2 * √(V * ι) + 2 * ι / Λ ≤ Sf y ∧ Wf y ≤ V then 1 else 0) ≤
      ρ y * Real.exp (lam * Sf y - lam ^ 2 * Wf y) * Real.exp (-ι) := fun y => by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hρ y)
    split_ifs with hev
    · rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h1 := mul_le_mul_of_nonneg_left hev.1 hlam0
      have h2 := mul_le_mul_of_nonneg_left hev.2 (sq_nonneg lam)
      linarith
    · positivity
  calc _ ≤ ∑ y, ρ y * Real.exp (lam * Sf y - lam ^ 2 * Wf y) * Real.exp (-ι) := sum_le_sum
        fun y _ => hpt y
    _ = (∑ y, ρ y * Real.exp (lam * Sf y - lam ^ 2 * Wf y)) * Real.exp (-ι) := by
        rw [sum_mul]
    _ ≤ 1 * Real.exp (-ι) := by
        gcongr
        exact h lam (by rw [abs_of_nonneg hlam0]; exact hlamΛ)
    _ = Real.exp (-ι) := one_mul _

/-! ### The events -/

section Events

variable [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] {M : MDP S A ℝ} {γ : ℝ}

-- The weights of `E_{k+1} = ∑_{j ≤ k} γ^{k-j} ε_j`.
private noncomputable def wa (γ : ℝ) (k : ℕ) : ℕ → ℝ := fun j => if j ≤ k then γ ^ (k - j) else 0

-- The weights of `ε_k`.
private noncomputable def wb (k : ℕ) : ℕ → ℝ := fun j => if j = k then 1 else 0

omit [DecidableEq S] [DecidableEq A] in
-- `errS` with the weights `wa k` is `E_{k+1}`.
private theorem errS_wa {K m : ℕ} (y : Fin K → Fin m → S → A → S) {k : ℕ} (hk : k < K)
    (x : S) (a : A) :
    errS M γ (wa γ k) y x a = ∑ j ∈ range (k + 1), γ ^ (k + 1 - 1 - j) * sErr M γ y j x a := by
  rw [errS, ← sum_subset (range_subset_range.2 (show k + 1 ≤ K by omega))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [wa, show j ≤ k by omega, ↓reduceIte, Nat.add_sub_cancel]
  · intro j _ hj
    rw [mem_range] at hj
    simp only [wa, show ¬ j ≤ k by omega, ↓reduceIte, zero_mul]

omit [DecidableEq S] [DecidableEq A] in
-- `errS` with the weights `wb k` is `ε_k`.
private theorem errS_wb {K m : ℕ} (y : Fin K → Fin m → S → A → S) {k : ℕ} (hk : k < K)
    (x : S) (a : A) : errS M γ (wb k) y x a = sErr M γ y k x a := by
  rw [errS, sum_eq_single k (fun j _ hj => by simp [wb, hj]) (fun h => absurd (mem_range.2 hk) h)]
  simp [wb]

omit [DecidableEq S] [DecidableEq A] in
-- Changing the sign of the weights changes the sign of `errS`.
private theorem errS_neg {K m : ℕ} (c : ℕ → ℝ) (y : Fin K → Fin m → S → A → S) (x : S) (a : A) :
    errS M γ (fun j => -c j) y x a = -errS M γ c y x a := by
  simp only [errS, neg_mul, sum_neg_distrib]

omit [DecidableEq S] [DecidableEq A] in
-- Changing the sign of the weights does not change `errW`.
private theorem errW_neg {K m : ℕ} (c : ℕ → ℝ) (y : Fin K → Fin m → S → A → S) (x : S) (a : A) :
    errW M γ (fun j => -c j) y x a = errW M γ c y x a := by
  simp only [errW, neg_sq]

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] in
-- The weights are at most `1` in absolute value.
private theorem abs_wa_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k j : ℕ) : |wa γ k j| ≤ 1 := by
  unfold wa
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hγ0 _)]; exact pow_le_one₀ hγ0 hγ1.le
  · simp

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] in
-- The weights are at most `1` in absolute value.
private theorem abs_wb_le (k j : ℕ) : |wb k j| ≤ 1 := by
  unfold wb; split_ifs <;> simp

variable (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [DecidableEq S] [DecidableEq A] in
include hM hr hγ0 hγ1 in
-- The variances of the values `v_j` are at most `H²`.
private theorem var_le_sq {K m : ℕ} (y : Fin K → Fin m → S → A → S) (j : ℕ) (x : S) (a : A) :
    var M (avgIter γ (sampleQ M γ y) j).2 x a ≤ (1 / (1 - γ)) ^ 2 := by
  have hb := abs_sample_snd_le hr hγ0 hγ1 y j
  have hv : var M (avgIter γ (sampleQ M γ y) j).2 x a =
      ∑ s, M.prob x a s * (avgIter γ (sampleQ M γ y) j).2 s ^ 2 -
        (∑ s, M.prob x a s * (avgIter γ (sampleQ M γ y) j).2 s) ^ 2 := by
    unfold var
    set f := (avgIter γ (sampleQ M γ y) j).2
    set mu := ∑ z, M.prob x a z * f z
    have e : ∀ s, M.prob x a s * (f s - mu) ^ 2 =
        M.prob x a s * f s ^ 2 - 2 * mu * (M.prob x a s * f s) + M.prob x a s * mu ^ 2 :=
      fun s => by ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      hM.2 x a]
    ring
  rw [hv]
  have := wsum_lec hM (x := x) (a := a) (f := fun s => (avgIter γ (sampleQ M γ y) j).2 s ^ 2)
    (c := (1 / (1 - γ)) ^ 2) fun s => by
      have := abs_le.1 (hb s); nlinarith
  nlinarith [sq_nonneg (∑ s, M.prob x a s * (avgIter γ (sampleQ M γ y) j).2 s)]

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] in
include hγ0 hγ1 in
-- `∑_{j < K} wa_k(j) ≤ H` for `k < K`.
private theorem sum_wa_le {K k : ℕ} (hk : k < K) :
    ∑ j ∈ range K, wa γ k j ≤ 1 / (1 - γ) := by
  rw [← sum_subset (range_subset_range.2 (show k + 1 ≤ K by omega))]
  · have e : ∑ j ∈ range (k + 1), wa γ k j = ∑ j ∈ range (k + 1), γ ^ j := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [wa, show k + 1 - 1 - j ≤ k by omega, ↓reduceIte]
      congr 1; omega
    rw [e, geom_sum_eq (by linarith : γ ≠ 1)]
    have h1 : 0 < 1 - γ := by linarith
    have h2 : 0 ≤ γ ^ (k + 1) := pow_nonneg hγ0 _
    have h3 : (γ ^ (k + 1) - 1) / (γ - 1) = (1 - γ ^ (k + 1)) / (1 - γ) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [h3]
    exact div_le_div_of_nonneg_right (by linarith) h1.le
  · intro j _ hj
    rw [mem_range] at hj
    simp only [wa, show ¬ j ≤ k by omega, ↓reduceIte]

omit [DecidableEq S] [DecidableEq A] in
include hM hr hγ0 hγ1 in
-- `errW` with the weights `wa k` is at most `H³/m`.
private theorem errW_wa_le {K m : ℕ} (y : Fin K → Fin m → S → A → S) {k : ℕ} (hk : k < K)
    (x : S) (a : A) : errW M γ (wa γ k) y x a ≤ (1 / (1 - γ)) ^ 3 / m := by
  have hsum := sum_wa_le hγ0 hγ1 hk
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  calc errW M γ (wa γ k) y x a ≤ ∑ j ∈ range K, wa γ k j * ((1 / (1 - γ)) ^ 2 / m) := by
        refine sum_le_sum fun j _ => ?_
        have hw0 : 0 ≤ wa γ k j := by unfold wa; split_ifs <;> positivity
        have hw1 := (abs_le.1 (abs_wa_le hγ0 hγ1 k j)).2
        have hv := var_le_sq hM hr hγ0 hγ1 y j x a
        have hv0 : 0 ≤ var M (avgIter γ (sampleQ M γ y) j).2 x a :=
          sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (sq_nonneg _)
        have e1 : wa γ k j ^ 2 * (γ ^ 2 / m) * var M (avgIter γ (sampleQ M γ y) j).2 x a =
            wa γ k j * (wa γ k j * γ ^ 2 * var M (avgIter γ (sampleQ M γ y) j).2 x a / m) := by
          ring
        rw [e1]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hm) hw0
        calc wa γ k j * γ ^ 2 * var M (avgIter γ (sampleQ M γ y) j).2 x a
            ≤ 1 * 1 * (1 / (1 - γ)) ^ 2 := by gcongr
          _ = (1 / (1 - γ)) ^ 2 := by ring
    _ = (∑ j ∈ range K, wa γ k j) * ((1 / (1 - γ)) ^ 2 / m) := by rw [sum_mul]
    _ ≤ 1 / (1 - γ) * ((1 / (1 - γ)) ^ 2 / m) := by gcongr
    _ = (1 / (1 - γ)) ^ 3 / m := by ring

omit [DecidableEq S] [DecidableEq A] in
include hM hr hγ0 hγ1 in
-- `errW` with the weights `wb k` is at most `H²/m`.
private theorem errW_wb_le {K m : ℕ} (y : Fin K → Fin m → S → A → S) {k : ℕ} (hk : k < K)
    (x : S) (a : A) : errW M γ (wb k) y x a ≤ (1 / (1 - γ)) ^ 2 / m := by
  rw [errW, sum_eq_single k (fun j _ hj => by simp [wb, hj]) (fun h => absurd (mem_range.2 hk) h)]
  simp only [wb, ↓reduceIte, one_pow, one_mul]
  have hv := var_le_sq hM hr hγ0 hγ1 y k x a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  rw [div_mul_eq_mul_div, mul_comm]
  refine div_le_div_of_nonneg_right ?_ hm
  have hv0 : 0 ≤ var M (avgIter γ (sampleQ M γ y) k).2 x a :=
    sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (sq_nonneg _)
  nlinarith

omit [DecidableEq S] [DecidableEq A] in
include hM hr hγ0 hγ1 in
-- A single event of the form `S ≥ 2√(Vι) + 4Hι/m` and `W ≤ V` has probability at most `e^{-ι}`.
private theorem prob_event_le [DecidableEq S] [DecidableEq A] {K m : ℕ} (hm : 0 < m) {ι : ℝ}
    (hι : 0 < ι) (x : S) (a : A) {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ 1) {V : ℝ} (hV : 0 ≤ V) :
    ∑ y : Fin K → Fin m → S → A → S, sampleW M y *
        (if 2 * √(V * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤ errS M γ c y x a ∧
          errW M γ c y x a ≤ V then 1 else 0) ≤ Real.exp (-ι) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine sum_indicator_le _ (fun y => prod_nonneg fun k _ => prod_nonneg fun i _ =>
    prod_nonneg fun x' _ => prod_nonneg fun a' _ => hM.1 _ _ _) _ _ (by positivity) hι hV
    fun lam hlam => sum_exp_errS_le hM hr hγ0 hγ1 hm x a hc hlam K

omit [DecidableEq S] [DecidableEq A] in
include hM hr hγ0 hγ1 in
-- The bad event: some error of the first `K` iterations exceeds its threshold.
private theorem prob_bad_le [DecidableEq S] [DecidableEq A] {K m : ℕ} (hm : 0 < m) {ι : ℝ}
    (hι : 0 < ι) (Vc : ℕ → S → A → ℝ) (hVc : ∀ k x a, 0 ≤ Vc k x a) :
    ∑ y : Fin K → Fin m → S → A → S, sampleW M y *
        (if ∃ k < K, ∃ x a,
          2 * √((1 / (1 - γ)) ^ 3 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
            |errS M γ (wa γ k) y x a| ∨
          2 * √((1 / (1 - γ)) ^ 2 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
            |errS M γ (wb k) y x a| ∨
          (2 * √(Vc k x a * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
            |errS M γ (wa γ k) y x a| ∧ errW M γ (wa γ k) y x a ≤ Vc k x a)
        then 1 else 0) ≤
      6 * K * Fintype.card S * Fintype.card A * Real.exp (-ι) := by
  set Λ := m / (2 * (1 / (1 - γ)))
  have hρ : ∀ y : Fin K → Fin m → S → A → S, 0 ≤ sampleW M y := fun y =>
    prod_nonneg fun k _ => prod_nonneg fun i _ => prod_nonneg fun x' _ =>
      prod_nonneg fun a' _ => hM.1 _ _ _
  have hVa : (0 : ℝ) ≤ (1 / (1 - γ)) ^ 3 / m := by
    have : 0 < 1 - γ := by linarith
    positivity
  have hVb : (0 : ℝ) ≤ (1 / (1 - γ)) ^ 2 / m := by
    have : 0 < 1 - γ := by linarith
    positivity
  -- The six events at `(k, x, a)`.
  set ev : ℕ → S → A → (ℕ → ℝ) → ℝ → (Fin K → Fin m → S → A → S) → ℝ :=
    fun k x a c V y => if 2 * √(V * ι) + 2 * ι / Λ ≤ errS M γ c y x a ∧
      errW M γ c y x a ≤ V then 1 else 0 with hev
  have hev_nonneg : ∀ k x a c V y, 0 ≤ ev k x a c V y := fun k x a c V y => by
    simp only [hev]; split_ifs <;> norm_num
  set six : ℕ → S → A → (Fin K → Fin m → S → A → S) → ℝ := fun k x a y =>
    ev k x a (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y +
      ev k x a (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y +
      ev k x a (wb k) ((1 / (1 - γ)) ^ 2 / m) y +
      ev k x a (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y +
      ev k x a (wa γ k) (Vc k x a) y + ev k x a (fun j => -wa γ k j) (Vc k x a) y with hsix
  have hsix_nonneg : ∀ k x a y, 0 ≤ six k x a y := fun k x a y => by
    simp only [hsix]
    have := hev_nonneg k x a
    linarith [this (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y,
      this (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y,
      this (wb k) ((1 / (1 - γ)) ^ 2 / m) y, this (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y,
      this (wa γ k) (Vc k x a) y, this (fun j => -wa γ k j) (Vc k x a) y]
  -- The indicator of the bad event is at most the sum of the indicators of the events.
  have hpt : ∀ y : Fin K → Fin m → S → A → S,
      (if ∃ k < K, ∃ x a,
          2 * √((1 / (1 - γ)) ^ 3 / m * ι) + 2 * ι / Λ ≤ |errS M γ (wa γ k) y x a| ∨
          2 * √((1 / (1 - γ)) ^ 2 / m * ι) + 2 * ι / Λ ≤ |errS M γ (wb k) y x a| ∨
          (2 * √(Vc k x a * ι) + 2 * ι / Λ ≤ |errS M γ (wa γ k) y x a| ∧
            errW M γ (wa γ k) y x a ≤ Vc k x a)
        then (1 : ℝ) else 0) ≤ ∑ k ∈ range K, ∑ x, ∑ a, six k x a y := by
    intro y
    split_ifs with hbad
    · obtain ⟨k, hk, x, a, hka⟩ := hbad
      have hone : 1 ≤ six k x a y := by
        have hn := hev_nonneg k x a
        have key : ∀ c V, 2 * √(V * ι) + 2 * ι / Λ ≤ errS M γ c y x a →
            errW M γ c y x a ≤ V → ev k x a c V y = 1 := fun c V h1 h2 => by
          simp only [hev, h1, h2, and_self, ↓reduceIte]
        have hwa := errW_wa_le hM hr hγ0 hγ1 y hk x a
        have hwb := errW_wb_le hM hr hγ0 hγ1 y hk x a
        rcases hka with h | h | ⟨h, hW⟩
        · rcases le_abs'.1 h with h' | h'
          · have := key (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m)
              (by rw [errS_neg]; linarith) (by rw [errW_neg]; exact hwa)
            simp only [hsix]
            linarith [hn (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (wb k) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (wa γ k) (Vc k x a) y, hn (fun j => -wa γ k j) (Vc k x a) y]
          · have := key (wa γ k) ((1 / (1 - γ)) ^ 3 / m) h' hwa
            simp only [hsix]
            linarith [hn (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (wb k) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (wa γ k) (Vc k x a) y, hn (fun j => -wa γ k j) (Vc k x a) y]
        · rcases le_abs'.1 h with h' | h'
          · have := key (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m)
              (by rw [errS_neg]; linarith) (by rw [errW_neg]; exact hwb)
            simp only [hsix]
            linarith [hn (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (wb k) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (wa γ k) (Vc k x a) y, hn (fun j => -wa γ k j) (Vc k x a) y]
          · have := key (wb k) ((1 / (1 - γ)) ^ 2 / m) h' hwb
            simp only [hsix]
            linarith [hn (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (wa γ k) (Vc k x a) y, hn (fun j => -wa γ k j) (Vc k x a) y]
        · rcases le_abs'.1 h with h' | h'
          · have := key (fun j => -wa γ k j) (Vc k x a)
              (by rw [errS_neg]; linarith) (by rw [errW_neg]; exact hW)
            simp only [hsix]
            linarith [hn (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (wb k) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y, hn (wa γ k) (Vc k x a) y]
          · have := key (wa γ k) (Vc k x a) h' hW
            simp only [hsix]
            linarith [hn (wa γ k) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (fun j => -wa γ k j) ((1 / (1 - γ)) ^ 3 / m) y,
              hn (wb k) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (fun j => -wb k j) ((1 / (1 - γ)) ^ 2 / m) y,
              hn (fun j => -wa γ k j) (Vc k x a) y]
      calc (1 : ℝ) ≤ six k x a y := hone
        _ ≤ ∑ a', six k x a' y := single_le_sum (fun a' _ => hsix_nonneg k x a' y) (mem_univ a)
        _ ≤ ∑ x', ∑ a', six k x' a' y :=
          single_le_sum (f := fun x' => ∑ a', six k x' a' y)
            (fun x' _ => sum_nonneg fun a' _ => hsix_nonneg k x' a' y) (mem_univ x)
        _ ≤ ∑ k' ∈ range K, ∑ x', ∑ a', six k' x' a' y :=
          single_le_sum (f := fun k' => ∑ x', ∑ a', six k' x' a' y)
            (fun k' _ => sum_nonneg fun x' _ => sum_nonneg fun a' _ => hsix_nonneg k' x' a' y)
            (mem_range.2 hk)
    · exact sum_nonneg fun k _ => sum_nonneg fun x _ => sum_nonneg fun a _ =>
        hsix_nonneg k x a y
  -- Each event has probability at most `e^{-ι}`.
  have hone : ∀ k x a (c : ℕ → ℝ) V, (∀ j, |c j| ≤ 1) → 0 ≤ V →
      ∑ y : Fin K → Fin m → S → A → S, sampleW M y * ev k x a c V y ≤ Real.exp (-ι) :=
    fun k x a c V hc hV => prob_event_le hM hr hγ0 hγ1 hm hι x a hc hV
  have hsixsum : ∀ k x a, ∑ y : Fin K → Fin m → S → A → S, sampleW M y * six k x a y ≤
      6 * Real.exp (-ι) := fun k x a => by
    have hn1 : ∀ j, |-wa γ k j| ≤ 1 := fun j => by rw [abs_neg]; exact abs_wa_le hγ0 hγ1 k j
    have hn2 : ∀ j, |-wb k j| ≤ 1 := fun j => by rw [abs_neg]; exact abs_wb_le k j
    simp only [hsix, mul_add, sum_add_distrib]
    linarith [hone k x a (wa γ k) _ (abs_wa_le hγ0 hγ1 k) hVa, hone k x a _ _ hn1 hVa,
      hone k x a (wb k) _ (abs_wb_le k) hVb, hone k x a _ _ hn2 hVb,
      hone k x a (wa γ k) _ (abs_wa_le hγ0 hγ1 k) (hVc k x a), hone k x a _ _ hn1 (hVc k x a)]
  calc _ ≤ ∑ y : Fin K → Fin m → S → A → S, sampleW M y *
        ∑ k ∈ range K, ∑ x, ∑ a, six k x a y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hρ y)
    _ = ∑ k ∈ range K, ∑ x, ∑ a, ∑ y : Fin K → Fin m → S → A → S, sampleW M y * six k x a y := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
    _ ≤ ∑ _k ∈ range K, ∑ _x : S, ∑ _a : A, 6 * Real.exp (-ι) :=
        sum_le_sum fun k _ => sum_le_sum fun x _ => sum_le_sum fun a _ => hsixsum k x a
    _ = 6 * K * Fintype.card S * Fintype.card A * Real.exp (-ι) := by
        simp only [sum_const, card_range, card_univ, nsmul_eq_mul]
        ring

end Events


/-! ### Arithmetic of the constants -/

section Arithmetic

-- Polynomial bounds against `G = exp(-K/(2H))`.
private theorem poly_G_le {H : ℝ} (hH0 : 0 < H) (K : ℕ) :
    (K : ℝ) * Real.exp (-(K / (2 * H))) ≤ 2 * H ∧
      (K : ℝ) ^ 2 * Real.exp (-(K / (2 * H))) ≤ 8 * H ^ 2 ∧
      (K : ℝ) ^ 3 * Real.exp (-(K / (2 * H))) ≤ 48 * H ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = (K : ℝ) / (2 * H) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have e : (K : ℝ) = 2 * H * x := by rw [hx]; field_simp
  have hG : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hG0 := Real.exp_pos (-x)
  have h1 := Real.add_one_le_exp x
  have h2 := Real.pow_div_factorial_le_exp x hx0 2
  have h3 := Real.pow_div_factorial_le_exp x hx0 3
  norm_num [Nat.factorial] at h2 h3
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · have : x * Real.exp (-x) ≤ 1 := by nlinarith
    nlinarith
  · have : x ^ 2 * Real.exp (-x) ≤ 2 := by nlinarith
    nlinarith
  · have : x ^ 3 * Real.exp (-x) ≤ 6 := by nlinarith
    nlinarith [pow_pos hH0 3]

-- `γ^{K-n} ≤ exp(n/H) exp(-K/(2H))²` for `γ = 1 - 1/H`.
private theorem gamma_pow_le {γ H : ℝ} (hγ0 : 0 ≤ γ) (hH0 : 0 < H) (hγH : γ = 1 - 1 / H)
    {K n : ℕ} (hn : n ≤ K) :
    γ ^ (K - n) ≤ Real.exp (n / H) * Real.exp (-(K / (2 * H))) ^ 2 := by
  have hγe : γ ≤ Real.exp (-(1 / H)) := by
    have := Real.add_one_le_exp (-(1 / H)); rw [hγH]; linarith
  calc γ ^ (K - n) ≤ Real.exp (-(1 / H)) ^ (K - n) := pow_le_pow_left₀ hγ0 hγe _
    _ = Real.exp (n / H) * Real.exp (-(K / (2 * H))) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hn]
      congr 1; push_cast; field_simp; ring

-- `K ≥ 10H log(10H/ε)` gives `K ≥ 10` and `H exp(-K/(2H)) ≤ ε/10⁵`.
private theorem G_small {H ε : ℝ} (hH1 : 1 ≤ H) (hε : 0 < ε) (hε1 : ε ≤ 1) {K : ℕ}
    (hK : 10 * H * Real.log (10 * H / ε) ≤ K) :
    10 ≤ (K : ℝ) ∧ H * Real.exp (-(K / (2 * H))) ≤ ε / 10 ^ 5 := by
  have hH0 : 0 < H := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = 10 * H / ε := ⟨_, rfl⟩
  rw [← hy] at hK
  have hy10 : 10 ≤ y := by rw [hy, le_div_iff₀ hε]; nlinarith
  have hlog10 : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hlogy : 1 ≤ Real.log y := hlog10.trans (Real.log_le_log (by norm_num) hy10)
  refine ⟨by nlinarith, ?_⟩
  have hxy : 5 * Real.log y ≤ (K : ℝ) / (2 * H) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hGy : Real.exp (-(K / (2 * H))) * y ^ 5 ≤ 1 := by
    have : Real.exp (5 * Real.log y) = y ^ 5 := by
      rw [show (5 : ℝ) * Real.log y = ((5 : ℕ) : ℝ) * Real.log y by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith)]
    rw [← this, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hy4 : (10 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy10 4
  have hyH : y * ε = 10 * H := by rw [hy]; field_simp
  have hG0 := Real.exp_pos (-(K / (2 * H)))
  have : H * Real.exp (-(K / (2 * H))) * (y * 10 ^ 4) ≤ H := by
    nlinarith [mul_le_mul_of_nonneg_left hy4 (by positivity :
      0 ≤ H * Real.exp (-(K / (2 * H))) * y)]
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

-- The transient terms are at most `ε / 500` when `K ≥ 10 H log(10H/ε)`.
private theorem transients_le {γ ε H h s : ℝ} {K : ℕ} (hγ0 : 0 ≤ γ) (hH1 : 1 ≤ H)
    (hγH : γ = 1 - 1 / H) (hε : 0 < ε) (hε1 : ε ≤ 1) (hh1 : 1 ≤ h) (hs0 : 0 ≤ s)
    (hsε : H * s ≤ ε / 50) (hhs : h * s ≤ ε / 50) (hK : 10 * H * Real.log (10 * H / ε) ≤ K) :
    8 * s / H * (K * √K * (3 * H + 2 * K) * γ ^ (K - 2)) +
      4 * √2 * h * s / H * (K * (H + K) * γ ^ (K - 1)) + 2 * (H + K) * γ ^ K ≤ ε / 500 := by
  have hH0 : 0 < H := by linarith
  obtain ⟨hK10, hHG⟩ := G_small hH1 hε hε1 hK
  obtain ⟨hK1, hK2', hK3⟩ := poly_G_le hH0 K
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (-(K / (2 * H))) := ⟨_, rfl⟩
  rw [← hG] at hK1 hK2' hK3 hHG
  have hG0 : 0 < G := hG ▸ Real.exp_pos _
  have hG1 : G ≤ 1 := by rw [hG]; exact Real.exp_le_one_iff.2 (by
    have : 0 ≤ (K : ℝ) / (2 * H) := by positivity
    linarith)
  have hK2 : 2 ≤ K := by exact_mod_cast (show (2 : ℝ) ≤ K by linarith)
  have he1 : Real.exp (1 / H) ≤ 272 / 100 := by
    have : Real.exp (1 / H) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 (by rw [div_le_one hH0]; exact hH1)
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he2 : Real.exp (2 / H) ≤ 8 := by
    have : Real.exp (2 / H) = Real.exp (1 / H) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; nlinarith [Real.exp_pos (1 / H)]
  have hγK : γ ^ K ≤ G ^ 2 := by
    have := gamma_pow_le hγ0 hH0 hγH (K := K) (n := 0) (Nat.zero_le K)
    rw [← hG] at this; simpa using this
  have hγK1 : γ ^ (K - 1) ≤ 3 * G ^ 2 := by
    have he1' : Real.exp (1 / H) ≤ 3 := by linarith
    have := gamma_pow_le hγ0 hH0 hγH (K := K) (n := 1) (by omega)
    rw [← hG] at this; push_cast at this; nlinarith [sq_nonneg G]
  have hγK2 : γ ^ (K - 2) ≤ 8 * G ^ 2 := by
    have := gamma_pow_le hγ0 hH0 hγH (K := K) (n := 2) hK2
    rw [← hG] at this; push_cast at this; nlinarith [sq_nonneg G]
  have hsH : s ≤ ε / (50 * H) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hKK : (K : ℝ) * √K ≤ (K : ℝ) ^ 2 := by
    have : √(K : ℝ) ≤ K := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hT1 : 8 * s / H * (K * √K * (3 * H + 2 * K) * γ ^ (K - 2)) ≤ 154 * ε * (H * G) := by
    have hpoly : (K : ℝ) * √K * (3 * H + 2 * K) * G ≤ 120 * H ^ 3 := by
      have : (K : ℝ) * √K * (3 * H + 2 * K) ≤ 3 * H * K ^ 2 + 2 * K ^ 3 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      nlinarith [mul_le_mul_of_nonneg_right this hG0.le]
    calc 8 * s / H * (K * √K * (3 * H + 2 * K) * γ ^ (K - 2))
        ≤ 8 * (ε / (50 * H)) / H * (K * √K * (3 * H + 2 * K) * (8 * G ^ 2)) := by gcongr
      _ = 64 / 50 * ε / H ^ 2 * ((K * √K * (3 * H + 2 * K) * G) * G) := by
          field_simp; ring
      _ ≤ 64 / 50 * ε / H ^ 2 * (120 * H ^ 3 * G) := by gcongr
      _ = 768 / 5 * ε * (H * G) := by field_simp; ring
      _ ≤ 154 * ε * (H * G) := by linarith [mul_nonneg hε.le (mul_pos hH0 hG0).le]
  have hT2 : 4 * √2 * h * s / H * (K * (H + K) * γ ^ (K - 1)) ≤ 7 * ε * (H * G) := by
    have hpoly : (K : ℝ) * (H + K) * G ≤ 10 * H ^ 2 := by nlinarith
    have hs2 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc 4 * √2 * h * s / H * (K * (H + K) * γ ^ (K - 1))
        = 4 * √2 * (h * s) / H * (K * (H + K) * γ ^ (K - 1)) := by ring
      _ ≤ 4 * (3 / 2) * (ε / 50) / H * (K * (H + K) * (3 * G ^ 2)) := by gcongr
      _ = 18 / 50 * ε / H * ((K * (H + K) * G) * G) := by field_simp; ring
      _ ≤ 18 / 50 * ε / H * (10 * H ^ 2 * G) := by gcongr
      _ = 18 / 5 * ε * (H * G) := by field_simp; ring
      _ ≤ 7 * ε * (H * G) := by linarith [mul_nonneg hε.le (mul_pos hH0 hG0).le]
  have hT3 : 2 * (H + K) * γ ^ K ≤ 6 * (H * G) := by
    calc 2 * (H + K) * γ ^ K ≤ 2 * (H + K) * G ^ 2 := by gcongr
      _ = 2 * H * G * G + 2 * (K * G) * G := by ring
      _ ≤ 2 * H * G * 1 + 2 * (2 * H) * G := by gcongr
      _ = 6 * (H * G) := by ring
  have : 154 * ε * (H * G) + 7 * ε * (H * G) + 6 * (H * G) ≤ ε / 500 := by
    nlinarith [mul_le_mul_of_nonneg_left hHG (by positivity : (0 : ℝ) ≤ 161 * ε)]
  linarith

-- `∑_{j < K} γ^{K-1-j} ≤ H`.
private theorem dsum_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (K : ℕ) :
    ∑ j ∈ range K, γ ^ (K - 1 - j) ≤ 1 / (1 - γ) := by
  rw [sum_range_reflect (fun j => γ ^ j) K, geom_sum_eq (by linarith : γ ≠ 1)]
  have h1 : 0 < 1 - γ := by linarith
  have h3 : (γ ^ K - 1) / (γ - 1) = (1 - γ ^ K) / (1 - γ) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [h3]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ0 K]) h1.le

-- The bound on `√(B_k²)`.
private theorem sqrt_Bsq_le {γ H C : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hH : H = 1 / (1 - γ))
    (hC : 0 ≤ C) (bb Bsq : ℕ → ℝ) (hbb0 : bb 0 = 0)
    (hbb : ∀ j, 0 ≤ bb (j + 1) ∧ bb (j + 1) ≤ C + (3 * H + 2 * j) * γ ^ j)
    (hBsq : ∀ k, Bsq k = ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) * bb j ^ 2) (k : ℕ) :
    √(Bsq k) ≤ √(2 * H) * C + √(2 * k) * (3 * H + 2 * k) * γ ^ (k - 1) := by
  have hH0 : 0 < H := by rw [hH]; exact div_pos one_pos (by linarith)
  have hγ1' : γ ≤ 1 := hγ1.le
  have hshift : Bsq k = ∑ j ∈ range k, γ ^ (2 * (k - 1 - j)) * bb (j + 1) ^ 2 := by
    rw [hBsq, sum_range_succ', hbb0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    congr 2; omega
  have hterm : ∀ j ∈ range k, γ ^ (2 * (k - 1 - j)) * bb (j + 1) ^ 2 ≤
      2 * C ^ 2 * γ ^ (k - 1 - j) + 2 * (3 * H + 2 * k) ^ 2 * γ ^ (2 * (k - 1)) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨h0, h1⟩ := hbb j
    have hpj : 0 ≤ γ ^ j := pow_nonneg hγ0 j
    have hb2 : bb (j + 1) ^ 2 ≤ 2 * C ^ 2 + 2 * ((3 * H + 2 * k) * γ ^ j) ^ 2 := by
      have hle : bb (j + 1) ≤ C + (3 * H + 2 * k) * γ ^ j := by
        have : (3 * H + 2 * j) * γ ^ j ≤ (3 * H + 2 * k) * γ ^ j := by
          gcongr
        linarith
      have hnn : 0 ≤ (3 * H + 2 * k) * γ ^ j := by positivity
      nlinarith [sq_nonneg (C - (3 * H + 2 * k) * γ ^ j)]
    have hp2 : γ ^ (2 * (k - 1 - j)) ≤ γ ^ (k - 1 - j) :=
      pow_le_pow_of_le_one hγ0 hγ1' (by omega)
    have hp3 : γ ^ (2 * (k - 1 - j)) * γ ^ (2 * j) = γ ^ (2 * (k - 1)) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 ≤ γ ^ (2 * (k - 1 - j)) := pow_nonneg hγ0 _
    calc γ ^ (2 * (k - 1 - j)) * bb (j + 1) ^ 2
        ≤ γ ^ (2 * (k - 1 - j)) * (2 * C ^ 2 + 2 * ((3 * H + 2 * k) * γ ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 hpos
      _ = 2 * C ^ 2 * γ ^ (2 * (k - 1 - j)) +
          2 * (3 * H + 2 * k) ^ 2 * (γ ^ (2 * (k - 1 - j)) * γ ^ (2 * j)) := by ring
      _ ≤ 2 * C ^ 2 * γ ^ (k - 1 - j) + 2 * (3 * H + 2 * k) ^ 2 * γ ^ (2 * (k - 1)) := by
          rw [hp3]; gcongr
  have hB : Bsq k ≤ (√(2 * H) * C) ^ 2 + (√(2 * k) * (3 * H + 2 * k) * γ ^ (k - 1)) ^ 2 := by
    rw [hshift]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have hd := dsum_le hγ0 hγ1 k
    rw [← hH] at hd
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← pow_mul, mul_comm (k - 1) 2]
    nlinarith [sq_nonneg C, pow_nonneg hγ0 (2 * (k - 1)), sq_nonneg (3 * H + 2 * k)]
  have hA : 0 ≤ √(2 * H) * C := by positivity
  have hB' : 0 ≤ √(2 * k) * (3 * H + 2 * k) * γ ^ (k - 1) := by positivity
  calc √(Bsq k) ≤ √((√(2 * H) * C + √(2 * k) * (3 * H + 2 * k) * γ ^ (k - 1)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hA hB'])
    _ = √(2 * H) * C + √(2 * k) * (3 * H + 2 * k) * γ ^ (k - 1) :=
        Real.sqrt_sq (by positivity)

-- The terms of the final bound that do not depend on `K`: at most `0.38 ε`.
private theorem main_terms_le {ε H h s C θa : ℝ} (hH1 : 1 ≤ H) (hh0 : 0 ≤ h) (hhH : h ^ 2 = H)
    (hs0 : 0 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) (hhε : h * ε ≤ 1) (hsε : H * s ≤ ε / 50)
    (hC : C ≤ 6 * (H * h * s) + 3 * H * (H * s)) (hθa : θa ≤ 3 * (H * h * s)) :
    6 * (2 * √2 * h * s) * h + (8 * s * h * C + 8 * H * s ^ 2) + 2 * √2 * h * s * (2 * θa) ≤
      499 / 500 * ε := by
  have hH0 : 0 < H := by linarith
  have hs2' : √2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ √2 := Real.sqrt_nonneg 2
  set η := H * s with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hεε : ε ^ 2 ≤ ε := sq_le hε.le hε1
  have hη2 : η ^ 2 ≤ ε / 2500 := by
    have : η ^ 2 ≤ (ε / 50) ^ 2 := pow_le_pow_left₀ hη0 hsε 2
    linarith
  have hhη2 : h * η ^ 2 ≤ ε / 2500 := by
    have h1 : η ^ 2 ≤ (ε / 50) ^ 2 := pow_le_pow_left₀ hη0 hsε 2
    have h2 := mul_le_mul_of_nonneg_left h1 hh0
    have h3 : h * (ε / 50) ^ 2 = (h * ε) * ε / 2500 := by ring
    have h4 : (h * ε) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hhε hε.le
    linarith
  have hHs2 : H * s ^ 2 ≤ ε / 2500 := by
    have : H * s ^ 2 ≤ η ^ 2 := by
      rw [hηdef]; nlinarith [mul_nonneg (mul_nonneg hH0.le hs0) hs0]
    linarith
  have hmain1 : 6 * (2 * √2 * h * s) * h = 12 * √2 * η := by rw [hηdef, ← hhH]; ring
  have hmain2 : 8 * s * h * C ≤ 48 * η ^ 2 + 24 * (h * η ^ 2) := by
    have := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ 8 * s * h)
    have e : 8 * s * h * (6 * (H * h * s) + 3 * H * (H * s)) =
        48 * η ^ 2 + 24 * (h * η ^ 2) := by rw [hηdef, ← hhH]; ring
    linarith
  have hmain3 : 2 * √2 * h * s * (2 * θa) ≤ 12 * √2 * η ^ 2 := by
    have := mul_le_mul_of_nonneg_left hθa (by positivity : (0 : ℝ) ≤ 4 * √2 * h * s)
    have e : 4 * √2 * h * s * (3 * (H * h * s)) = 12 * √2 * η ^ 2 := by rw [hηdef, ← hhH]; ring
    linarith
  have h1 : 12 * √2 * η ≤ 12 * (1415 / 1000) * (ε / 50) := by
    have := mul_le_mul hs2' hsε hη0 (by norm_num)
    linarith
  have h2 : 12 * √2 * η ^ 2 ≤ 12 * (1415 / 1000) * (ε / 2500) := by
    have := mul_le_mul hs2' hη2 (sq_nonneg η) (by norm_num)
    linarith
  linarith

-- The final arithmetic: the bound of the error propagation is at most `ε`.
private theorem final_le {γ ε H h s : ℝ} {K : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hH : H = 1 / (1 - γ)) (hhH : h ^ 2 = H) (hh0 : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hhε : h * ε ≤ 1) (hs0 : 0 ≤ s) (hsε : H * s ≤ ε / 50)
    (hK : 10 * H * Real.log (10 * H / ε) ≤ K) (z bb Bsq : ℕ → ℝ) (θa θb : ℝ)
    (hθa : θa = 2 * (H * h * s) + 4 * H * s ^ 2) (hθb : θb = 2 * (H * s) + 4 * H * s ^ 2)
    (hz : ∀ j, z j = 2 * θa + 2 * (H + j) * γ ^ j) (hbb0 : bb 0 = 0)
    (hbb : ∀ j, bb (j + 1) = z j + γ ^ (j + 1) * H + H * θb)
    (hBsq : ∀ k, Bsq k = ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) * bb j ^ 2) :
    6 * (2 * √2 * h * s) * h +
      2 / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * (2 * √2 * s * √(Bsq j) + 4 * H * s ^ 2) +
      2 * √2 * h * s / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * (H + K) * γ ^ K ≤ ε := by
  have h1γ : 0 < 1 - γ := by linarith
  have hH1 : 1 ≤ H := by rw [hH, le_div_iff₀ h1γ]; linarith
  have hH0 : 0 < H := by linarith
  have hγH : γ = 1 - 1 / H := by rw [hH]; field_simp; ring
  have hh1 : 1 ≤ h := by nlinarith
  have hhs : h * s ≤ ε / 50 := by nlinarith
  have hs50 : s ≤ 1 / 50 := by nlinarith
  have hs2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- Bounds on the thresholds.
  have hθa' : θa ≤ 3 * (H * h * s) := by rw [hθa]; nlinarith [mul_nonneg hH0.le hs0]
  have hθb' : θb ≤ 3 * (H * s) := by rw [hθb]; nlinarith [mul_nonneg hH0.le hs0]
  have hθa0 : 0 ≤ θa := by rw [hθa]; positivity
  have hθb0 : 0 ≤ θb := by rw [hθb]; positivity
  set C := 2 * θa + H * θb with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hC : C ≤ 6 * (H * h * s) + 3 * H * (H * s) := by
    rw [hCdef]; nlinarith [mul_le_mul_of_nonneg_left hθb' hH0.le]
  have hbbb : ∀ j, 0 ≤ bb (j + 1) ∧ bb (j + 1) ≤ C + (3 * H + 2 * j) * γ ^ j := fun j => by
    rw [hbb, hz]
    have hpj : 0 ≤ γ ^ j := pow_nonneg hγ0 j
    have hpj1 : γ ^ (j + 1) ≤ γ ^ j := pow_le_pow_of_le_one hγ0 hγ1.le (by omega)
    constructor
    · positivity
    · rw [hCdef]; nlinarith [mul_le_mul_of_nonneg_left hpj1 hH0.le]
  have hsB := sqrt_Bsq_le hγ0 hγ1 hH hC0 bb Bsq hbb0 hbbb hBsq
  have hd := dsum_le hγ0 hγ1 K
  rw [← hH] at hd
  -- The sum with `√(B²)`.
  have hsum1 : ∑ j ∈ range K, γ ^ (K - 1 - j) * √(Bsq j) ≤
      H * (√(2 * H) * C) + K * √(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2) := by
    calc ∑ j ∈ range K, γ ^ (K - 1 - j) * √(Bsq j)
        ≤ ∑ j ∈ range K, (γ ^ (K - 1 - j) * (√(2 * H) * C) +
            √(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2)) := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          have hp := pow_nonneg hγ0 (K - 1 - j)
          refine (mul_le_mul_of_nonneg_left (hsB j) hp).trans ?_
          rw [mul_add]
          refine add_le_add le_rfl ?_
          rcases Nat.eq_zero_or_pos j with hj0 | hj0
          · subst hj0; simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul]; positivity
          · have e : γ ^ (K - 1 - j) * γ ^ (j - 1) = γ ^ (K - 2) := by
              rw [← pow_add]; congr 1; omega
            have h1 : √(2 * (j : ℝ)) ≤ √(2 * K) :=
              Real.sqrt_le_sqrt (by have : (j : ℝ) ≤ K := by exact_mod_cast hj.le
                                    linarith)
            have h2 : 3 * H + 2 * (j : ℝ) ≤ 3 * H + 2 * K := by
              have : (j : ℝ) ≤ K := by exact_mod_cast hj.le
              linarith
            calc γ ^ (K - 1 - j) * (√(2 * j) * (3 * H + 2 * j) * γ ^ (j - 1))
                = √(2 * j) * (3 * H + 2 * j) * (γ ^ (K - 1 - j) * γ ^ (j - 1)) := by ring
              _ ≤ √(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2) := by
                rw [e]; gcongr
      _ = (∑ j ∈ range K, γ ^ (K - 1 - j)) * (√(2 * H) * C) +
            K * (√(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2)) := by
          rw [sum_add_distrib, sum_mul, sum_const, card_range, nsmul_eq_mul]
      _ ≤ H * (√(2 * H) * C) + K * √(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2) := by
          have hX : 0 ≤ √(2 * H) * C := by positivity
          have := mul_le_mul_of_nonneg_right hd hX
          have e : (K : ℝ) * (√(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2)) =
              K * √(2 * K) * (3 * H + 2 * K) * γ ^ (K - 2) := by ring
          linarith
  -- The sum with `z`.
  have hsum2 : ∑ j ∈ range K, γ ^ (K - 1 - j) * z j ≤
      H * (2 * θa) + 2 * (K * (H + K) * γ ^ (K - 1)) := by
    calc ∑ j ∈ range K, γ ^ (K - 1 - j) * z j
        ≤ ∑ j ∈ range K, (γ ^ (K - 1 - j) * (2 * θa) + 2 * ((H + K) * γ ^ (K - 1))) := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          rw [hz, mul_add]
          refine add_le_add le_rfl ?_
          have e : γ ^ (K - 1 - j) * γ ^ j = γ ^ (K - 1) := by rw [← pow_add]; congr 1; omega
          have : (H + j) ≤ H + K := by
            have : (j : ℝ) ≤ K := by exact_mod_cast hj.le
            linarith
          calc γ ^ (K - 1 - j) * (2 * (H + j) * γ ^ j) =
                2 * ((H + j) * (γ ^ (K - 1 - j) * γ ^ j)) := by ring
            _ ≤ 2 * ((H + K) * γ ^ (K - 1)) := by rw [e]; gcongr
      _ = (∑ j ∈ range K, γ ^ (K - 1 - j)) * (2 * θa) + K * (2 * ((H + K) * γ ^ (K - 1))) := by
          rw [sum_add_distrib, sum_mul, sum_const, card_range, nsmul_eq_mul]
      _ ≤ H * (2 * θa) + 2 * (K * (H + K) * γ ^ (K - 1)) := by
          have h2 : 0 ≤ 2 * θa := by positivity
          have := mul_le_mul_of_nonneg_right hd h2
          have e : (K : ℝ) * (2 * ((H + K) * γ ^ (K - 1))) = 2 * (K * (H + K) * γ ^ (K - 1)) := by
            ring
          linarith
  -- The first sum, with the constant term.
  have hsum1' : 2 / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * (2 * √2 * s * √(Bsq j) + 4 * H * s ^ 2) ≤
      8 * s * h * C + 8 * s / H * (K * √K * (3 * H + 2 * K) * γ ^ (K - 2)) + 8 * H * s ^ 2 := by
    have e : ∑ j ∈ range K, γ ^ (K - 1 - j) * (2 * √2 * s * √(Bsq j) + 4 * H * s ^ 2) =
        2 * √2 * s * ∑ j ∈ range K, γ ^ (K - 1 - j) * √(Bsq j) +
          4 * H * s ^ 2 * ∑ j ∈ range K, γ ^ (K - 1 - j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e]
    have h2H : √(2 * H) = √2 * h := by
      rw [Real.sqrt_mul (by norm_num), ← hhH, Real.sqrt_sq hh0]
    have h2K : √(2 * (K : ℝ)) = √2 * √K := Real.sqrt_mul (by norm_num) _
    rw [h2H, h2K] at hsum1
    have hA : 0 ≤ 2 * √2 * s := by positivity
    have hB : 0 ≤ 4 * H * s ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hsum1 hA
    have := mul_le_mul_of_nonneg_left hd hB
    rw [div_mul_eq_mul_div, div_le_iff₀ hH0]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have expand : (8 * s * h * C + 8 * s / H * (K * √K * (3 * H + 2 * K) * γ ^ (K - 2)) +
        8 * H * s ^ 2) * H = 8 * s * h * C * H + 8 * s * (K * √K * (3 * H + 2 * K) *
          γ ^ (K - 2)) + 8 * H * s ^ 2 * H := by field_simp
    rw [expand]
    have e1 : 2 * √2 * s * (H * (√2 * h * C) + K * (√2 * √K) * (3 * H + 2 * K) * γ ^ (K - 2)) =
        4 * s * H * h * C + 4 * s * (K * √K * (3 * H + 2 * K) * γ ^ (K - 2)) := by
      linear_combination (2 * s * H * h * C + 2 * s * (K * √K * (3 * H + 2 * K) *
        γ ^ (K - 2))) * hsq2
    linarith
  have hsum2' : 2 * √2 * h * s / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j ≤
      2 * √2 * h * s * (2 * θa) + 4 * √2 * h * s / H * (K * (H + K) * γ ^ (K - 1)) := by
    have hA : 0 ≤ 2 * √2 * h * s / H := by positivity
    have := mul_le_mul_of_nonneg_left hsum2 hA
    have e : 2 * √2 * h * s / H * (H * (2 * θa) + 2 * (K * (H + K) * γ ^ (K - 1))) =
        2 * √2 * h * s * (2 * θa) + 4 * √2 * h * s / H * (K * (H + K) * γ ^ (K - 1)) := by
      field_simp; ring
    linarith
  have htr := transients_le hγ0 hH1 hγH hε hε1 hh1 hs0 hsε hhs hK
  have hmain := main_terms_le hH1 hh0 hhH hs0 hε hε1 hhε hsε hC hθa'
  linarith

end Arithmetic

/-! ### The sample complexity -/

section Theorem

variable [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

omit [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] in
-- The variance of `f` is at most twice that of `h` plus `2 d²` when `|f - h| ≤ d`.
private theorem var_le_two {M : MDP S A ℝ} (hM : M.Stochastic) {f h : S → ℝ} {d : ℝ}
    (hd : ∀ s, |f s - h s| ≤ d) (x : S) (a : A) :
    var M f x a ≤ 2 * var M h x a + 2 * d ^ 2 := by
  unfold var
  set mf := ∑ z, M.prob x a z * f z
  set mh := ∑ z, M.prob x a z * h z
  set md := ∑ z, M.prob x a z * (f z - h z)
  have hmd : md = mf - mh := by simp only [md, mf, mh, mul_sub, sum_sub_distrib]
  have hpt : ∀ s, M.prob x a s * (f s - mf) ^ 2 ≤
      2 * (M.prob x a s * (h s - mh) ^ 2) + 2 * (M.prob x a s * (f s - h s - md) ^ 2) :=
    fun s => by
      have hp := hM.1 x a s
      rw [hmd]
      nlinarith [sq_nonneg (h s - mh - (f s - h s - (mf - mh))), mul_nonneg hp
        (sq_nonneg (h s - mh - (f s - h s - (mf - mh))))]
  have hvd : ∑ s, M.prob x a s * (f s - h s - md) ^ 2 ≤ d ^ 2 := by
    have e : ∑ s, M.prob x a s * (f s - h s - md) ^ 2 =
        ∑ s, M.prob x a s * (f s - h s) ^ 2 - md ^ 2 := by
      have e1 : ∀ s, M.prob x a s * (f s - h s - md) ^ 2 = M.prob x a s * (f s - h s) ^ 2 -
          2 * md * (M.prob x a s * (f s - h s)) + M.prob x a s * md ^ 2 := fun s => by ring
      rw [sum_congr rfl fun s _ => e1 s, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
        hM.2 x a]
      ring
    rw [e]
    have := wsum_lec hM (x := x) (a := a) (f := fun s => (f s - h s) ^ 2) (c := d ^ 2) fun s => by
      have h0 : 0 ≤ d := (abs_nonneg _).trans (hd s)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd s) 2
    nlinarith [sq_nonneg md]
  calc ∑ s, M.prob x a s * (f s - mf) ^ 2
      ≤ ∑ s, (2 * (M.prob x a s * (h s - mh) ^ 2) +
          2 * (M.prob x a s * (f s - h s - md) ^ 2)) := sum_le_sum fun s _ => hpt s
    _ = 2 * ∑ s, M.prob x a s * (h s - mh) ^ 2 +
          2 * ∑ s, M.prob x a s * (f s - h s - md) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * ∑ s, M.prob x a s * (h s - mh) ^ 2 + 2 * d ^ 2 := by linarith

variable {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1)
  (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {g : (S → A → ℝ) → S → A}
  (hg : ∀ (f : S → A → ℝ) (x : S) (b : A), f x b ≤ f x (g f x))

omit [DecidableEq S] [DecidableEq A] in
include hM hr hγ0 hγ1 hg in
-- Outside the bad event, the non-stationary policy is `ε`-optimal.
private theorem good_of_not_bad {ε ι : ℝ} {K m : ℕ} (hm : 0 < m) (hι : 0 < ι) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hhε : √(1 / (1 - γ)) * ε ≤ 1)
    (hℓ : (1 / (1 - γ)) ^ 2 * (ι / m) ≤ ε ^ 2 / 2500)
    (hK : 10 * (1 / (1 - γ)) * Real.log (10 * (1 / (1 - γ)) / ε) ≤ K) (θa θb : ℝ)
    (hθa : θa = 2 * √((1 / (1 - γ)) ^ 3 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))))
    (hθb : θb = 2 * √((1 / (1 - γ)) ^ 2 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))))
    (z bb Bsq : ℕ → ℝ) (hz : ∀ j, z j = 2 * θa + 2 * (1 / (1 - γ) + j) * γ ^ j)
    (hbb0 : bb 0 = 0) (hbb : ∀ j, bb (j + 1) = z j + γ ^ (j + 1) * (1 / (1 - γ)) +
      1 / (1 - γ) * θb)
    (hBsq : ∀ k, Bsq k = ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) * bb j ^ 2)
    (y : Fin K → Fin m → S → A → S)
    (hnb : ∀ k < K, ∀ x a, ¬ (θa ≤ |errS M γ (wa γ k) y x a| ∨ θb ≤ |errS M γ (wb k) y x a| ∨
      (2 * √(2 / m * (1 / (1 - γ) * var M (optimalValue M γ hM hγ0 hγ1) x a + Bsq k) * ι) +
          2 * ι / (m / (2 * (1 / (1 - γ)))) ≤ |errS M γ (wa γ k) y x a| ∧
        errW M γ (wa γ k) y x a ≤
          2 / m * (1 / (1 - γ) * var M (optimalValue M γ hM hγ0 hγ1) x a + Bsq k))))
    (x : S) :
    optimalValue M γ hM hγ0 hγ1 x - nonstationaryValue M γ hM hγ0 hγ1
      (fun k => g (avgIter γ (sampleQ M γ y) k).1) K x ≤ ε := by
  have h1γ : 0 < 1 - γ := by linarith
  set H := 1 / (1 - γ) with hHdef
  have hH1 : 1 ≤ H := by rw [hHdef, le_div_iff₀ h1γ]; linarith
  have hH0 : 0 < H := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set V := optimalValue M γ hM hγ0 hγ1 with hVdef
  set ℓ := ι / m with hℓdef
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hΛ : 2 * ι / (m / (2 * H)) = 4 * H * ℓ := by rw [hℓdef]; field_simp; ring
  -- The module on error propagation.
  have hprop := averagedValueIteration_error_propagation hM hr hγ0 hγ1 (sampleQ M γ y) hg
  dsimp only at hprop
  obtain ⟨hA, hB, hC⟩ := hprop
  -- The bounds outside the bad event.
  have hθb0 : 0 ≤ θb := by rw [hθb]; positivity
  have hθa0 : 0 ≤ θa := by rw [hθa]; positivity
  have heps : ∀ j < K, ∀ x a, |sErr M γ y j x a| ≤ θb := fun j hj x a => by
    have := hnb j hj x a
    push Not at this
    rw [← errS_wb y hj x a]; exact this.2.1.le
  have hE : ∀ k ≤ K, ∀ x a, |∑ j ∈ range k, γ ^ (k - 1 - j) * sErr M γ y j x a| ≤ θa := by
    intro k hk x a
    rcases k with _ | k
    · simpa using hθa0
    · have := hnb k (by omega) x a
      push Not at this
      rw [← errS_wa y (by omega) x a]; exact this.1.le
  have hzb : ∀ j ≤ K, ∀ x, V x - nonstationaryValue M γ hM hγ0 hγ1
      (fun k => g (avgIter γ (sampleQ M γ y) k).1) j x ≤ z j := fun j hj x => by
    rw [hz]
    exact hB j θa (fun k hk => hE k (le_trans hk hj)) x
  have hbbV : ∀ i, i + 1 < K → ∀ x, |V x - (avgIter γ (sampleQ M γ y) (i + 1)).2 x| ≤
      bb (i + 1) := fun i hi x => by
    have h1 := hA i θb (fun j hj => heps j (by omega)) x
    have h2 := hzb i (by omega) x
    rw [hbb]
    linarith
  have hW : ∀ k < K, ∀ x a, errW M γ (wa γ k) y x a ≤ 2 / m * (H * var M V x a + Bsq k) := by
    intro k hk x a
    have hvarV : 0 ≤ var M V x a := sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (sq_nonneg _)
    have hvj : ∀ j ≤ k, var M (avgIter γ (sampleQ M γ y) j).2 x a ≤
        2 * var M V x a + 2 * bb j ^ 2 := by
      intro j hj
      rcases j with _ | i
      · have : var M (avgIter γ (sampleQ M γ y) 0).2 x a = 0 := by
          simp [var, avgIter]
        rw [this, hbb0]; nlinarith
      · refine var_le_two hM (fun s => ?_) x a
        rw [abs_sub_comm]; exact hbbV i (by omega) s
    have hsplit : errW M γ (wa γ k) y x a = ∑ j ∈ range (k + 1),
        γ ^ (2 * (k - j)) * (γ ^ 2 / m) * var M (avgIter γ (sampleQ M γ y) j).2 x a := by
      rw [errW, ← sum_subset (range_subset_range.2 (show k + 1 ≤ K by omega))]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [wa, show j ≤ k by omega, ↓reduceIte, ← pow_mul, mul_comm (k - j) 2]
      · intro j _ hj
        rw [mem_range] at hj
        simp only [wa, show ¬ j ≤ k by omega, ↓reduceIte]; ring
    have hgeo : ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) ≤ H := by
      refine le_trans (sum_le_sum fun j hj => ?_) (dsum_le hγ0 hγ1 (k + 1))
      rw [mem_range] at hj
      rw [show k + 1 - 1 - j = k - j by omega]
      exact pow_le_pow_of_le_one hγ0 hγ1.le (by omega)
    have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
    rw [hsplit]
    calc ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) * (γ ^ 2 / m) *
          var M (avgIter γ (sampleQ M γ y) j).2 x a
        ≤ ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) * (1 / m) *
          (2 * var M V x a + 2 * bb j ^ 2) := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          have hp := pow_nonneg hγ0 (2 * (k - j))
          have hv0 : 0 ≤ var M (avgIter γ (sampleQ M γ y) j).2 x a :=
            sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (sq_nonneg _)
          have h1 : γ ^ 2 / m ≤ 1 / m := div_le_div_of_nonneg_right hγ2 hmR.le
          have h2 := hvj j (by omega)
          calc γ ^ (2 * (k - j)) * (γ ^ 2 / m) * var M (avgIter γ (sampleQ M γ y) j).2 x a
              ≤ γ ^ (2 * (k - j)) * (1 / m) * var M (avgIter γ (sampleQ M γ y) j).2 x a := by
                gcongr
            _ ≤ γ ^ (2 * (k - j)) * (1 / m) * (2 * var M V x a + 2 * bb j ^ 2) := by gcongr
      _ = 2 / m * (var M V x a * ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) + Bsq k) := by
          rw [hBsq, mul_sum, ← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ 2 / m * (H * var M V x a + Bsq k) := by
          have h1 := mul_le_mul_of_nonneg_left hgeo hvarV
          have h2m : 0 ≤ 2 / (m : ℝ) := by positivity
          refine mul_le_mul_of_nonneg_left ?_ h2m
          linarith [mul_comm (var M V x a) H]
  -- The refined bound on `E_{k+1}`.
  set h := √H with hhdef
  set sl := √ℓ with hsldef
  have hh0 : 0 ≤ h := Real.sqrt_nonneg H
  have hs0 : 0 ≤ sl := Real.sqrt_nonneg ℓ
  have hhH : h ^ 2 = H := Real.sq_sqrt hH0.le
  have hsℓ : sl ^ 2 = ℓ := Real.sq_sqrt hℓ0
  set c := 2 * √2 * h * sl with hcdef
  set β : ℕ → ℝ := fun k => 2 * √2 * sl * √(Bsq (k - 1)) + 4 * H * sl ^ 2 with hβdef
  have hBsq0 : ∀ k, 0 ≤ Bsq k := fun k => by rw [hBsq]; positivity
  have hEc : ∀ k, 1 ≤ k → k ≤ K → ∀ x a, |∑ j ∈ range k, γ ^ (k - 1 - j) * sErr M γ y j x a| ≤
      c * stdDev M V x a + β k := by
    intro k hk1 hkK x a
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : k' < K := by omega
    have hn := hnb k' hk' x a
    have hlt : |errS M γ (wa γ k') y x a| <
        2 * √(2 / m * (H * var M V x a + Bsq k') * ι) + 2 * ι / (m / (2 * H)) := by
      by_contra hc
      push Not at hc
      exact hn (Or.inr (Or.inr ⟨hc, hW k' hk' x a⟩))
    have hvarV : 0 ≤ var M V x a := sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (sq_nonneg _)
    have hstd : stdDev M V x a = √(var M V x a) := rfl
    have hsq : √(2 / m * (H * var M V x a + Bsq k') * ι) ≤
        √2 * h * sl * stdDev M V x a + √2 * sl * √(Bsq k') := by
      have e : 2 / m * (H * var M V x a + Bsq k') * ι =
          (√2 * h * sl * stdDev M V x a) ^ 2 + (√2 * sl * √(Bsq k')) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hhH, hsℓ,
          hstd, Real.sq_sqrt hvarV, Real.sq_sqrt (hBsq0 k'), hℓdef]
        field_simp
      rw [e]
      have hA : 0 ≤ √2 * h * sl * stdDev M V x a := by rw [hstd]; positivity
      have hB : 0 ≤ √2 * sl * √(Bsq k') := by positivity
      calc √((√2 * h * sl * stdDev M V x a) ^ 2 + (√2 * sl * √(Bsq k')) ^ 2)
          ≤ √((√2 * h * sl * stdDev M V x a + √2 * sl * √(Bsq k')) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hA hB])
        _ = _ := Real.sqrt_sq (by positivity)
    rw [errS_wa y hk' x a] at hlt
    simp only [Nat.add_sub_cancel] at hlt ⊢
    rw [hΛ] at hlt
    simp only [hβdef, hcdef, Nat.add_sub_cancel, hsℓ]
    nlinarith
  have hzK : ∀ j < K, ∀ x, V x - nonstationaryValue M γ hM hγ0 hγ1
      (fun k => g (avgIter γ (sampleQ M γ y) k).1) j x ≤ z j := fun j hj x => hzb j hj.le x
  have hc0 : 0 ≤ c := by positivity
  have hmain := hC K c β z hc0 hEc hzK x
  -- The final arithmetic.
  have hsε : H * sl ≤ ε / 50 := by
    have h1 : (H * sl) ^ 2 ≤ (ε / 50) ^ 2 := by
      rw [mul_pow, hsℓ]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
  have hθa' : θa = 2 * (H * h * sl) + 4 * H * sl ^ 2 := by
    rw [hθa, hΛ, hsℓ]
    have : H ^ 3 / m * ι = (H * h * sl) ^ 2 := by
      rw [mul_pow, mul_pow, hhH, hsℓ, hℓdef]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hθb' : θb = 2 * (H * sl) + 4 * H * sl ^ 2 := by
    rw [hθb, hΛ, hsℓ]
    have : H ^ 2 / m * ι = (H * sl) ^ 2 := by
      rw [mul_pow, hsℓ, hℓdef]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hfin := final_le hγ0 hγ1 hHdef hhH hh0 hε hε1 hhε hs0 hsε hK z bb Bsq θa θb hθa' hθb' hz
    hbb0 hbb hBsq
  have e1 : 6 * c * √H = 6 * (2 * √2 * h * sl) * h := by rw [hcdef]
  have e2 : ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) =
      ∑ j ∈ range K, γ ^ (K - 1 - j) * (2 * √2 * sl * √(Bsq j) + 4 * H * sl ^ 2) := by
    refine sum_congr rfl fun j _ => ?_
    simp only [hβdef, Nat.add_sub_cancel]
  rw [e1, e2, ← hHdef, hcdef] at hmain
  linarith

end Theorem

/-- **With rewards in $[-1, 1]$, $0 \le \gamma < 1$, $0 < \varepsilon \le 1/\sqrt H$ and $0 < \delta
< 1$, averaged value iteration with a generative model, run for $K \ge 10 H \log(10H/\varepsilon)$
iterations with $m \ge 2500 H^2 \log(6K|S||A|/\delta)/\varepsilon^2$ independent samples per pair
and iteration, returns with probability at least $1 - \delta$ a non-stationary policy whose value is
within $\varepsilon$ of the optimal value at every state.** Let $M$ be a Markov decision process
with a finite set of states $S$, a finite nonempty set of actions $A$, stochastic transition
probabilities $P$ and rewards $|r| \le 1$, let $0 \le \gamma < 1$, $H = 1/(1-\gamma)$, and let $V^*$
be the optimal value. Let $0 < \varepsilon \le 1/\sqrt H$ and $0 < \delta < 1$, let $K$ and $m$ be
the numbers of iterations and of samples per pair and iteration, and let $\iota =
\log(6K|S||A|/\delta)$. Assume $$K \ge 10 H \log(10H/\varepsilon), \qquad m \ge 2500 H^2 \iota /
\varepsilon^2.$$ For every iteration $k < K$, every index $i < m$ and every pair $(x, a)$, a next
state $y_{k,i,x,a}$ is drawn from $P(\cdot \mid x, a)$, all independently: the probability of a set
of sample arrays is the sum, over its arrays, of the products of the transition probabilities.
Averaged value iteration sets $s_0 = 0$, $v_0 = 0$, $$s_{k+1}(x, a) = r(x, a) + \frac{\gamma}{m}
\sum_{i < m} v_k(y_{k,i,x,a}) + \gamma s_k(x, a), \qquad v_{k+1}(x) = \max_a s_{k+1}(x, a) - \gamma
\max_a s_k(x, a),$$ and $\pi_k$ is greedy for $s_k$, with any tie rule. Let $u_K$ be the value of
the non-stationary policy that plays $\pi_K, \pi_{K-1}, \dots, \pi_1$ and then $\pi_0$ for ever.
Then, with probability at least $1 - \delta$, $V^*(x) - u_K(x) \le \varepsilon$ for every state $x$.

With the least $K$ and $m$ allowed, the total number of samples, $K m |S| |A|$, is, for nonempty
$S$, of order $H^3 |S| |A| \log(10H/\varepsilon) \log(6K|S||A|/\delta) / \varepsilon^2$: the order
of the lower bound that the source quotes for algorithms with a generative model, up to logarithms.
The algorithm stores no model and uses no variance reduction. The hypothesis
$\varepsilon \le 1/\sqrt H$ is also made in the source. The policy is not stationary; the source
also bounds the loss of the last greedy policy, for another averaging coefficient and
$\varepsilon \le 1/H$, which is not treated here.

Source: [T. Kozuno, W. Yang, N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi
Azar, M. Valko, R. Munos, O. Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with
a Generative Model is Minimax Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and
Appendices C to E)][kozuno2022kl], for the algorithm, the theorem with constants that are not
specified, and the plan of the proof. The lower bound of order $H^3 |S| |A| / \varepsilon^2$, up to
logarithms, on the number of samples of algorithms with a generative model is from M. Gheshlaghi
Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of reinforcement
learning with a generative model*, Machine Learning 91 (2013) (not read; unverified). Derived here:
the theorem with these explicit constants, with its proof, which follows that plan with one
exponential inequality in place of the inequalities of Azuma-Hoeffding and of Bernstein. -/
theorem averagedValueIteration_sample_complexity [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : MDP S A ℝ) (hM : M.Stochastic)
    (hr : ∀ x a, |M.reward x a| ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (g : (S → A → ℝ) → S → A) (hg : ∀ (f : S → A → ℝ) (x : S) (b : A), f x b ≤ f x (g f x))
    {ε δ : ℝ} (hε : 0 < ε)
    (hεγ : ε ≤ √(1 - γ)) (hδ : 0 < δ) (hδ1 : δ < 1) {K m : ℕ}
    (hK : 10 / (1 - γ) * Real.log (10 / ((1 - γ) * ε)) ≤ K)
    (hm : 2500 / ((1 - γ) ^ 2 * ε ^ 2) *
      Real.log (6 * K * Fintype.card S * Fintype.card A / δ) ≤ m) :
    1 - δ ≤ ∑ y ∈ univ.filter (fun y : Fin K → Fin m → S → A → S => ∀ x,
        optimalValue M γ hM hγ0 hγ1 x - nonstationaryValue M γ hM hγ0 hγ1
          (fun k => g (avgIter γ (fun k v x a => M.reward x a + γ / m *
            ∑ i, if h : k < K then v (y ⟨k, h⟩ i x a) else 0) k).1) K x ≤ ε),
      ∏ k, ∏ i, ∏ x, ∏ a, M.prob x a (y k i x a) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · -- No state: every sample array is good and the total mass is one.
    rw [filter_true_of_mem fun y _ x => (IsEmpty.false x).elim]
    have h1 : ∀ y : Fin K → Fin m → S → A → S,
        ∏ k, ∏ i, ∏ x, ∏ a, M.prob x a (y k i x a) = 1 := fun y => by
      simp only [univ_eq_empty, prod_empty, prod_const_one]
    rw [sum_congr rfl fun y _ => h1 y, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (1 : ℝ) ≤ Fintype.card (Fin K → Fin m → S → A → S) := by
      exact_mod_cast Fintype.card_pos
    linarith
  have h1γ : 0 < 1 - γ := by linarith
  set H := 1 / (1 - γ) with hHdef
  have hH1 : 1 ≤ H := by rw [hHdef, le_div_iff₀ h1γ]; linarith
  have hH0 : 0 < H := by linarith
  have hε1 : ε ≤ 1 := hεγ.trans (Real.sqrt_le_one.2 (by linarith)) |>.trans le_rfl
  have hhε : √H * ε ≤ 1 := by
    calc √H * ε ≤ √H * √(1 - γ) := mul_le_mul_of_nonneg_left hεγ (Real.sqrt_nonneg _)
      _ = 1 := by
        rw [← Real.sqrt_mul hH0.le, hHdef, div_mul_cancel₀ _ h1γ.ne', Real.sqrt_one]
  have hK' : 10 * H * Real.log (10 * H / ε) ≤ K := by
    have e1 : 10 * H = 10 / (1 - γ) := by rw [hHdef]; ring
    have e2 : 10 * H / ε = 10 / ((1 - γ) * ε) := by rw [hHdef]; field_simp
    rw [e2, e1]; exact hK
  obtain ⟨hK10, -⟩ := G_small hH1 hε hε1 hK'
  have hKpos : 0 < K := by exact_mod_cast (show (0 : ℝ) < K by linarith)
  -- The level `ι = log(6K|S||A|/δ)`.
  set ι := Real.log (6 * K * Fintype.card S * Fintype.card A / δ) with hιdef
  have hSA : (1 : ℝ) ≤ Fintype.card S * Fintype.card A := by
    have h1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
    have h2 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hratio : 1 < 6 * K * Fintype.card S * Fintype.card A / δ := by
    rw [lt_div_iff₀ hδ]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
    nlinarith
  have hι : 0 < ι := Real.log_pos hratio
  have hexpι : 6 * K * Fintype.card S * Fintype.card A * Real.exp (-ι) = δ := by
    rw [Real.exp_neg, hιdef, Real.exp_log (by linarith)]
    field_simp
  have hmpos : 0 < m := by
    have : 0 < 2500 / ((1 - γ) ^ 2 * ε ^ 2) * ι := by positivity
    exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hℓ : H ^ 2 * (ι / m) ≤ ε ^ 2 / 2500 := by
    have hm' : 2500 * H ^ 2 * ι / ε ^ 2 ≤ m := by
      have e : 2500 / ((1 - γ) ^ 2 * ε ^ 2) * ι = 2500 * H ^ 2 * ι / ε ^ 2 := by
        rw [hHdef]; field_simp
      rw [← e]; exact hm
    rw [div_le_iff₀ (by positivity)] at hm'
    rw [mul_div_assoc', div_le_div_iff₀ hmR (by norm_num)]
    nlinarith
  -- The thresholds and the bounds of the rough step.
  set θa := 2 * √(H ^ 3 / m * ι) + 2 * ι / (m / (2 * H)) with hθa
  set θb := 2 * √(H ^ 2 / m * ι) + 2 * ι / (m / (2 * H)) with hθb
  set z : ℕ → ℝ := fun j => 2 * θa + 2 * (H + j) * γ ^ j with hz
  set bb : ℕ → ℝ := fun j => if j = 0 then 0 else z (j - 1) + γ ^ j * H + H * θb with hbb
  set Bsq : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), γ ^ (2 * (k - j)) * bb j ^ 2 with hBsq
  set Vc : ℕ → S → A → ℝ := fun k x a =>
    2 / m * (H * var M (optimalValue M γ hM hγ0 hγ1) x a + Bsq k) with hVc
  have hVc0 : ∀ k x a, 0 ≤ Vc k x a := fun k x a => by
    have : 0 ≤ var M (optimalValue M γ hM hγ0 hγ1) x a :=
      sum_nonneg fun s _ => mul_nonneg (hM.1 x a s) (sq_nonneg _)
    simp only [hVc, hBsq]; positivity
  have hbad := prob_bad_le hM hr hγ0 hγ1 (K := K) hmpos hι Vc hVc0
  rw [hexpι] at hbad
  -- Outside the bad event the sample array is good.
  have hgood : ∀ y : Fin K → Fin m → S → A → S, ¬ (∃ k < K, ∃ x a,
      2 * √((1 / (1 - γ)) ^ 3 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
        |errS M γ (wa γ k) y x a| ∨
      2 * √((1 / (1 - γ)) ^ 2 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
        |errS M γ (wb k) y x a| ∨
      (2 * √(Vc k x a * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤ |errS M γ (wa γ k) y x a| ∧
        errW M γ (wa γ k) y x a ≤ Vc k x a)) →
      ∀ x, optimalValue M γ hM hγ0 hγ1 x - nonstationaryValue M γ hM hγ0 hγ1
        (fun k => g (avgIter γ (sampleQ M γ y) k).1) K x ≤ ε := fun y hy x => by
    push Not at hy
    refine good_of_not_bad hM hr hγ0 hγ1 hg hmpos hι hε hε1 hhε hℓ hK' θa θb rfl rfl z bb Bsq
      (fun j => rfl) (by simp [hbb])
      (fun j => by simp only [hbb, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]; rfl) (fun k => rfl) y
      (fun k hk x a hc => ?_) x
    have := hy k hk x a
    rcases hc with h | h | h
    · exact absurd h (not_le.2 this.1)
    · exact absurd h (not_le.2 this.2.1)
    · exact absurd h.2 (not_le.2 (this.2.2 h.1))
  -- The total mass is one.
  have htot : ∑ y : Fin K → Fin m → S → A → S, sampleW M y = 1 := by
    simp only [sampleW]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Fin m → S → A → S) => batchW M b)]
    simp only [batchW, sum_batch hM, prod_const_one]
  have hρ : ∀ y : Fin K → Fin m → S → A → S, 0 ≤ sampleW M y := fun y =>
    prod_nonneg fun k _ => prod_nonneg fun i _ => prod_nonneg fun x' _ =>
      prod_nonneg fun a' _ => hM.1 _ _ _
  rw [sum_filter]
  change 1 - δ ≤ ∑ y : Fin K → Fin m → S → A → S, if (∀ x, optimalValue M γ hM hγ0 hγ1 x -
    nonstationaryValue M γ hM hγ0 hγ1 (fun k => g (avgIter γ (sampleQ M γ y) k).1) K x ≤ ε)
    then sampleW M y else 0
  calc 1 - δ ≤ ∑ y : Fin K → Fin m → S → A → S, sampleW M y - ∑ y : Fin K → Fin m → S → A → S,
        sampleW M y * (if ∃ k < K, ∃ x a,
          2 * √((1 / (1 - γ)) ^ 3 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
            |errS M γ (wa γ k) y x a| ∨
          2 * √((1 / (1 - γ)) ^ 2 / m * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
            |errS M γ (wb k) y x a| ∨
          (2 * √(Vc k x a * ι) + 2 * ι / (m / (2 * (1 / (1 - γ)))) ≤
            |errS M γ (wa γ k) y x a| ∧ errW M γ (wa γ k) y x a ≤ Vc k x a)
        then 1 else 0) := by rw [htot]; linarith
    _ ≤ _ := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun y _ => ?_
        split_ifs with h1 h2 h2
        · linarith [hρ y]
        · linarith
        · linarith
        · exact absurd (hgood y h1) h2

end Cslib.Algorithms.Lean.MarkovDecision
