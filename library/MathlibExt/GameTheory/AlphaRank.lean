/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# The α-Rank chain of a potential game

In a finite game, let `A_k` be the nonempty strategy set of player `k` and `M_k` the player's
payoff. Assume `α > 0`, `m ≥ 2` and `η > 0` with `η ∑_k (|A_k| - 1) ≤ 1`. The α-Rank chain moves
from a pure profile `σ` to a profile `τ` differing in the strategy of exactly one player `k` with
probability `η ρ(M_k(τ) - M_k(σ))`, where `ρ(d) = 1 / ∑_{j < m} e^{-j α d}`. The identity `ρ(d) =
e^{α (m - 1) d} ρ(-d)` makes the chain reversible exactly when the game has an exact potential, and
then its only stationary law is the Gibbs law `e^{α (m - 1) φ} / Z` of the potential `φ`.

## Definitions

* `fixation`: the factor `ρ` used in the transition probabilities; its interpretation as a mutant
  fixation probability is not formalized.
* `rate`: the off-diagonal weights of the α-Rank matrix.
* `alphaRankMatrix`: the matrix with these off-diagonal weights and row sums one.

## Statements

* `alphaRankMatrix_spec`: the chain is stochastic; it satisfies detailed balance for a positive
  vector if and only if the game has an exact potential; and for a potential game its only
  stationary probability vector is the Gibbs law of the potential.

A payoff potential `φ` corresponds to the exact potential `-φ` for the costs `-M_k` in
`MathlibExt.GameTheory.PotentialGame`. Uniqueness of the stationary law comes from
`MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable`: every profile reaches a
fixed one by changing one player's strategy at a time.

## References

* S. Omidshafiei, C. Papadimitriou, G. Piliouras, K. Tuyls, M. Rowland, J.-B. Lespiau,
  W. M. Czarnecki, M. Lanctot, J. Perolat and R. Munos, *α-Rank: Multi-Agent Evaluation by
  Evolution*, Scientific Reports 9, 9937, 2019 (not read; unverified): the α-Rank chain on pure
  strategy profiles and its fixation probabilities.
* B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in evolutionary
  games*, PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2, Eq. (4) (not
  read; unverified): the fixation formula of the pairwise comparison process.
-/

@[expose] public section

open Finset Matrix Real Function
open MathlibExt.GameTheory.PotentialGame (IsExactPotential)

namespace MathlibExt.GameTheory.AlphaRank

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-! ### Profiles that differ in one strategy -/

omit [DecidableEq ι] in
private theorem cond_symm {σ τ : ∀ i, S i} {k : ι} (h : σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) :
    τ k ≠ σ k ∧ ∀ j, j ≠ k → τ j = σ j :=
  ⟨fun e ↦ h.1 e.symm, fun j hj ↦ (h.2 j hj).symm⟩

private theorem update_of_cond {σ τ : ∀ i, S i} {k : ι}
    (h : σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) : update σ k (τ k) = τ := by
  funext j
  by_cases hj : j = k
  · subst hj
    exact update_self _ _ _
  · rw [update_of_ne hj, h.2 j hj]

private theorem cond_update {σ : ∀ i, S i} {k : ι} {a : S k} (ha : a ≠ σ k) :
    σ k ≠ update σ k a k ∧ ∀ j, j ≠ k → σ j = update σ k a j :=
  ⟨by rw [update_self]; exact ha.symm, fun j hj ↦ (update_of_ne hj _ _).symm⟩

variable [Fintype ι] [∀ i, DecidableEq (S i)]


/-- **Fixation factor for the α-Rank matrix.** For real numbers $\alpha$ and $d$ and a natural
number $m$, let

$$\rho(d) = \Bigl(\sum_{j=0}^{m-1} e^{-j \alpha d}\Bigr)^{-1},$$

with $\rho(d) = 0$ when $m = 0$ (the empty sum, reading $1/0$ as $0$). For $m \ge 1$ it is
$(1 - e^{-\alpha d}) / (1 - e^{-m \alpha d})$ when $\alpha d \ne 0$ and $1/m$ when $\alpha d = 0$.

Source: S. Omidshafiei, C. Papadimitriou, G. Piliouras, K. Tuyls, M. Rowland, J.-B. Lespiau, W. M.
Czarnecki, M. Lanctot, J. Perolat and R. Munos, *α-Rank: Multi-Agent Evaluation by Evolution*,
Scientific Reports 9, 9937, 2019 (not read; unverified), for the probability that a mutant strategy
with payoff advantage $d$ takes over a population of $m \ge 2$ individuals, with selection intensity
$\alpha > 0$; adapted: here the formula is defined for all real $\alpha$ and $d$ and every natural
number $m$. For $m \ge 2$ and $\alpha > 0$, with the Fermi imitation function $f(x) = 1 / (1 +
e^{-x})$ and a constant payoff advantage $d$, it is also the fixation formula of the pairwise
comparison process (not formalized): B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating
weak selection in evolutionary games*, PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information,
Section 2, Eq. (4) (not read; unverified). -/
noncomputable def fixation (α : ℝ) (m : ℕ) (d : ℝ) : ℝ :=
  (∑ j ∈ range m, exp (-(j * α * d)))⁻¹

/-- **Off-diagonal weights of the α-Rank matrix.** Let a game have finitely many players $k$, each
with a nonempty set $A_k$ of strategies, and a payoff $M_k(\sigma) \in \mathbb{R}$ for each player
$k$ at each pure strategy profile $\sigma \in \prod_k A_k$. The strategy sets need not be finite.
For real numbers $\alpha$ and $\eta$ and a natural number $m$, the weight from a profile $\sigma$ to
a profile $\tau$ is $\eta\, \rho(M_k(\tau) - M_k(\sigma))$ if $\tau$ differs from $\sigma$ in the
strategy of exactly one player $k$, and $0$ otherwise (in particular for $\tau = \sigma$), where
$\rho(d) = (\sum_{j=0}^{m-1} e^{-j \alpha d})^{-1}$, read as $0$ when $m = 0$.

Source: S. Omidshafiei, C. Papadimitriou, G. Piliouras, K. Tuyls, M. Rowland, J.-B. Lespiau,
W. M. Czarnecki, M. Lanctot, J. Perolat and R. Munos, *α-Rank: Multi-Agent Evaluation by Evolution*,
Scientific Reports 9, 9937, 2019 (not read; unverified), for the transition probabilities of the
α-Rank chain between profiles that differ in one strategy; adapted: here for all real $\alpha$ and
$\eta$ and every natural number $m$. -/
noncomputable def rate (G : StrategicGame ι S) (α : ℝ) (m : ℕ) (η : ℝ) (σ τ : ∀ i, S i) : ℝ :=
  ∑ k, if σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j then
    η * fixation α m (G.payoff k τ - G.payoff k σ) else 0

variable [∀ i, Fintype (S i)]

/-- **α-Rank matrix of a finite game.** Let a finite game have finitely many players $k$, each with
a finite nonempty set $A_k$ of strategies, and a payoff $M_k(\sigma) \in \mathbb{R}$ for each player
$k$ at each pure strategy profile $\sigma \in \prod_k A_k$. For real numbers $\alpha$ and $\eta$ and
a natural number $m$, let

$$\rho(d) = \Bigl(\sum_{j=0}^{m-1} e^{-j \alpha d}\Bigr)^{-1}$$

for real $d$, with $\rho = 0$ when $m = 0$ (the empty sum, reading $1/0$ as $0$). The α-Rank matrix
$C$ is indexed by pure profiles with, for profiles $\tau \ne \sigma$,

* $C(\sigma, \tau) = \eta \, \rho(M_k(\tau) - M_k(\sigma))$ if $\tau$ differs from $\sigma$ in the
  strategy of exactly one player $k$,
* $C(\sigma, \tau) = 0$ if they differ in the strategies of two or more players,

and $C(\sigma, \sigma) = 1 - \sum_{\tau \ne \sigma} C(\sigma, \tau)$. The definition takes every
real $\alpha$ and $\eta$ and every natural number $m$; the resulting matrix need not be stochastic.

Source: S. Omidshafiei, C. Papadimitriou, G. Piliouras, K. Tuyls, M. Rowland, J.-B. Lespiau, W. M.
Czarnecki, M. Lanctot, J. Perolat and R. Munos, *α-Rank: Multi-Agent Evaluation by Evolution*,
Scientific Reports 9, 9937, 2019 (not read; unverified), for the α-Rank chain on pure strategy
profiles, whose stationary law ranks the profiles; adapted: here the matrix is defined for all real
$\alpha$ and $\eta$ and every natural number $m$, with each diagonal entry equal to one minus the
sum of the other entries of its row. -/
noncomputable def alphaRankMatrix (G : StrategicGame ι S) (α : ℝ) (m : ℕ) (η : ℝ) :
    Matrix (∀ i, S i) (∀ i, S i) ℝ :=
  Matrix.of fun σ τ ↦ rate G α m η σ τ + if σ = τ then 1 - ∑ τ', rate G α m η σ τ' else 0

/-! ### The function `ρ` -/

private theorem fixation_pos {α : ℝ} {m : ℕ} (hm : 1 ≤ m) (d : ℝ) : 0 < fixation α m d :=
  inv_pos.2 (sum_pos (fun j _ ↦ exp_pos _) (nonempty_range_iff.2 (by omega)))

private theorem fixation_le_one {α : ℝ} {m : ℕ} (hm : 1 ≤ m) (d : ℝ) : fixation α m d ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  have h := single_le_sum (f := fun j : ℕ ↦ exp (-(j * α * d))) (fun j _ ↦ (exp_pos _).le)
    (mem_range.2 (show 0 < m by omega))
  simpa using h

-- Reversing the sum: `∑_{j < m} e^{j α d} = e^{α (m - 1) d} ∑_{j < m} e^{-j α d}`.
private theorem fixation_eq {α : ℝ} {m : ℕ} (hm : 1 ≤ m) (d : ℝ) :
    fixation α m d = exp (α * ((m : ℝ) - 1) * d) * fixation α m (-d) := by
  have hrev : ∑ j ∈ range m, exp (-(j * α * -d)) =
      exp (α * ((m : ℝ) - 1) * d) * ∑ j ∈ range m, exp (-(j * α * d)) := by
    rw [mul_sum, ← sum_range_reflect (fun j : ℕ ↦ exp (-(j * α * -d))) m]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j < m := mem_range.1 hj
    rw [← exp_add, Nat.cast_sub (show j ≤ m - 1 by omega), Nat.cast_sub hm, Nat.cast_one]
    congr 1
    ring
  have hpos : 0 < ∑ j ∈ range m, exp (-(j * α * d)) :=
    sum_pos (fun j _ ↦ exp_pos _) (nonempty_range_iff.2 (by omega))
  rw [fixation, fixation, hrev, mul_inv, ← mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', one_mul]

/-! ### The off-diagonal entries -/

variable {G : StrategicGame ι S} {α : ℝ} {m : ℕ} {η : ℝ}

-- The entry when `τ` differs from `σ` in the strategy of exactly the player `k`.
omit [∀ i, Fintype (S i)] in
private theorem rate_of_cond {σ τ : ∀ i, S i} {k : ι}
    (h : σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) :
    rate G α m η σ τ = η * fixation α m (G.payoff k τ - G.payoff k σ) := by
  unfold rate
  rw [sum_eq_single k]
  · exact ite_eq_left_of_eq_true _ _ (eq_true h)
  · intro k' _ hk'
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ h.1 (h'.2 k fun hk ↦ hk' hk.symm))
  · exact fun hk ↦ absurd (mem_univ k) hk

omit [∀ i, Fintype (S i)] in
private theorem rate_nonneg (hm : 1 ≤ m) (hη : 0 < η) (σ τ : ∀ i, S i) :
    0 ≤ rate G α m η σ τ :=
  sum_nonneg fun k _ ↦ by
    split_ifs
    · exact (mul_pos hη (fixation_pos hm _)).le
    · exact le_rfl

-- The profiles that differ from `σ` exactly in the strategy of `k` are the `update σ k a` with
-- `a ≠ σ k`.
private theorem filter_cond_eq (σ : ∀ i, S i) (k : ι) :
    univ.filter (fun τ : ∀ i, S i ↦ σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) =
      (univ.erase (σ k)).map ⟨update σ k, update_injective σ k⟩ := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, and_true, mem_map, mem_erase, Embedding.coeFn_mk]
  constructor
  · intro h
    exact ⟨τ k, fun e ↦ h.1 e.symm, update_of_cond h⟩
  · rintro ⟨a, ha, rfl⟩
    exact cond_update ha

private theorem sum_rate_le (hm : 1 ≤ m) (hη : 0 < η)
    (hη1 : η * ∑ k, ((Fintype.card (S k) : ℝ) - 1) ≤ 1) (σ : ∀ i, S i) :
    ∑ τ, rate G α m η σ τ ≤ 1 := by
  have hcard : ∀ k, ((univ.filter fun τ : ∀ i, S i ↦
      σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j).card : ℝ) = (Fintype.card (S k) : ℝ) - 1 := by
    intro k
    rw [filter_cond_eq, card_map, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨σ k⟩), Nat.cast_one]
  calc ∑ τ, rate G α m η σ τ
      = ∑ k, ∑ τ ∈ univ.filter (fun τ : ∀ i, S i ↦ σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j),
          η * fixation α m (G.payoff k τ - G.payoff k σ) := by
        unfold rate
        rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ k, ∑ τ ∈ univ.filter (fun τ : ∀ i, S i ↦ σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j), η :=
        sum_le_sum fun k _ ↦ sum_le_sum fun τ _ ↦
          mul_le_of_le_one_right hη.le (fixation_le_one hm _)
    _ = η * ∑ k, ((Fintype.card (S k) : ℝ) - 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ 1 := hη1

private theorem mem_rowStochastic_alphaRankMatrix (hm : 1 ≤ m) (hη : 0 < η)
    (hη1 : η * ∑ k, ((Fintype.card (S k) : ℝ) - 1) ≤ 1) :
    alphaRankMatrix G α m η ∈ rowStochastic ℝ (∀ i, S i) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · simp only [alphaRankMatrix, of_apply]
    split_ifs with h
    · linarith [rate_nonneg (G := G) (α := α) hm hη σ τ, sum_rate_le (G := G) (α := α) hm hη hη1 σ]
    · linarith [rate_nonneg (G := G) (α := α) hm hη σ τ]
  · simp only [alphaRankMatrix, of_apply]
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true (mem_univ σ))]
    ring

/-! ### Detailed balance and stationarity -/

-- Detailed balance follows from the same identity for every single-player move.
private theorem detailedBalance_of_forall {w : (∀ i, S i) → ℝ}
    (h : ∀ (σ τ : ∀ i, S i) (k : ι), (σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) →
      w σ * fixation α m (G.payoff k τ - G.payoff k σ) =
        w τ * fixation α m (G.payoff k σ - G.payoff k τ)) (σ τ : ∀ i, S i) :
    w σ * alphaRankMatrix G α m η σ τ = w τ * alphaRankMatrix G α m η τ σ := by
  simp only [alphaRankMatrix, of_apply]
  by_cases hst : σ = τ
  · subst hst
    rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hst),
    ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hst e.symm), add_zero, add_zero, rate, rate,
    mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hc : σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
      ite_eq_left_of_eq_true _ _ (eq_true (cond_symm hc)), mul_left_comm, h σ τ k hc,
      mul_left_comm]
  · have hc' : ¬ (τ k ≠ σ k ∧ ∀ j, j ≠ k → τ j = σ j) := fun h' ↦ hc (cond_symm h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc'),
      mul_zero, mul_zero]

private theorem vecMul_eq_of_detailedBalance (hm : 1 ≤ m) (hη : 0 < η)
    (hη1 : η * ∑ k, ((Fintype.card (S k) : ℝ) - 1) ≤ 1) {w : (∀ i, S i) → ℝ}
    (h : ∀ σ τ, w σ * alphaRankMatrix G α m η σ τ = w τ * alphaRankMatrix G α m η τ σ) :
    w ᵥ* alphaRankMatrix G α m η = w := by
  funext τ
  simp only [vecMul, dotProduct]
  rw [sum_congr rfl fun σ _ ↦ h σ τ, ← mul_sum,
    sum_row_of_mem_rowStochastic (mem_rowStochastic_alphaRankMatrix hm hη hη1) τ, mul_one]

-- An exact potential `φ` of the payoffs turns the Gibbs weights into a detailed-balance vector.
private theorem detailedBalance_gibbs (hm : 1 ≤ m) {φ : (∀ i, S i) → ℝ}
    (hφ : ∀ (σ τ : ∀ i, S i) (k : ι), (σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) →
      G.payoff k τ - G.payoff k σ = φ τ - φ σ) (Z : ℝ) (σ τ : ∀ i, S i) :
    exp (α * ((m : ℝ) - 1) * φ σ) / Z * alphaRankMatrix G α m η σ τ =
      exp (α * ((m : ℝ) - 1) * φ τ) / Z * alphaRankMatrix G α m η τ σ := by
  refine detailedBalance_of_forall (w := fun σ ↦ exp (α * ((m : ℝ) - 1) * φ σ) / Z)
    (fun σ τ k hc ↦ ?_) σ τ
  rw [fixation_eq hm (G.payoff k τ - G.payoff k σ), neg_sub, hφ σ τ k hc, ← mul_assoc,
    div_mul_eq_mul_div, ← exp_add]
  congr 3
  ring

/-! ### Reachability -/

-- Every profile reaches `r` with positive probability, changing one player at a time.
private theorem reachable (hm : 1 ≤ m) (hη : 0 < η)
    (hη1 : η * ∑ k, ((Fintype.card (S k) : ℝ) - 1) ≤ 1) (r : ∀ i, S i) (σ : ∀ i, S i) :
    ∃ n, 0 < (alphaRankMatrix G α m η ^ n) σ r := by
  set C := alphaRankMatrix G α m η
  have hP := mem_rowStochastic_alphaRankMatrix (G := G) (α := α) hm hη hη1
  suffices h : ∀ N, ∀ σ : ∀ i, S i, (univ.filter fun k ↦ σ k ≠ r k).card ≤ N →
      ∃ n, 0 < (C ^ n) σ r from h _ σ le_rfl
  have hself : ∀ σ : ∀ i, S i, (∀ k, σ k = r k) → ∃ n, 0 < (C ^ n) σ r := by
    intro σ hσ
    refine ⟨0, ?_⟩
    rw [funext hσ, pow_zero, one_apply_eq]
    exact one_pos
  intro N
  induction N with
  | zero =>
    intro σ hσ
    refine hself σ fun k ↦ ?_
    by_contra hk
    have : k ∈ univ.filter fun k ↦ σ k ≠ r k := mem_filter.2 ⟨mem_univ k, hk⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 hσ)] at this
    exact absurd this (notMem_empty k)
  | succ N ih =>
    intro σ hσ
    by_cases hD : ∀ k, σ k = r k
    · exact hself σ hD
    push Not at hD
    obtain ⟨k, hk⟩ := hD
    set τ := update σ k (r k)
    have hfilter : (univ.filter fun j ↦ τ j ≠ r j) = (univ.filter fun j ↦ σ j ≠ r j).erase k := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp [τ]
      · simp [τ, hj]
    have hmem : k ∈ univ.filter fun j ↦ σ j ≠ r j := mem_filter.2 ⟨mem_univ k, hk⟩
    obtain ⟨n, hn⟩ := ih τ (by rw [hfilter, card_erase_of_mem hmem]; omega)
    refine ⟨n + 1, ?_⟩
    have hστ : C σ τ = η * fixation α m (G.payoff k τ - G.payoff k σ) := by
      have hc := cond_update (σ := σ) (k := k) (a := r k) (Ne.symm hk)
      have hne : σ ≠ τ := fun e ↦ hc.1 (congrFun e k)
      simp only [C, alphaRankMatrix, of_apply]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), add_zero, rate_of_cond hc]
    rw [pow_succ', Matrix.mul_apply]
    calc 0 < C σ τ * (C ^ n) τ r := mul_pos (by rw [hστ]; exact mul_pos hη (fixation_pos hm _)) hn
      _ ≤ ∑ x, C σ x * (C ^ n) x r :=
        single_le_sum (f := fun x ↦ C σ x * (C ^ n) x r) (fun x _ ↦ mul_nonneg
          (nonneg_of_mem_rowStochastic hP) (nonneg_of_mem_rowStochastic (pow_mem hP n)))
          (mem_univ τ)

/-! ### The theorem -/

/-- **For $\alpha > 0$, $m \ge 2$ and $\eta > 0$ with $\eta \sum_k (|A_k| - 1) \le 1$, the α-Rank
matrix is stochastic, and it is reversible exactly for the games with an exact potential, whose
Gibbs law is then its only stationary law.** Let a finite game have finitely many players $k$, each
with a finite nonempty set $A_k$ of strategies, and a payoff $M_k(\sigma) \in \mathbb{R}$ for each
player $k$ at each pure strategy profile $\sigma \in \prod_k A_k$. Let $\alpha > 0$, let $m \ge 2$
be a natural number, and let $\eta > 0$ with $\eta \sum_k (|A_k| - 1) \le 1$. Let $\rho(d) = 1 /
\sum_{j=0}^{m-1} e^{-j \alpha d}$, and let $C$ be the matrix indexed by pure profiles with
$C(\sigma, \tau) = \eta\,\rho(M_k(\tau) - M_k(\sigma))$ if $\tau$ differs from $\sigma$ in the
strategy of exactly one player $k$, $C(\sigma, \tau) = 0$ if they differ in the strategies of two or
more players, and $C(\sigma, \sigma) = 1 - \sum_{\tau \ne \sigma} C(\sigma, \tau)$: the α-Rank
chain. Then:

1. $C$ is a stochastic matrix, with nonnegative entries and row sums $1$; moreover
   $0 < \rho(d) \le 1$ and $\rho(d) = e^{\alpha (m - 1) d} \rho(-d)$ for every real $d$;
2. the costs $-M_k$ have an exact potential, a function $\Phi$ on profiles with
   $M_k(\sigma) - M_k(\tau) = \Phi(\tau) - \Phi(\sigma)$ whenever $\tau$ differs from $\sigma$ at
   most in the strategy of player $k$, if and only if some vector $\pi$ with $\pi(\sigma) > 0$ for
   every profile $\sigma$ satisfies detailed balance,
   $\pi(\sigma) C(\sigma, \tau) = \pi(\tau) C(\tau, \sigma)$ for all profiles $\sigma, \tau$;
3. if $\varphi$ is an exact potential of the game, a function on profiles with
   $M_k(\tau) - M_k(\sigma) = \varphi(\tau) - \varphi(\sigma)$ whenever $\tau$ differs from $\sigma$
   at most in the strategy of player $k$, then a vector $\nu$ on profiles is a stationary
   probability vector of $C$, that is $\nu(\sigma) \ge 0$ for every $\sigma$,
   $\sum_\sigma \nu(\sigma) = 1$ and $\sum_\sigma \nu(\sigma) C(\sigma, \tau) = \nu(\tau)$ for every
   $\tau$, if and only if

   $$\nu(\sigma) = \frac{e^{\alpha (m - 1) \varphi(\sigma)}}
     {\sum_\tau e^{\alpha (m - 1) \varphi(\tau)}}$$

for every profile $\sigma$.

So for a potential game the only stationary law of the α-Rank chain is the Gibbs law of the
potential with inverse temperature $\alpha (m - 1)$, which orders the profiles as the potential
does.

Source: derived here. The chain is the α-Rank chain of S. Omidshafiei, C. Papadimitriou,
G. Piliouras, K. Tuyls, M. Rowland, J.-B. Lespiau, W. M. Czarnecki, M. Lanctot, J. Perolat and
R. Munos, *α-Rank: Multi-Agent Evaluation by Evolution*, Scientific Reports 9, 9937, 2019 (not read;
unverified). -/
theorem alphaRankMatrix_spec (G : StrategicGame ι S) {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 2 ≤ m)
    {η : ℝ} (hη : 0 < η) (hη1 : η * ∑ k, ((Fintype.card (S k) : ℝ) - 1) ≤ 1) :
    (alphaRankMatrix G α m η ∈ rowStochastic ℝ (∀ i, S i) ∧
      ∀ d, 0 < fixation α m d ∧ fixation α m d ≤ 1 ∧
        fixation α m d = exp (α * ((m : ℝ) - 1) * d) * fixation α m (-d)) ∧
    ((∃ Φ, IsExactPotential (fun i s ↦ -G.payoff i s) Φ) ↔
      ∃ w : (∀ i, S i) → ℝ, (∀ σ, 0 < w σ) ∧
        ∀ σ τ, w σ * alphaRankMatrix G α m η σ τ = w τ * alphaRankMatrix G α m η τ σ) ∧
    ∀ φ : (∀ i, S i) → ℝ, IsExactPotential (fun i s ↦ -G.payoff i s) (-φ) →
      ∀ ν : (∀ i, S i) → ℝ,
        ((∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧ ν ᵥ* alphaRankMatrix G α m η = ν) ↔
          ν = fun σ ↦ exp (α * ((m : ℝ) - 1) * φ σ) / ∑ τ, exp (α * ((m : ℝ) - 1) * φ τ) := by
  have hm1 : 1 ≤ m := by omega
  have hβ : 0 < α * ((m : ℝ) - 1) := mul_pos hα (by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have hP := mem_rowStochastic_alphaRankMatrix (G := G) (α := α) hm1 hη hη1
  -- A payoff potential gives the potential identity on single-player moves.
  have hpot : ∀ φ : (∀ i, S i) → ℝ, IsExactPotential (fun i s ↦ -G.payoff i s) (-φ) →
      ∀ (σ τ : ∀ i, S i) (k : ι), (σ k ≠ τ k ∧ ∀ j, j ≠ k → σ j = τ j) →
        G.payoff k τ - G.payoff k σ = φ τ - φ σ := by
    intro φ hφ σ τ k hc
    have h := hφ σ k (τ k)
    rw [update_of_cond hc] at h
    simp only [Pi.neg_apply] at h
    linarith
  have hne : Nonempty (∀ i, S i) := ⟨fun i ↦ (G.strategy_nonempty i).some⟩
  have hZ : ∀ φ : (∀ i, S i) → ℝ, 0 < ∑ τ, exp (α * ((m : ℝ) - 1) * φ τ) := fun φ ↦
    sum_pos (fun τ _ ↦ exp_pos _) univ_nonempty
  refine ⟨⟨hP, fun d ↦ ⟨fixation_pos hm1 d, fixation_le_one hm1 d, fixation_eq hm1 d⟩⟩,
    ⟨?_, ?_⟩, ?_⟩
  · -- An exact potential gives the positive Gibbs weights, which satisfy detailed balance.
    rintro ⟨Φ, hΦ⟩
    have hφ : IsExactPotential (fun i s ↦ -G.payoff i s) (-(-Φ)) := by rwa [neg_neg]
    exact ⟨fun σ ↦ exp (α * ((m : ℝ) - 1) * (-Φ) σ) / ∑ τ, exp (α * ((m : ℝ) - 1) * (-Φ) τ),
      fun σ ↦ div_pos (exp_pos _) (hZ _),
      detailedBalance_gibbs hm1 (hpot (-Φ) hφ) _⟩
  · -- A positive detailed-balance vector gives the exact potential `-log w / (α (m - 1))`.
    rintro ⟨w, hw, hdb⟩
    refine ⟨fun σ ↦ -log (w σ) / (α * ((m : ℝ) - 1)), fun s k a ↦ ?_⟩
    by_cases ha : a = s k
    · subst ha
      simp only [update_eq_self, sub_self]
    have hc := cond_update ha
    have hne : s ≠ update s k a := fun e ↦ hc.1 (congrFun e k)
    have hd := hdb s (update s k a)
    simp only [alphaRankMatrix, of_apply] at hd
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
      ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hne e.symm), add_zero, add_zero,
      rate_of_cond hc, rate_of_cond (cond_symm hc),
      fixation_eq hm1 (G.payoff k (update s k a) - G.payoff k s), neg_sub] at hd
    have hρ := fixation_pos (α := α) hm1 (G.payoff k s - G.payoff k (update s k a))
    have hratio : w (update s k a) =
        w s * exp (α * ((m : ℝ) - 1) * (G.payoff k (update s k a) - G.payoff k s)) := by
      have h2 : (w s * exp (α * ((m : ℝ) - 1) * (G.payoff k (update s k a) - G.payoff k s))) *
          (η * fixation α m (G.payoff k s - G.payoff k (update s k a))) =
          w (update s k a) * (η * fixation α m (G.payoff k s - G.payoff k (update s k a))) := by
        rw [← hd]
        ring
      exact (mul_right_cancel₀ (mul_pos hη hρ).ne' h2).symm
    have hlog : log (w (update s k a)) =
        log (w s) + α * ((m : ℝ) - 1) * (G.payoff k (update s k a) - G.payoff k s) := by
      rw [hratio, log_mul (hw s).ne' (exp_pos _).ne', log_exp]
    change -G.payoff k (update s k a) - -G.payoff k s =
      -log (w (update s k a)) / (α * ((m : ℝ) - 1)) - -log (w s) / (α * ((m : ℝ) - 1))
    rw [hlog, div_sub_div_same, eq_div_iff hβ.ne']
    ring
  · -- For a potential game, the Gibbs law is stationary, and it is the only stationary law.
    intro φ hφ ν
    set g : (∀ i, S i) → ℝ :=
      fun σ ↦ exp (α * ((m : ℝ) - 1) * φ σ) / ∑ τ, exp (α * ((m : ℝ) - 1) * φ τ) with hg
    have hg1 : ∑ σ, g σ = 1 := by
      rw [hg, ← sum_div, div_self (hZ φ).ne']
    have hgstat : g ᵥ* alphaRankMatrix G α m η = g :=
      vecMul_eq_of_detailedBalance hm1 hη hη1 (detailedBalance_gibbs hm1 (hpot φ hφ) _)
    constructor
    · rintro ⟨-, hν1, hνstat⟩
      obtain ⟨r⟩ := hne
      exact MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable hP
        (reachable hm1 hη hη1 r) hνstat hν1 hgstat hg1
    · rintro rfl
      exact ⟨fun σ ↦ div_nonneg (exp_pos _).le (hZ φ).le, hg1, hgstat⟩

end MathlibExt.GameTheory.AlphaRank
