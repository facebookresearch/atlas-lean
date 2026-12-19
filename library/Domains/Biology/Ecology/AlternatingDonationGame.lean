/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# The alternating donation game between memory-one players

Two players repeatedly cooperate (`C`) or defect (`D`), player 1 first and then player 2, who
sees player 1's move. Cooperating costs `c > 0` and gives the co-player `b > c`. A memory-one
strategy `p = (p_CC, p_CD, p_DC, p_DD)` (`IsStrategy p`, entries in `[0, 1]`) cooperates with
probability `p_ij` when the player's own last move was `i` and the co-player's was `j`; entries
are indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`. When player 1 uses `p` and player 2 uses
`q`, the pair of last moves `(a₁, a₂)` is a Markov chain with transition matrix
`alternatingMatrix p q` (`M_A`). For a stationary distribution `v` (`IsStationary`), the
payoffs are `π₁ = v ⬝ᵥ payoffX (b - c) (-c) b 0 = (v_CC + v_DC) b - (v_CC + v_CD) c` and
`π₂ = v ⬝ᵥ payoffY (b - c) (-c) b 0 = (v_CC + v_CD) b - (v_CC + v_DC) c`, the donation game's
stage payoffs `R = b - c`, `S = -c`, `T = b`, `P = 0` averaged over `v`.

## Main definitions

* `alternatingMatrix p q`: the transition matrix `M_A` of the pair of last moves.
* `IsReactive p` (`p_CC = p_DC` and `p_CD = p_DD`), `IsDeterministic p` (every entry `0` or `1`)
  and `withErrors ε p = (1 - ε) p + ε (1 - p)`, the effective strategy under errors.

## Main results

* `withErrors_mem_Ioo`: for `0 < ε < 1` and a real vector `p`, indexed by any type, with every
  entry in `[0, 1]`, every entry of `withErrors ε p` lies in `(0, 1)`.
* `alternatingMatrix_reactive_reduction`: the stationary distribution is unique for fully
  stochastic strategies and for effective strategies with `0 < ε < 1`, but not for Tit-for-Tat
  against itself; every stationary distribution of `M_A(p, q)` is one of `M_A(p̃, q)` for a
  reactive `p̃`; a deterministic reactive strategy does at least as well as any reactive one; a
  best response to `q` is found among ALLD, ALLC, TFT and ATFT, and `q` is a Nash equilibrium if
  and only if no one of these four earns more against it, comparing the payoffs of every
  stationary distribution.

## Implementation notes

The parts of the main result, `existsUnique_isStationary_of_mem_Ioo`,
`exists_reactive_isStationary`, `exists_deterministic_reactive_ge`,
`exists_deterministic_reactive_best_response` and `forall_payoff_le_iff`, are public for the
pages that build on this one.

## References

* P. S. Park, M. A. Nowak and C. Hilbe, "Cooperation in alternating interactions with memory
  constraints", Nature Communications 13 (2022), 737, Model description, "A recipe for
  identifying Nash equilibria for alternating games" and Methods, Eqs. 8–9; Supplementary
  Notes 1–2 (Propositions 1 and 3, Lemma 1, Theorem 1) and Supplementary Note 4.
  https://doi.org/10.1038/s41467-022-28336-2
-/

@[expose] public section

namespace Domains.Biology.Ecology.AlternatingDonationGame

open Matrix Set WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-- **Transition matrix of the alternating donation game.** For real vectors `p` (player 1)
and `q` (player 2), indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD` with the player's own move
first, `alternatingMatrix p q` is the matrix `M_A` on the pairs of last moves `(a₁, a₂)`, player
1's move first, whose row `(i, j)` is
`(p_ij q_jC, p_ij (1 - q_jC), (1 - p_ij) q_jD, (1 - p_ij) (1 - q_jD))`, where `q_jk` is `q` at
own move `j` and player 1's new move `k`:

`M_A = [[p_CC q_CC, p_CC (1-q_CC), (1-p_CC) q_CD, (1-p_CC)(1-q_CD)],`
`       [p_CD q_DC, p_CD (1-q_DC), (1-p_CD) q_DD, (1-p_CD)(1-q_DD)],`
`       [p_DC q_CC, p_DC (1-q_CC), (1-p_DC) q_CD, (1-p_DC)(1-q_CD)],`
`       [p_DD q_DC, p_DD (1-q_DC), (1-p_DD) q_DD, (1-p_DD)(1-q_DD)]]`.

When every entry of `p` and of `q` lies in `[0, 1]`, `M_A` is read as the transition matrix of
the pair of last moves: player 1 cooperates with probability `p_ij` after the pair `(i, j)`, and
player 2, whose own last move was `j`, then cooperates with probability `q_jk` after player 1's
new move `k`.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Methods,
Eq. 8, and Supplementary Note 1, Eq. (5). -/
def alternatingMatrix (p q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0 * q 0, p 0 * (1 - q 0), (1 - p 0) * q 1, (1 - p 0) * (1 - q 1);
     p 1 * q 2, p 1 * (1 - q 2), (1 - p 1) * q 3, (1 - p 1) * (1 - q 3);
     p 2 * q 0, p 2 * (1 - q 0), (1 - p 2) * q 1, (1 - p 2) * (1 - q 1);
     p 3 * q 2, p 3 * (1 - q 2), (1 - p 3) * q 3, (1 - p 3) * (1 - q 3)]

/-- **Reactive strategy in the alternating donation game.** A real vector
`p = (p_CC, p_CD, p_DC, p_DD)`, indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD` with the player's
own move first, is reactive when `p_CC = p_DC` and `p_CD = p_DD`: its entries do not depend on
the player's own last move.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Model
description. -/
def IsReactive (p : Fin 4 → ℝ) : Prop :=
  p 0 = p 2 ∧ p 1 = p 3

/-- **Deterministic strategy in the alternating donation game.** A real vector
`p = (p_CC, p_CD, p_DC, p_DD)` is deterministic when each of its four entries is `0` or `1`.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Model
description. -/
def IsDeterministic (p : Fin 4 → ℝ) : Prop :=
  ∀ i, p i = 0 ∨ p i = 1

/-- **Effective strategy with errors in the alternating donation game.** For a real `ε` and a
real vector `p`, `withErrors ε p` is the vector `p_ε` with entries `(1 - ε) p_i + ε (1 - p_i)`.
When `ε ∈ [0, 1]` and every entry of `p` lies in `[0, 1]`, it is read as the effective strategy
of a player using `p` who flips each intended move with probability `ε`.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Methods. -/
def withErrors {ι : Type*} (ε : ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun i => (1 - ε) * p i + ε * (1 - p i)

/- The row vector `v ᵥ* M_A`, entry by entry. -/
theorem vecMul_alternatingMatrix (p q v : Fin 4 → ℝ) :
    v ᵥ* alternatingMatrix p q =
      ![v 0 * p 0 * q 0 + v 1 * p 1 * q 2 + v 2 * p 2 * q 0 + v 3 * p 3 * q 2,
        v 0 * p 0 * (1 - q 0) + v 1 * p 1 * (1 - q 2) + v 2 * p 2 * (1 - q 0) +
          v 3 * p 3 * (1 - q 2),
        v 0 * (1 - p 0) * q 1 + v 1 * (1 - p 1) * q 3 + v 2 * (1 - p 2) * q 1 +
          v 3 * (1 - p 3) * q 3,
        v 0 * (1 - p 0) * (1 - q 1) + v 1 * (1 - p 1) * (1 - q 3) +
          v 2 * (1 - p 2) * (1 - q 1) + v 3 * (1 - p 3) * (1 - q 3)] := by
  ext j
  fin_cases j <;> simp [alternatingMatrix, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/- Player 1's payoff `v ⬝ᵥ (b - c, -c, b, 0)` is `(v_CC + v_DC) b - (v_CC + v_CD) c`. -/
theorem dotProduct_payoffX_donation (b c : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ payoffX (b - c) (-c) b 0 = (v 0 + v 2) * b - (v 0 + v 1) * c := by
  simp [payoffX, dotProduct, Fin.sum_univ_four]
  ring

/- Player 2's payoff `v ⬝ᵥ (b - c, b, -c, 0)` is `(v_CC + v_CD) b - (v_CC + v_DC) c`. -/
theorem dotProduct_payoffY_donation (b c : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ payoffY (b - c) (-c) b 0 = (v 0 + v 1) * b - (v 0 + v 2) * c := by
  simp [payoffY, dotProduct, Fin.sum_univ_four]
  ring

/- The four stationarity equations `v = v M_A`, column by column. -/
private theorem stationary_eqs {p q v : Fin 4 → ℝ} (hv : v ᵥ* alternatingMatrix p q = v) :
    v 0 * p 0 * q 0 + v 1 * p 1 * q 2 + v 2 * p 2 * q 0 + v 3 * p 3 * q 2 = v 0 ∧
    v 0 * p 0 * (1 - q 0) + v 1 * p 1 * (1 - q 2) + v 2 * p 2 * (1 - q 0) +
      v 3 * p 3 * (1 - q 2) = v 1 ∧
    v 0 * (1 - p 0) * q 1 + v 1 * (1 - p 1) * q 3 + v 2 * (1 - p 2) * q 1 +
      v 3 * (1 - p 3) * q 3 = v 2 ∧
    v 0 * (1 - p 0) * (1 - q 1) + v 1 * (1 - p 1) * (1 - q 3) +
      v 2 * (1 - p 2) * (1 - q 1) + v 3 * (1 - p 3) * (1 - q 3) = v 3 := by
  rw [vecMul_alternatingMatrix] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congrFun hv 0
  · simpa using congrFun hv 1
  · simpa using congrFun hv 2
  · simpa using congrFun hv 3

/- Conversely, the four equations give `v ᵥ* M_A = v`. -/
private theorem vecMul_eq_of_eqs {p q v : Fin 4 → ℝ}
    (h0 : v 0 * p 0 * q 0 + v 1 * p 1 * q 2 + v 2 * p 2 * q 0 + v 3 * p 3 * q 2 = v 0)
    (h1 : v 0 * p 0 * (1 - q 0) + v 1 * p 1 * (1 - q 2) + v 2 * p 2 * (1 - q 0) +
      v 3 * p 3 * (1 - q 2) = v 1)
    (h2 : v 0 * (1 - p 0) * q 1 + v 1 * (1 - p 1) * q 3 + v 2 * (1 - p 2) * q 1 +
      v 3 * (1 - p 3) * q 3 = v 2)
    (h3 : v 0 * (1 - p 0) * (1 - q 1) + v 1 * (1 - p 1) * (1 - q 3) +
      v 2 * (1 - p 2) * (1 - q 1) + v 3 * (1 - p 3) * (1 - q 3) = v 3) :
    v ᵥ* alternatingMatrix p q = v := by
  rw [vecMul_alternatingMatrix]
  ext j
  fin_cases j
  exacts [h0, h1, h2, h3]

/- **The alternating transition matrix is stochastic.** If every entry of `p` and of `q`
lies in `[0, 1]`, then `alternatingMatrix p q` has nonnegative entries and each of its rows sums
to `1`. -/
theorem alternatingMatrix_mem_rowStochastic {p q : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) : alternatingMatrix p q ∈ rowStochastic ℝ (Fin 4) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · have hp' : ∀ k, 0 ≤ p k ∧ 0 ≤ 1 - p k := fun k => ⟨(hp k).1, sub_nonneg.2 (hp k).2⟩
    have hq' : ∀ k, 0 ≤ q k ∧ 0 ≤ 1 - q k := fun k => ⟨(hq k).1, sub_nonneg.2 (hq k).2⟩
    fin_cases i <;> fin_cases j <;>
      simp only [alternatingMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_two, cons_val_three, empty_val', cons_val_fin_one, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
        | exact mul_nonneg (hp' _).1 (hq' _).1
        | exact mul_nonneg (hp' _).1 (hq' _).2
        | exact mul_nonneg (hp' _).2 (hq' _).1
        | exact mul_nonneg (hp' _).2 (hq' _).2
  · fin_cases i <;> simp [alternatingMatrix, Fin.sum_univ_four] <;> ring

/- With fully stochastic strategies every entry of `M_A` is positive. -/
private theorem alternatingMatrix_pos {p q : Fin 4 → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (i j : Fin 4) : 0 < alternatingMatrix p q i j := by
  have hp' : ∀ k, 0 < p k ∧ 0 < 1 - p k := fun k => ⟨(hp k).1, sub_pos.2 (hp k).2⟩
  have hq' : ∀ k, 0 < q k ∧ 0 < 1 - q k := fun k => ⟨(hq k).1, sub_pos.2 (hq k).2⟩
  fin_cases i <;> fin_cases j <;>
    simp only [alternatingMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_two, cons_val_three, empty_val', cons_val_fin_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
      | exact mul_pos (hp' _).1 (hq' _).1
      | exact mul_pos (hp' _).1 (hq' _).2
      | exact mul_pos (hp' _).2 (hq' _).1
      | exact mul_pos (hp' _).2 (hq' _).2

/- **Unique stationary distribution of the alternating game for fully stochastic players.** If
every entry of `p` and of `q` lies in `(0, 1)`, then `alternatingMatrix p q` has exactly one
stationary distribution (a probability vector `v` with `v ᵥ* M_A = v`). Existence is
`exists_stationary`; uniqueness is `stationary_unique`, since every entry of the matrix is
positive.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, Methods,
"Calculation of payoffs". -/
theorem existsUnique_isStationary_of_mem_Ioo {p q : Fin 4 → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) :
    ∃! v, IsStationary (alternatingMatrix p q) v := by
  have hS := alternatingMatrix_mem_rowStochastic (fun i => Ioo_subset_Icc_self (hp i))
    (fun i => Ioo_subset_Icc_self (hq i))
  have hpos := alternatingMatrix_pos hp hq
  have hprim : (alternatingMatrix p q).IsPrimitive :=
    ⟨fun i j => (hpos i j).le, 1, one_pos, by simpa using hpos⟩
  obtain ⟨v, hv0, hv1, hvP⟩ := exists_stationary hS
  refine ⟨v, ⟨hvP, hv0, hv1⟩, fun u hu => ?_⟩
  exact (stationary_unique hS hprim hv0 hv1 hvP hu.2.2 hu.1).symm

/-- **Effective memory-one strategies with errors are fully stochastic.** Let `0 < ε < 1` and let
`p` be a real vector, indexed by any type `ι`, with every entry in `[0, 1]`. Then every entry
`(1 - ε) p_i + ε (1 - p_i)` of `withErrors ε p` lies in the open interval `(0, 1)`.

Source: derived here, as `(1 - ε) p_i + ε (1 - p_i)` and `1 - ((1 - ε) p_i + ε (1 - p_i))` are
at least `min ε (1 - ε) > 0`. P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13
(2022), 737, Methods, and M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature
Communications 14 (2023), 4153, Results, play strategies with errors this way. -/
theorem withErrors_mem_Ioo {ι : Type*} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (i : ι) : withErrors ε p i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hp i
  simp only [withErrors, mem_Ioo]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hε₁.le) h0,
    mul_nonneg hε₀.le (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hε₁.le) (sub_nonneg.2 h1),
    mul_nonneg hε₀.le h0]


/-! ### Reactive marginalization -/

/- The weighted average `p̃_C` of `p_CC` and `p_DC`, with weights `v_CC` and `v_DC`, or `p_CC`
when both weights vanish. -/
private noncomputable def margC (p v : Fin 4 → ℝ) : ℝ :=
  if v 0 + v 2 = 0 then p 0 else (v 0 * p 0 + v 2 * p 2) / (v 0 + v 2)

/- The weighted average `p̃_D` of `p_CD` and `p_DD`, with weights `v_CD` and `v_DD`, or `p_CD`
when both weights vanish. -/
private noncomputable def margD (p v : Fin 4 → ℝ) : ℝ :=
  if v 1 + v 3 = 0 then p 1 else (v 1 * p 1 + v 3 * p 3) / (v 1 + v 3)

/- For nonnegative weights, `(a + b) m = a x + b y` for the weighted average `m` of `x` and `y`
(and for `m = x` when `a + b = 0`). -/
private theorem mul_weightedAvg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (if a + b = 0 then x else (a * x + b * y) / (a + b)) = a * x + b * y := by
  split_ifs with h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · field_simp

/- A weighted average of two numbers of an interval `I ⊆ ℝ` that is order-connected lies in
`I`; we use it for `[0, 1]` and `(0, 1)`. -/
private theorem weightedAvg_mem {a b x y : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : x ∈ I) (hy : y ∈ I) :
    (if a + b = 0 then x else (a * x + b * y) / (a + b)) ∈ I := by
  split_ifs with h
  · exact hx
  · have hab : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    convert convex_iff_div.1 (hI.convex (𝕜 := ℝ)) hx hy ha hb hab using 1
    simp only [smul_eq_mul]
    field_simp

/- **Reactive marginalization** (Park, Nowak and Hilbe 2022, Supplementary Note 2,
Proposition 1). If `v` is a stationary distribution of `M_A(p, q)`, it is one of `M_A(p̃, q)`
for the reactive strategy `p̃ = (p̃_C, p̃_D, p̃_C, p̃_D)` whose entries are the `v`-weighted
averages of `p_CC, p_DC` and of `p_CD, p_DD`. The proof is the source's: the right-hand sides
of `v = v M_A` depend on `p` only through `v_CC p_CC + v_DC p_DC` and `v_CD p_CD + v_DD p_DD`. -/
theorem exists_reactive_isStationary {p q v : Fin 4 → ℝ} (hp : IsStrategy p)
    (hv : IsStationary (alternatingMatrix p q) v) :
    ∃ p', IsStrategy p' ∧ IsReactive p' ∧ IsStationary (alternatingMatrix p' q) v ∧
      ((∀ i, p i ∈ Ioo (0 : ℝ) 1) → ∀ i, p' i ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨hvM, hv0, hv1⟩ := hv
  obtain ⟨h0, h1, h2, h3⟩ := stationary_eqs hvM
  set pC := margC p v with hpC
  set pD := margD p v with hpD
  have hC : (v 0 + v 2) * pC = v 0 * p 0 + v 2 * p 2 := mul_weightedAvg (hv0 0) (hv0 2)
  have hD : (v 1 + v 3) * pD = v 1 * p 1 + v 3 * p 3 := mul_weightedAvg (hv0 1) (hv0 3)
  have hmem : ∀ I : Set ℝ, I.OrdConnected → (∀ i, p i ∈ I) → ∀ i, ![pC, pD, pC, pD] i ∈ I := by
    intro I hI hpI i
    have hCI : pC ∈ I := weightedAvg_mem hI (hv0 0) (hv0 2) (hpI 0) (hpI 2)
    have hDI : pD ∈ I := weightedAvg_mem hI (hv0 1) (hv0 3) (hpI 1) (hpI 3)
    fin_cases i
    exacts [hCI, hDI, hCI, hDI]
  refine ⟨![pC, pD, pC, pD], hmem _ ordConnected_Icc hp, ⟨rfl, rfl⟩, ⟨?_, hv0, hv1⟩,
    hmem _ ordConnected_Ioo⟩
  have e0 : (![pC, pD, pC, pD] : Fin 4 → ℝ) 0 = pC := rfl
  have e1 : (![pC, pD, pC, pD] : Fin 4 → ℝ) 1 = pD := rfl
  have e2 : (![pC, pD, pC, pD] : Fin 4 → ℝ) 2 = pC := rfl
  have e3 : (![pC, pD, pC, pD] : Fin 4 → ℝ) 3 = pD := rfl
  apply vecMul_eq_of_eqs <;> simp only [e0, e1, e2, e3]
  · linear_combination h0 + q 0 * hC + q 2 * hD
  · linear_combination h1 + (1 - q 0) * hC + (1 - q 2) * hD
  · linear_combination h2 - q 1 * hC - q 3 * hD
  · linear_combination h3 - (1 - q 1) * hC - (1 - q 3) * hD


/-! ### Reactive players -/

/- Against a reactive player 1 who cooperates with probability `x` after `C` and `y` after `D`,
`leaveC q x` is the probability that player 2 follows its own `C` by `D`, and `leaveD q y` the
probability that it follows its own `D` by `C`. -/
private def leaveC (q : Fin 4 → ℝ) (x : ℝ) : ℝ := x * (1 - q 0) + (1 - x) * (1 - q 1)

private def leaveD (q : Fin 4 → ℝ) (y : ℝ) : ℝ := y * q 2 + (1 - y) * q 3

private theorem leaveC_nonneg {q : Fin 4 → ℝ} (hq : IsStrategy q) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ leaveC q x := by
  unfold leaveC
  have := hq 0; have := hq 1
  exact add_nonneg (mul_nonneg hx.1 (by linarith [(hq 0).2]))
    (mul_nonneg (by linarith [hx.2]) (by linarith [(hq 1).2]))

private theorem leaveD_nonneg {q : Fin 4 → ℝ} (hq : IsStrategy q) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ leaveD q y := by
  unfold leaveD
  exact add_nonneg (mul_nonneg hy.1 (hq 2).1) (mul_nonneg (by linarith [hy.2]) (hq 3).1)

private theorem reactive_apply (x y : ℝ) :
    (![x, y, x, y] : Fin 4 → ℝ) 0 = x ∧ (![x, y, x, y] : Fin 4 → ℝ) 1 = y ∧
      (![x, y, x, y] : Fin 4 → ℝ) 2 = x ∧ (![x, y, x, y] : Fin 4 → ℝ) 3 = y :=
  ⟨rfl, rfl, rfl, rfl⟩

/- The stationarity equations for a reactive player 1. -/
private theorem reactive_eqs {x y : ℝ} {q v : Fin 4 → ℝ}
    (hv : v ᵥ* alternatingMatrix ![x, y, x, y] q = v) :
    v 0 * x * q 0 + v 1 * y * q 2 + v 2 * x * q 0 + v 3 * y * q 2 = v 0 ∧
    v 0 * x * (1 - q 0) + v 1 * y * (1 - q 2) + v 2 * x * (1 - q 0) + v 3 * y * (1 - q 2) = v 1 ∧
    v 0 * (1 - x) * q 1 + v 1 * (1 - y) * q 3 + v 2 * (1 - x) * q 1 + v 3 * (1 - y) * q 3 = v 2 ∧
    v 0 * (1 - x) * (1 - q 1) + v 1 * (1 - y) * (1 - q 3) + v 2 * (1 - x) * (1 - q 1) +
      v 3 * (1 - y) * (1 - q 3) = v 3 := by
  obtain ⟨e0, e1, e2, e3⟩ := reactive_apply x y
  have h := stationary_eqs hv
  simpa only [e0, e1, e2, e3] using h

/- Balance of player 2's moves, and player 1's cooperation rate, in a stationary vector of a
reactive player 1. -/
private theorem reactive_balance {x y : ℝ} {q v : Fin 4 → ℝ}
    (hv : v ᵥ* alternatingMatrix ![x, y, x, y] q = v) :
    (v 0 + v 2) * leaveC q x = (v 1 + v 3) * leaveD q y ∧
      v 0 + v 1 = x * (v 0 + v 2) + y * (v 1 + v 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := reactive_eqs hv
  unfold leaveC leaveD
  constructor
  · linear_combination -(h0 + h2)
  · linear_combination -(h0 + h1)

/- Player 1's payoff against `q` with a reactive strategy, as a ratio (Park, Nowak and Hilbe
2022, Supplementary Note 2, Lemma 1, Eq. (14)), here multiplied out. -/
private theorem reactive_payoff {b c x y : ℝ} {q v : Fin 4 → ℝ}
    (hv : v ᵥ* alternatingMatrix ![x, y, x, y] q = v) (hs : ∑ i, v i = 1) :
    (leaveC q x + leaveD q y) * (v ⬝ᵥ payoffX (b - c) (-c) b 0) =
      b * leaveD q y - c * (x * leaveD q y + y * leaveC q x) := by
  obtain ⟨hbal, hcoop⟩ := reactive_balance hv
  rw [Fin.sum_univ_four] at hs
  rw [dotProduct_payoffX_donation]
  linear_combination (b - c * x + c * y) * hbal +
    (b * leaveD q y - c * x * leaveD q y - c * y * leaveC q x) * hs -
    (leaveC q x + leaveD q y) * c * hcoop

/- When `leaveC q x + leaveD q y ≠ 0`, a reactive player 1 has at most one stationary
distribution against `q`. -/
private theorem reactive_stationary_eq {x y : ℝ} {q v w : Fin 4 → ℝ}
    (hv : v ᵥ* alternatingMatrix ![x, y, x, y] q = v) (hvs : ∑ i, v i = 1)
    (hw : w ᵥ* alternatingMatrix ![x, y, x, y] q = w) (hws : ∑ i, w i = 1)
    (hD : leaveC q x + leaveD q y ≠ 0) : v = w := by
  rw [Fin.sum_univ_four] at hvs hws
  obtain ⟨hbv, -⟩ := reactive_balance hv
  obtain ⟨hbw, -⟩ := reactive_balance hw
  have hmv : (v 0 + v 2) * (leaveC q x + leaveD q y) = leaveD q y := by
    linear_combination hbv + leaveD q y * hvs
  have hmw : (w 0 + w 2) * (leaveC q x + leaveD q y) = leaveD q y := by
    linear_combination hbw + leaveD q y * hws
  have hm : v 0 + v 2 = w 0 + w 2 := mul_right_cancel₀ hD (hmv.trans hmw.symm)
  obtain ⟨h0, h1, h2, h3⟩ := reactive_eqs hv
  obtain ⟨k0, k1, k2, k3⟩ := reactive_eqs hw
  have g0 : v 0 = w 0 := by
    linear_combination -h0 + k0 + (x * q 0 - y * q 2) * hm + y * q 2 * (hvs - hws)
  have g1 : v 1 = w 1 := by
    linear_combination -h1 + k1 + (x * (1 - q 0) - y * (1 - q 2)) * hm +
      y * (1 - q 2) * (hvs - hws)
  have g2 : v 2 = w 2 := by
    linear_combination -h2 + k2 + ((1 - x) * q 1 - (1 - y) * q 3) * hm +
      (1 - y) * q 3 * (hvs - hws)
  have g3 : v 3 = w 3 := by
    linear_combination -h3 + k3 + ((1 - x) * (1 - q 1) - (1 - y) * (1 - q 3)) * hm +
      (1 - y) * (1 - q 3) * (hvs - hws)
  funext j
  fin_cases j
  exacts [g0, g1, g2, g3]

/- The distribution of the next pair when player 2's last move is `C` with weight `mC` and `D`
with weight `mD`, against a reactive player 1. -/
private def reactiveDist (q : Fin 4 → ℝ) (x y mC mD : ℝ) : Fin 4 → ℝ :=
  ![mC * x * q 0 + mD * y * q 2, mC * x * (1 - q 0) + mD * y * (1 - q 2),
    mC * (1 - x) * q 1 + mD * (1 - y) * q 3, mC * (1 - x) * (1 - q 1) + mD * (1 - y) * (1 - q 3)]

private theorem reactiveDist_apply (q : Fin 4 → ℝ) (x y mC mD : ℝ) :
    reactiveDist q x y mC mD 0 = mC * x * q 0 + mD * y * q 2 ∧
    reactiveDist q x y mC mD 1 = mC * x * (1 - q 0) + mD * y * (1 - q 2) ∧
    reactiveDist q x y mC mD 2 = mC * (1 - x) * q 1 + mD * (1 - y) * q 3 ∧
    reactiveDist q x y mC mD 3 = mC * (1 - x) * (1 - q 1) + mD * (1 - y) * (1 - q 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem reactiveDist_isStationary {q : Fin 4 → ℝ} (hq : IsStrategy q) {x y mC mD : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ mC) (hD : 0 ≤ mD)
    (hs : mC + mD = 1) (hbal : mC * leaveC q x = mD * leaveD q y) :
    IsStationary (alternatingMatrix ![x, y, x, y] q) (reactiveDist q x y mC mD) := by
  obtain ⟨e0, e1, e2, e3⟩ := reactive_apply x y
  obtain ⟨r0, r1, r2, r3⟩ := reactiveDist_apply q x y mC mD
  unfold leaveC leaveD at hbal
  have hq' : ∀ k, 0 ≤ q k ∧ 0 ≤ 1 - q k := fun k => ⟨(hq k).1, sub_nonneg.2 (hq k).2⟩
  have hx' : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hy' : 0 ≤ 1 - y := sub_nonneg.2 hy.2
  refine ⟨?_, fun i => ?_, ?_⟩
  · apply vecMul_eq_of_eqs <;> simp only [e0, e1, e2, e3, r0, r1, r2, r3]
    · linear_combination (y * q 2 - x * q 0) * hbal
    · linear_combination (y * (1 - q 2) - x * (1 - q 0)) * hbal
    · linear_combination ((1 - y) * q 3 - (1 - x) * q 1) * hbal
    · linear_combination ((1 - y) * (1 - q 3) - (1 - x) * (1 - q 1)) * hbal
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, r3] <;>
      first
        | exact add_nonneg (mul_nonneg (mul_nonneg hC hx.1) (hq' _).1)
            (mul_nonneg (mul_nonneg hD hy.1) (hq' _).1)
        | exact add_nonneg (mul_nonneg (mul_nonneg hC hx.1) (hq' _).2)
            (mul_nonneg (mul_nonneg hD hy.1) (hq' _).2)
        | exact add_nonneg (mul_nonneg (mul_nonneg hC hx') (hq' _).1)
            (mul_nonneg (mul_nonneg hD hy') (hq' _).1)
        | exact add_nonneg (mul_nonneg (mul_nonneg hC hx') (hq' _).2)
            (mul_nonneg (mul_nonneg hD hy') (hq' _).2)
  · rw [Fin.sum_univ_four, r0, r1, r2, r3]
    linear_combination hs


/- A reactive player 1 has a unique stationary distribution against `q` exactly when
`leaveC q x + leaveD q y > 0`; otherwise both of player 2's moves are absorbing. -/
private theorem existsUnique_reactive_iff {x y : ℝ} {q : Fin 4 → ℝ} (hq : IsStrategy q)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (∃! u, IsStationary (alternatingMatrix ![x, y, x, y] q) u) ↔
      0 < leaveC q x + leaveD q y := by
  have hC := leaveC_nonneg hq hx
  have hD := leaveD_nonneg hq hy
  constructor
  · intro h
    by_contra hle
    have hC0 : leaveC q x = 0 := by linarith
    have hD0 : leaveD q y = 0 := by linarith
    have h1 := reactiveDist_isStationary hq hx hy zero_le_one le_rfl (add_zero 1)
      (by rw [hC0, hD0]; ring)
    have h2 := reactiveDist_isStationary hq hx hy le_rfl zero_le_one (zero_add 1)
      (by rw [hC0, hD0]; ring)
    have heq := h.unique h1 h2
    have e := congrArg (fun u => u 0 + u 2) heq
    obtain ⟨r0, -, r2, -⟩ := reactiveDist_apply q x y 1 0
    obtain ⟨s0, -, s2, -⟩ := reactiveDist_apply q x y 0 1
    simp only [r0, r2, s0, s2] at e
    unfold leaveC at hC0
    unfold leaveD at hD0
    linarith
  · intro hpos
    set L := leaveC q x + leaveD q y
    refine ⟨reactiveDist q x y (leaveD q y / L) (leaveC q x / L),
      reactiveDist_isStationary hq hx hy (div_nonneg hD hpos.le) (div_nonneg hC hpos.le)
        (by field_simp; ring) (by field_simp), fun u hu => ?_⟩
    have hw := reactiveDist_isStationary hq hx hy (div_nonneg hD hpos.le)
      (div_nonneg hC hpos.le) (by field_simp; ring) (by field_simp)
    exact reactive_stationary_eq hu.1 hu.2.2 hw.1 hw.2.2 hpos.ne'

/-! ### Deterministic reactive strategies suffice -/

/- If `d₀, d₁ ≥ 0` and `(1 - x) d₀ + x d₁ > 0` for some `x ∈ [0, 1]`, and `n_e = 0` whenever
`d_e = 0`, then `((1 - x) n₀ + x n₁) / ((1 - x) d₀ + x d₁)` is at most `n_e / d_e` for an
endpoint `e` with `d_e > 0`: the ratio is a weighted average of the two endpoint ratios. -/
private theorem exists_endpoint_ratio_ge {n₀ n₁ d₀ d₁ x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd : 0 < (1 - x) * d₀ + x * d₁)
    (hn₀ : d₀ = 0 → n₀ = 0) (hn₁ : d₁ = 0 → n₁ = 0) :
    (0 < d₀ ∧ ((1 - x) * n₀ + x * n₁) / ((1 - x) * d₀ + x * d₁) ≤ n₀ / d₀) ∨
      (0 < d₁ ∧ ((1 - x) * n₀ + x * n₁) / ((1 - x) * d₀ + x * d₁) ≤ n₁ / d₁) := by
  rcases hd₀.eq_or_lt with h0 | h0
  · subst h0
    have hn := hn₀ rfl
    subst hn
    have hxd : 0 < x * d₁ := by simpa using hd
    have hx : 0 < x := pos_of_mul_pos_left hxd hd₁
    have hd1 : 0 < d₁ := pos_of_mul_pos_right hxd hx₀
    right
    refine ⟨hd1, le_of_eq ?_⟩
    field_simp
    ring
  rcases hd₁.eq_or_lt with h1 | h1
  · subst h1
    have hn := hn₁ rfl
    subst hn
    have hxd : 0 < (1 - x) * d₀ := by simpa using hd
    have hx : 0 < 1 - x := pos_of_mul_pos_left hxd hd₀
    left
    refine ⟨h0, le_of_eq ?_⟩
    field_simp
    ring
  rcases le_total (n₁ / d₁) (n₀ / d₀) with hr | hr
  · left
    refine ⟨h0, ?_⟩
    rw [div_le_div_iff₀ hd h0]
    rw [div_le_div_iff₀ h1 h0] at hr
    nlinarith [mul_le_mul_of_nonneg_left hr hx₀]
  · right
    refine ⟨h1, ?_⟩
    rw [div_le_div_iff₀ hd h1]
    rw [div_le_div_iff₀ h0 h1] at hr
    nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hx₁)]

/- Player 1's payoff against `q` with the reactive strategy `(x, y)` is
`numer q b c x y / (leaveC q x + leaveD q y)` (Park, Nowak and Hilbe 2022, Supplementary Note 2,
Lemma 1). -/
private def numer (q : Fin 4 → ℝ) (b c x y : ℝ) : ℝ :=
  b * leaveD q y - c * (x * leaveD q y + y * leaveC q x)

/- **Vertex lemma.** Over the reactive strategies `(x, y) ∈ [0, 1]²` at which
`leaveC q x + leaveD q y > 0`, the ratio `numer / (leaveC + leaveD)` is at most its value at a
vertex where the denominator is positive (the monotonicity of Lemma 1 and the proof of
Proposition 3 in Park, Nowak and Hilbe 2022, Supplementary Note 4). -/
private theorem exists_vertex_ge {b c x y : ℝ} {q : Fin 4 → ℝ} (hq : IsStrategy q)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hpos : 0 < leaveC q x + leaveD q y) :
    ∃ x' y', (x' = 0 ∨ x' = 1) ∧ (y' = 0 ∨ y' = 1) ∧ 0 < leaveC q x' + leaveD q y' ∧
      numer q b c x y / (leaveC q x + leaveD q y) ≤
        numer q b c x' y' / (leaveC q x' + leaveD q y') := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- If the denominator vanishes at `(e, f)`, so does the numerator.
  have hzero : ∀ e f, e ∈ Icc (0 : ℝ) 1 → f ∈ Icc (0 : ℝ) 1 →
      leaveC q e + leaveD q f = 0 → numer q b c e f = 0 := by
    intro e f he hf h
    have hC := leaveC_nonneg hq he
    have hD := leaveD_nonneg hq hf
    have hC0 : leaveC q e = 0 := by linarith
    have hD0 : leaveD q f = 0 := by linarith
    simp [numer, hC0, hD0]
  -- First move `x` to an endpoint.
  have affx : ∀ z, leaveC q z = (1 - z) * leaveC q 0 + z * leaveC q 1 := by
    intro z; simp only [leaveC]; ring
  have affy : ∀ z, leaveD q z = (1 - z) * leaveD q 0 + z * leaveD q 1 := by
    intro z; simp only [leaveD]; ring
  have hnx : numer q b c x y = (1 - x) * numer q b c 0 y + x * numer q b c 1 y := by
    simp only [numer]; rw [affx x]; ring
  have hdx : leaveC q x + leaveD q y =
      (1 - x) * (leaveC q 0 + leaveD q y) + x * (leaveC q 1 + leaveD q y) := by
    rw [affx x]; ring
  have step₁ := exists_endpoint_ratio_ge (n₀ := numer q b c 0 y) (n₁ := numer q b c 1 y)
    hx.1 hx.2 (add_nonneg (leaveC_nonneg hq h01) (leaveD_nonneg hq hy))
    (add_nonneg (leaveC_nonneg hq h11) (leaveD_nonneg hq hy)) (hdx ▸ hpos)
    (hzero 0 y h01 hy) (hzero 1 y h11 hy)
  rw [← hnx, ← hdx] at step₁
  obtain ⟨x', hx', hx'01, hpos', hle₁⟩ : ∃ x', (x' = 0 ∨ x' = 1) ∧ x' ∈ Icc (0 : ℝ) 1 ∧
      0 < leaveC q x' + leaveD q y ∧
      numer q b c x y / (leaveC q x + leaveD q y) ≤
        numer q b c x' y / (leaveC q x' + leaveD q y) := by
    rcases step₁ with ⟨hp, hl⟩ | ⟨hp, hl⟩
    · exact ⟨0, Or.inl rfl, h01, hp, hl⟩
    · exact ⟨1, Or.inr rfl, h11, hp, hl⟩
  -- Then move `y` to an endpoint.
  have hny : numer q b c x' y = (1 - y) * numer q b c x' 0 + y * numer q b c x' 1 := by
    simp only [numer]; rw [affy y]; ring
  have hdy : leaveC q x' + leaveD q y =
      (1 - y) * (leaveC q x' + leaveD q 0) + y * (leaveC q x' + leaveD q 1) := by
    rw [affy y]; ring
  have step₂ := exists_endpoint_ratio_ge (n₀ := numer q b c x' 0) (n₁ := numer q b c x' 1)
    hy.1 hy.2 (add_nonneg (leaveC_nonneg hq hx'01) (leaveD_nonneg hq h01))
    (add_nonneg (leaveC_nonneg hq hx'01) (leaveD_nonneg hq h11)) (hdy ▸ hpos')
    (hzero x' 0 hx'01 h01) (hzero x' 1 hx'01 h11)
  rw [← hny, ← hdy] at step₂
  rcases step₂ with ⟨hp, hl⟩ | ⟨hp, hl⟩
  · exact ⟨x', 0, hx', Or.inl rfl, hp, hle₁.trans hl⟩
  · exact ⟨x', 1, hx', Or.inr rfl, hp, hle₁.trans hl⟩

/- A reactive strategy is `(p_CC, p_CD, p_CC, p_CD)`. -/
private theorem eq_reactive {p : Fin 4 → ℝ} (hp : IsReactive p) :
    p = ![p 0, p 1, p 0, p 1] := by
  funext i
  fin_cases i <;> simp [hp.1, hp.2]

/- **A deterministic reactive strategy does at least as well in the alternating game.** Let
`0 ≤ c`, let `q` be a memory-one strategy and `p` a reactive one (`p_CC = p_DC`,
`p_CD = p_DD`), both with entries in `[0, 1]`, and let `v` be a stationary distribution of
`alternatingMatrix p q`. Then there are a reactive strategy `d` with every entry `0` or `1` and a
stationary distribution `v'` of `alternatingMatrix d q` with
`v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0`, that is, player 1's payoff
`(v_CC + v_DC) b - (v_CC + v_CD) c` does not decrease; if `alternatingMatrix p q` has exactly
one stationary distribution, `d` can be taken with `alternatingMatrix d q` having exactly one.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737,
Supplementary Note 2, Lemma 1 and Proposition 3 (stated there for well-defined payoffs, without
the clause on a unique stationary distribution, which is derived here); the argument here
replaces the derivative in Lemma 1 by a weighted average of endpoint ratios, and treats
separately the case of several stationary distributions. -/
theorem exists_deterministic_reactive_ge {b c : ℝ} (hc : 0 ≤ c) {p q v : Fin 4 → ℝ}
    (hp : IsStrategy p) (hpr : IsReactive p) (hq : IsStrategy q)
    (hv : IsStationary (alternatingMatrix p q) v) :
    ∃ d, IsReactive d ∧ IsDeterministic d ∧ ∃ v', IsStationary (alternatingMatrix d q) v' ∧
      v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0 ∧
      ((∃! u, IsStationary (alternatingMatrix p q) u) →
        ∃! u, IsStationary (alternatingMatrix d q) u) := by
  have hx : p 0 ∈ Icc (0 : ℝ) 1 := hp 0
  have hy : p 1 ∈ Icc (0 : ℝ) 1 := hp 1
  have hpe := eq_reactive hpr
  generalize p 0 = x at hx hpe
  generalize p 1 = y at hy hpe
  subst hpe
  have hdet : ∀ x' y' : ℝ, (x' = 0 ∨ x' = 1) → (y' = 0 ∨ y' = 1) →
      IsReactive ![x', y', x', y'] ∧ IsDeterministic ![x', y', x', y'] := by
    intro x' y' hx' hy'
    refine ⟨⟨rfl, rfl⟩, fun i => ?_⟩
    fin_cases i
    exacts [hx', hy', hx', hy']
  have hvert : ∀ z : ℝ, (z = 0 ∨ z = 1) → z ∈ Icc (0 : ℝ) 1 := by
    rintro z (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨hvM, hv0, hv1⟩ := hv
  have hsum := hv1
  rw [Fin.sum_univ_four] at hsum
  by_cases hpos : 0 < leaveC q x + leaveD q y
  · obtain ⟨x', y', hx', hy', hpos', hle⟩ := exists_vertex_ge (b := b) (c := c) hq hx hy hpos
    obtain ⟨hr, hd⟩ := hdet x' y' hx' hy'
    have huniq' := (existsUnique_reactive_iff hq (hvert x' hx') (hvert y' hy')).2 hpos'
    obtain ⟨v', hv'⟩ := huniq'.exists
    refine ⟨_, hr, hd, v', hv', ?_, fun _ => huniq'⟩
    have e₁ := reactive_payoff (b := b) (c := c) hvM hv1
    have e₂ := reactive_payoff (b := b) (c := c) hv'.1 hv'.2.2
    have h₁ : v ⬝ᵥ payoffX (b - c) (-c) b 0 = numer q b c x y / (leaveC q x + leaveD q y) :=
      eq_div_of_mul_eq hpos.ne' (by rw [mul_comm]; exact e₁)
    have h₂ : v' ⬝ᵥ payoffX (b - c) (-c) b 0 =
        numer q b c x' y' / (leaveC q x' + leaveD q y') :=
      eq_div_of_mul_eq hpos'.ne' (by rw [mul_comm]; exact e₂)
    rw [h₁, h₂]
    exact hle
  · have hC := leaveC_nonneg hq hx
    have hD := leaveD_nonneg hq hy
    have hC0 : leaveC q x = 0 := by linarith
    have hD0 : leaveD q y = 0 := by linarith
    set x' : ℝ := if x = 1 then 1 else 0 with hx'def
    set y' : ℝ := if y = 1 then 1 else 0 with hy'def
    have hx' : x' = 0 ∨ x' = 1 := by rw [hx'def]; split_ifs <;> simp
    have hy' : y' = 0 ∨ y' = 1 := by rw [hy'def]; split_ifs <;> simp
    have hxle : x' ≤ x := by rw [hx'def]; split_ifs with h <;> linarith [hx.1]
    have hyle : y' ≤ y := by rw [hy'def]; split_ifs with h <;> linarith [hy.1]
    have hC0' : leaveC q x' = 0 := by
      rw [hx'def]
      split_ifs with h
      · rw [← h]; exact hC0
      · have hlt : x < 1 := lt_of_le_of_ne hx.2 h
        unfold leaveC at hC0 ⊢
        have h1 : 0 ≤ x * (1 - q 0) := mul_nonneg hx.1 (sub_nonneg.2 (hq 0).2)
        have h2 : 0 ≤ (1 - x) * (1 - q 1) := mul_nonneg (by linarith) (sub_nonneg.2 (hq 1).2)
        have h3 : (1 - x) * (1 - q 1) = 0 := by linarith
        have h4 : 1 - q 1 = 0 := by
          rcases mul_eq_zero.1 h3 with h5 | h5
          · linarith
          · exact h5
        simp [h4]
    have hD0' : leaveD q y' = 0 := by
      rw [hy'def]
      split_ifs with h
      · rw [← h]; exact hD0
      · have hlt : y < 1 := lt_of_le_of_ne hy.2 h
        unfold leaveD at hD0 ⊢
        have h1 : 0 ≤ y * q 2 := mul_nonneg hy.1 (hq 2).1
        have h2 : 0 ≤ (1 - y) * q 3 := mul_nonneg (by linarith) (hq 3).1
        have h3 : (1 - y) * q 3 = 0 := by linarith
        have h4 : q 3 = 0 := by
          rcases mul_eq_zero.1 h3 with h5 | h5
          · linarith
          · exact h5
        simp [h4]
    obtain ⟨hr, hd⟩ := hdet x' y' hx' hy'
    have hv' := reactiveDist_isStationary hq (hvert x' hx') (hvert y' hy')
      (add_nonneg (hv0 0) (hv0 2)) (add_nonneg (hv0 1) (hv0 3))
      (by linear_combination hsum) (by rw [hC0', hD0']; ring)
    refine ⟨_, hr, hd, _, hv', ?_, fun h => ?_⟩
    · obtain ⟨-, hcoop⟩ := reactive_balance hvM
      obtain ⟨r0, r1, r2, -⟩ := reactiveDist_apply q x' y' (v 0 + v 2) (v 1 + v 3)
      rw [dotProduct_payoffX_donation, dotProduct_payoffX_donation, r0, r1, r2]
      unfold leaveC at hC0'
      unfold leaveD at hD0'
      have hm₀ := add_nonneg (hv0 0) (hv0 2)
      have hm₁ := add_nonneg (hv0 1) (hv0 3)
      have key : ((v 0 + v 2) * x' * q 0 + (v 1 + v 3) * y' * q 2 +
            ((v 0 + v 2) * (1 - x') * q 1 + (v 1 + v 3) * (1 - y') * q 3)) * b -
          ((v 0 + v 2) * x' * q 0 + (v 1 + v 3) * y' * q 2 +
            ((v 0 + v 2) * x' * (1 - q 0) + (v 1 + v 3) * y' * (1 - q 2))) * c -
          ((v 0 + v 2) * b - (v 0 + v 1) * c) =
          c * ((v 0 + v 2) * (x - x') + (v 1 + v 3) * (y - y')) := by
        linear_combination (-(v 0 + v 2) * b) * hC0' + ((v 1 + v 3) * b) * hD0' + c * hcoop
      have hnn : 0 ≤ c * ((v 0 + v 2) * (x - x') + (v 1 + v 3) * (y - y')) :=
        mul_nonneg hc (add_nonneg (mul_nonneg hm₀ (sub_nonneg.2 hxle))
          (mul_nonneg hm₁ (sub_nonneg.2 hyle)))
      linarith
    · exact absurd ((existsUnique_reactive_iff hq hx hy).1 h) hpos


/-! ### Best responses and the Nash criterion -/

/- The deterministic reactive strategies are ALLD, ALLC, TFT and ATFT. -/
private theorem mem_four_of_deterministic {d : Fin 4 → ℝ} (hr : IsReactive d)
    (hd : IsDeterministic d) :
    d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} : Set (Fin 4 → ℝ)) := by
  rw [eq_reactive hr]
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1 <;> simp [h0, h1]

private theorem isStrategy_of_mem_four {d : Fin 4 → ℝ}
    (hd : d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} :
      Set (Fin 4 → ℝ))) : IsStrategy d := by
  simp only [mem_insert_iff, mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> norm_num

/- The stationary distributions of a matrix form a closed set. -/
private theorem isClosed_setOf_isStationary (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsClosed {v : Fin 4 → ℝ | IsStationary M v} := by
  have hvm : Continuous fun v : Fin 4 → ℝ => v ᵥ* M := by fun_prop
  have hset : {v : Fin 4 → ℝ | IsStationary M v} =
      {v | v ᵥ* M = v} ∩ ((⋂ i, {v | (0 : ℝ) ≤ v i}) ∩ {v | ∑ i, v i = 1}) := by
    ext v
    simp [IsStationary]
  rw [hset]
  exact (isClosed_eq hvm continuous_id).inter
    ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))

/- Reduction of an arbitrary memory-one deviation to one of the four deterministic reactive
strategies, with a payoff at least as large. -/
private theorem exists_four_ge {b c : ℝ} (hc : 0 ≤ c) {p q v : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) (hv : IsStationary (alternatingMatrix p q) v) :
    ∃ d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} : Set (Fin 4 → ℝ)),
      ∃ v', IsStationary (alternatingMatrix d q) v' ∧
        v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0 := by
  obtain ⟨p', hp', hr', hv', -⟩ := exists_reactive_isStationary hp hv
  obtain ⟨d, hdr, hdd, v', hv'', hle, -⟩ := exists_deterministic_reactive_ge hc hp' hr' hq hv'
  exact ⟨d, mem_four_of_deterministic hdr hdd, v', hv'', hle⟩

/- **A deterministic reactive best response in the alternating game.** Let `0 ≤ c` and let `q`
be a memory-one strategy (entries in `[0, 1]`). There are a strategy `d` among ALLD
`(0, 0, 0, 0)`, ALLC `(1, 1, 1, 1)`, TFT `(1, 0, 1, 0)` and ATFT `(0, 1, 0, 1)` and a stationary
distribution `v'` of `alternatingMatrix d q` such that for every memory-one strategy `p` and every
stationary distribution `v` of `alternatingMatrix p q`,
`v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0`: player 1's payoff
`(v_CC + v_DC) b - (v_CC + v_CD) c` is largest for `d` and `v'`.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737,
Supplementary Note 2, Propositions 1 and 3 and the remark after Proposition 3; the maximum over
the stationary distributions of the four strategies is attained because they form a compact
set, which is derived here. -/
theorem exists_deterministic_reactive_best_response {b c : ℝ} (hc : 0 ≤ c) {q : Fin 4 → ℝ}
    (hq : IsStrategy q) :
    ∃ d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} : Set (Fin 4 → ℝ)),
      ∃ v', IsStationary (alternatingMatrix d q) v' ∧
        ∀ p, IsStrategy p → ∀ v, IsStationary (alternatingMatrix p q) v →
          v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0 := by
  set F : Set (Fin 4 → ℝ) := {![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]}
    with hF
  set K : Set (Fin 4 → ℝ) := ⋃ d ∈ F, {v | IsStationary (alternatingMatrix d q) v} with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := 1)).of_isClosed_subset
      ((Set.toFinite F).isClosed_biUnion fun d _ => isClosed_setOf_isStationary _) ?_
    intro v hv
    simp only [hK, mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨d, -, -, hv0, hv1⟩ := hv
    refine ⟨fun i => hv0 i, fun i => ?_⟩
    change v i ≤ 1
    rw [← hv1]
    exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
  have hALLD : ![0, 0, 0, 0] ∈ F := by simp [hF]
  have hne : K.Nonempty := by
    obtain ⟨v, hv0, hv1, hvP⟩ := exists_stationary
      (alternatingMatrix_mem_rowStochastic (isStrategy_of_mem_four hALLD) hq)
    exact ⟨v, mem_biUnion hALLD ⟨hvP, hv0, hv1⟩⟩
  have hcont : Continuous fun v : Fin 4 → ℝ => v ⬝ᵥ payoffX (b - c) (-c) b 0 := by
    simp only [dotProduct_payoffX_donation]
    fun_prop
  obtain ⟨v', hv'K, hmax⟩ := hKc.exists_isMaxOn hne hcont.continuousOn
  simp only [hK, mem_iUnion, Set.mem_ofPred_eq] at hv'K
  obtain ⟨d, hdF, hv'⟩ := hv'K
  refine ⟨d, hdF, v', hv', fun p hp v hv => ?_⟩
  obtain ⟨d', hd'F, v'', hv'', hle⟩ := exists_four_ge hc hp hq hv (b := b)
  exact hle.trans (hmax (mem_biUnion hd'F hv''))

/- **Nash criterion for the alternating game.** Let `0 ≤ c`, let `q` be a memory-one strategy
and `t` a real number. Player 1's payoff `v ⬝ᵥ payoffX (b - c) (-c) b 0 =
(v_CC + v_DC) b - (v_CC + v_CD) c` is at most `t` for every memory-one strategy `p` and every
stationary distribution `v` of `alternatingMatrix p q` if and only if it is at most `t` for every
stationary distribution of `alternatingMatrix d q` with `d` among ALLD `(0, 0, 0, 0)`, ALLC
`(1, 1, 1, 1)`, TFT `(1, 0, 1, 0)` and ATFT `(0, 1, 0, 1)`. With `t = π(q, q)`, the payoff of a
stationary distribution of `alternatingMatrix q q`, this says that `q` is a Nash equilibrium if
and only if none of the four earns more against it.

Source: P. S. Park, M. A. Nowak and C. Hilbe, Nature Communications 13 (2022), 737, "A recipe
for identifying Nash equilibria for alternating games", and Supplementary Note 2, Theorem 1. -/
theorem forall_payoff_le_iff {b c : ℝ} (hc : 0 ≤ c) {q : Fin 4 → ℝ} (hq : IsStrategy q)
    (t : ℝ) :
    (∀ p, IsStrategy p → ∀ v, IsStationary (alternatingMatrix p q) v →
        v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ t) ↔
      ∀ d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} : Set (Fin 4 → ℝ)),
        ∀ v, IsStationary (alternatingMatrix d q) v → v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ t := by
  constructor
  · exact fun h d hd => h d (isStrategy_of_mem_four hd)
  · intro h p hp v hv
    obtain ⟨d, hdF, v', hv', hle⟩ := exists_four_ge hc hp hq hv (b := b)
    exact hle.trans (h d hdF v' hv')


/-! ### The statement of the page -/

/- Tit-for-Tat against itself: mutual cooperation and mutual defection are both absorbing. -/
private theorem tft_isStationary :
    IsStationary (alternatingMatrix ![1, 0, 1, 0] ![1, 0, 1, 0]) ![1, 0, 0, 0] ∧
      IsStationary (alternatingMatrix ![1, 0, 1, 0] ![1, 0, 1, 0]) ![0, 0, 0, 1] := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [vecMul_alternatingMatrix]; ext j; fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]
  · rw [vecMul_alternatingMatrix]; ext j; fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]

/-- **Reactive best responses in the alternating donation game.** Let `0 < c < b`. Strategies
are real vectors `p = (p_CC, p_CD, p_DC, p_DD)`, indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`
with the player's own last move first: memory-one strategies have every entry in `[0, 1]`
(`IsStrategy`), fully stochastic ones every entry in `(0, 1)`; `p` is reactive if
`p_CC = p_DC` and `p_CD = p_DD`, deterministic if every entry is `0` or `1`, and
`p_ε = (1 - ε) p + ε (1 - p)` entrywise. A stationary distribution of
`M_A(p, q) = alternatingMatrix p q` is a probability vector `v` with `v M_A = v`
(`IsStationary`). Player 1's payoff from it is
`π₁(v) = v ⬝ᵥ payoffX (b - c) (-c) b 0 = (v_CC + v_DC) b - (v_CC + v_CD) c` and player 2's is
`π₂(v) = v ⬝ᵥ payoffY (b - c) (-c) b 0 = (v_CC + v_CD) b - (v_CC + v_DC) c`.

1. If `p` and `q` are fully stochastic, `M_A(p, q)` has exactly one stationary distribution; so
   does `M_A(p_ε, q_ε)` for memory-one `p`, `q` and `0 < ε < 1`.
2. For `p = q =` TFT `(1, 0, 1, 0)`, both `(1, 0, 0, 0)` and `(0, 0, 0, 1)` are stationary
   distributions of `M_A(p, q)`, with payoffs `π₁ = π₂ = b - c ≠ 0` and `π₁ = π₂ = 0`.
3. For memory-one `p`, `q` and every stationary distribution `v` of `M_A(p, q)`, there is a
   reactive memory-one `p̃` such that `v` is a stationary distribution of `M_A(p̃, q)`, so the
   payoffs computed from `v` are the same; if `p` and `q` are fully stochastic, there is such a
   `p̃` that is fully stochastic, and `v` is the only stationary distribution of `M_A(p̃, q)`.
4. For memory-one `q`, reactive memory-one `p` and every stationary distribution `v` of
   `M_A(p, q)`, there are a deterministic reactive `d` and a stationary distribution `v'` of
   `M_A(d, q)` with `π₁(v) ≤ π₁(v')`; if `M_A(p, q)` has exactly one stationary distribution,
   such a `d` exists for which `M_A(d, q)` has exactly one.
5. For memory-one `q` there are `d` among ALLD `(0, 0, 0, 0)`, ALLC `(1, 1, 1, 1)`, TFT
   `(1, 0, 1, 0)` and ATFT `(0, 1, 0, 1)` and a stationary distribution `v'` of `M_A(d, q)` with
   `π₁(v) ≤ π₁(v')` for every memory-one `p` and every stationary distribution `v` of
   `M_A(p, q)`.
6. For memory-one `q` and every stationary distribution `w` of `M_A(q, q)`: `π₁(v) ≤ π₁(w)` for
   every memory-one `p` and every stationary distribution `v` of `M_A(p, q)` if and only if
   `π₁(v) ≤ π₁(w)` for every `p` among ALLD, ALLC, TFT and ATFT and every stationary
   distribution `v` of `M_A(p, q)`.

Where `M_A(p, q)` has several stationary distributions, items 4–6 compare the payoffs of all of
them.

Source: P. S. Park, M. A. Nowak and C. Hilbe, "Cooperation in alternating interactions with
memory constraints", Nature Communications 13 (2022), 737: Methods, Eqs. 8–9 and "Calculation of
payoffs" (item 1), Supplementary Note 1 (item 2), Supplementary Note 2, Proposition 1 (item 3),
Lemma 1 and Proposition 3 (item 4), the remark after Proposition 3 (item 5) and Theorem 1
(item 6), stated there for payoffs that are well defined, and for error rates `0 < ε < 1/2`.
The case of several stationary distributions in items 4–6, the second halves of items 3 and 4,
the error rates `1/2 ≤ ε < 1` in item 1 and the existence of a best response in item 5 are
derived here. -/
theorem alternatingMatrix_reactive_reduction {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (∀ p q : Fin 4 → ℝ, (∀ i, p i ∈ Ioo (0 : ℝ) 1) → (∀ i, q i ∈ Ioo (0 : ℝ) 1) →
        ∃! v, IsStationary (alternatingMatrix p q) v) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p q : Fin 4 → ℝ, IsStrategy p → IsStrategy q →
        ∃! v, IsStationary (alternatingMatrix (withErrors ε p) (withErrors ε q)) v) ∧
      (IsStationary (alternatingMatrix ![1, 0, 1, 0] ![1, 0, 1, 0]) ![1, 0, 0, 0] ∧
        IsStationary (alternatingMatrix ![1, 0, 1, 0] ![1, 0, 1, 0]) ![0, 0, 0, 1] ∧
        (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ payoffX (b - c) (-c) b 0 = b - c ∧
        (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ payoffY (b - c) (-c) b 0 = b - c ∧
        (![0, 0, 0, 1] : Fin 4 → ℝ) ⬝ᵥ payoffX (b - c) (-c) b 0 = 0 ∧
        (![0, 0, 0, 1] : Fin 4 → ℝ) ⬝ᵥ payoffY (b - c) (-c) b 0 = 0 ∧ b - c ≠ 0) ∧
      (∀ p q v : Fin 4 → ℝ, IsStrategy p → IsStrategy q →
        IsStationary (alternatingMatrix p q) v →
        ∃ p', IsStrategy p' ∧ IsReactive p' ∧ IsStationary (alternatingMatrix p' q) v ∧
          ((∀ i, p i ∈ Ioo (0 : ℝ) 1) → (∀ i, q i ∈ Ioo (0 : ℝ) 1) →
            (∀ i, p' i ∈ Ioo (0 : ℝ) 1) ∧
              ∀ u, IsStationary (alternatingMatrix p' q) u → u = v)) ∧
      (∀ p q v : Fin 4 → ℝ, IsStrategy p → IsReactive p → IsStrategy q →
        IsStationary (alternatingMatrix p q) v →
        ∃ d, IsReactive d ∧ IsDeterministic d ∧ ∃ v', IsStationary (alternatingMatrix d q) v' ∧
          v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0 ∧
          ((∃! u, IsStationary (alternatingMatrix p q) u) →
            ∃! u, IsStationary (alternatingMatrix d q) u)) ∧
      (∀ q : Fin 4 → ℝ, IsStrategy q →
        (∃ d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} :
            Set (Fin 4 → ℝ)), ∃ v', IsStationary (alternatingMatrix d q) v' ∧
          ∀ p, IsStrategy p → ∀ v, IsStationary (alternatingMatrix p q) v →
            v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ v' ⬝ᵥ payoffX (b - c) (-c) b 0) ∧
        ∀ w, IsStationary (alternatingMatrix q q) w →
          ((∀ p, IsStrategy p → ∀ v, IsStationary (alternatingMatrix p q) v →
              v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ w ⬝ᵥ payoffX (b - c) (-c) b 0) ↔
            ∀ d ∈ ({![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} :
                Set (Fin 4 → ℝ)), ∀ v, IsStationary (alternatingMatrix d q) v →
              v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ w ⬝ᵥ payoffX (b - c) (-c) b 0)) := by
  obtain ⟨htft₁, htft₂⟩ := tft_isStationary
  refine ⟨fun p q hp hq => existsUnique_isStationary_of_mem_Ioo hp hq,
    fun ε hε₀ hε₁ p q hp hq => existsUnique_isStationary_of_mem_Ioo
      (withErrors_mem_Ioo hε₀ hε₁ hp) (withErrors_mem_Ioo hε₀ hε₁ hq),
    ⟨htft₁, htft₂, ?_, ?_, ?_, ?_, sub_ne_zero.2 hcb.ne'⟩, ?_, ?_, ?_⟩
  · simp [payoffX, dotProduct, Fin.sum_univ_four]
  · simp [payoffY, dotProduct, Fin.sum_univ_four]
  · simp [payoffX, dotProduct, Fin.sum_univ_four]
  · simp [payoffY, dotProduct, Fin.sum_univ_four]
  · intro p q v hp hq hv
    obtain ⟨p', hp', hr', hv', hpos⟩ := exists_reactive_isStationary hp hv
    refine ⟨p', hp', hr', hv', fun hpI hqI => ⟨hpos hpI, fun u hu => ?_⟩⟩
    exact (existsUnique_isStationary_of_mem_Ioo (hpos hpI) hqI).unique hu hv'
  · intro p q v hp hpr hq hv
    exact exists_deterministic_reactive_ge hc.le hp hpr hq hv
  · intro q hq
    exact ⟨exists_deterministic_reactive_best_response hc.le hq,
      fun w _ => forall_payoff_le_iff hc.le hq _⟩

end Domains.Biology.Ecology.AlternatingDonationGame
