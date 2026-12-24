/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ExternalRegretComputations
public import CSLibExt.MachineLearning.HedgeGameDynamics
public import MathlibExt.Analysis.Convex.MirrorDescentEntropy
public import MathlibExt.GameTheory.EmpiricalDeviationsMixed

/-!
# Regret of Hedge dynamics in a finite game

In Hedge dynamics on a finite cost-minimization game (`gameDynamics`), every player runs Hedge on
its expected-cost vectors against the other players' current mixed strategies. For costs in
`[-M, M]` and any positive learning rates, each player's external regret against these vectors
after `T` rounds is at most `log nᵢ / ηᵢ + ηᵢ M² T / 2` (`externalRegret_gameDynamics_le`). For
costs in `[-1, 1]`, `T ≥ 1` rounds and the rates `ηᵢ = √(log nᵢ / T)` for the players with
`nᵢ ≥ 2` (a player with a single strategy may use any positive rate), it is at most
`2 √(T log nᵢ)`, and the average over the rounds of the players' product distributions is an
`ε`-coarse correlated equilibrium with `ε = maxᵢ 2 √(log nᵢ / T)`, read as `0` when there are no
players (`externalRegret_gameDynamics_le_two_sqrt_and_isCoarseCorrelatedEq`).

## Main results

* `externalRegret_gameDynamics_le`: the regret bound for any positive rates.
* `externalRegret_gameDynamics_le_two_sqrt_and_isCoarseCorrelatedEq`: the bound at the tuned
  rates, and the approximate coarse correlated equilibrium.

## Implementation notes

Normalizing the weights of `gameDynamics` gives the multiplicative-weights update
`pᵗ⁺¹(a) = pᵗ(a) exp (-η Cᵗ(a)) / Zᵗ` from the uniform distribution, so for `M > 0` the regret
bound is the entropic mirror descent bound
`MathlibExt.Analysis.Convex.MirrorDescentEntropy.multiplicative_weights_regret_le` for the losses
`Cᵗ / M ∈ [-1, 1]` at the positive rate `η M`. For `M = 0` every expected cost is `0`, so the
regret is `0` and the bound holds directly. The mirror descent bound holds for every loss
sequence, so the coupling of the players' cost sequences through the joint profile plays no role.
At the tuned rate it is `(3 / 2) √(T log nᵢ)`. A player with a single strategy has no regret. The
equilibrium statement follows from these bounds by
`EmpiricalDeviations.isCoarseCorrelatedEq_expect_productDist_iff_externalRegret`.

## References

* [S. Arora, E. Hazan and S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm
  and Applications* (§2 and §2.1)][arora2012multiplicative]
-/

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Convexity Finset Real
open scoped BigOperators
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost productDist isDistribution_productDist)
open MathlibExt.GameTheory.NoRegretDynamics (IsCoarseCorrelatedEq)
open MathlibExt.GameTheory.EmpiricalDeviations (mixedLoss sum_productDist_mul_update
  isCoarseCorrelatedEq_expect_productDist_iff_externalRegret)
open MathlibExt.GameTheory.Regret (externalRegret externalRegret_le_iff_forall_comparator_gap_le)
open MathlibExt.Analysis.Convex.MirrorDescentEntropy (multiplicative_weights_regret_le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

section Dynamics

variable {M : ℝ} (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M)
  (η : ι → Set.Ioi (0 : ℝ))

/-! ### The mixed strategies of Hedge dynamics -/

-- Every pure strategy has positive probability in every round.
private theorem gameDynamics_weights_pos (t : ℕ) (i : ι) (a : Fin (n i)) :
    0 < (gameDynamics hn c η t i).2.weights a := by
  rw [gameDynamics_probability]
  have hw := (gameDynamics hn c η t i).1.property
  exact div_pos (hw a) (sum_pos (fun b _ => hw b) ⟨a, mem_univ a⟩)

-- In round zero every pure strategy of player `i` has probability `1 / n i`.
private theorem gameDynamics_weights_zero (i : ι) (a : Fin (n i)) :
    (gameDynamics hn c η 0 i).2.weights a = (n i : ℝ)⁻¹ := by
  rw [gameDynamics_probability]
  simp only [gameDynamics_weight_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_div]

-- The mixed strategies follow the normalized multiplicative-weights update.
private theorem gameDynamics_weights_succ (t : ℕ) (i : ι) (a : Fin (n i)) :
    (gameDynamics hn c η (t + 1) i).2.weights a =
      (gameDynamics hn c η t i).2.weights a *
          exp (-(η i : ℝ) * pureCost (fun j s => (c j s : ℝ))
            (fun j => (gameDynamics hn c η t j).2.weights) i a) /
        ∑ b, (gameDynamics hn c η t i).2.weights b *
          exp (-(η i : ℝ) * pureCost (fun j s => (c j s : ℝ))
            (fun j => (gameDynamics hn c η t j).2.weights) i b) := by
  have hw := (gameDynamics hn c η t i).1.property
  have hW : ∑ b, (gameDynamics hn c η t i).1.val b ≠ 0 :=
    (sum_pos (fun b _ => hw b) ⟨a, mem_univ a⟩).ne'
  have key : ∀ (w e : Fin (n i) → ℝ) (W : ℝ), W ≠ 0 →
      w a * e a / ∑ x, w x * e x = w a / W * e a / ∑ x, w x / W * e x := by
    intro w e W hW
    rw [show ∑ x, w x / W * e x = (∑ x, w x * e x) / W by
        rw [sum_div]; exact sum_congr rfl fun x _ => by ring,
      div_mul_eq_mul_div, div_div_div_cancel_right₀ hW]
  simp only [gameDynamics_probability, gameDynamics_weight_succ]
  exact key (fun b => (gameDynamics hn c η t i).1.val b) (fun b => exp (-(η i : ℝ) *
    pureCost (fun j s => (c j s : ℝ)) (fun j => (gameDynamics hn c η t j).2.weights) i b)) _ hW

-- Expected costs against the round's mixed strategies lie in `[-M, M]`.
private theorem abs_pureCost_gameDynamics_le (t : ℕ) (i : ι) (a : Fin (n i)) :
    |pureCost (fun j s => (c j s : ℝ)) (fun j => (gameDynamics hn c η t j).2.weights) i a| ≤
      M := by
  have hdist := isDistribution_productDist
    (fun j b => (gameDynamics_weights_pos hn c η t j b).le)
    (fun j => (gameDynamics hn c η t j).2.total_of_fintype)
  have h := sum_productDist_mul_update (fun j s => (c j s : ℝ))
    (fun j => ⇑(gameDynamics hn c η t j).2.weights) i (gameDynamics hn c η t i).2.total_of_fintype a
  rw [← h]
  calc |∑ s, productDist (fun j => (gameDynamics hn c η t j).2.weights) s *
          (c i (Function.update s i a) : ℝ)|
      ≤ ∑ s, |productDist (fun j => (gameDynamics hn c η t j).2.weights) s *
          (c i (Function.update s i a) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, productDist (fun j => (gameDynamics hn c η t j).2.weights) s * M := by
        refine sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (hdist.1 s)]
        exact mul_le_mul_of_nonneg_left (abs_le.2 (c i _).property) (hdist.1 s)
    _ = M := by rw [← sum_mul, hdist.2, one_mul]

/-! ### The regret of each player -/

/-- **Regret of each player in Hedge dynamics.** Fix finitely many players, player $i$ having
$n_i \ge 1$ pure strategies, costs $c_i(s) \in [-M, M]$ at every pure profile $s$, and learning
rates $\eta_i > 0$. In Hedge dynamics every player starts with weight $1$ on each of its pure
strategies. In round $t = 0, 1, 2, \dots$ player $i$ plays the mixed strategy $p_i^t$ proportional
to its weights, and then multiplies the weight of each pure strategy $a$ by
$\exp(-\eta_i C_i^t(a))$, where $C_i^t(a)$ is the expected cost of $a$ for player $i$ when the
other players play their round-$t$ mixed strategies independently. Then for every number of
rounds $T \ge 0$ and every player $i$, the external regret of $i$ against these expected-cost
vectors is at most $\ln n_i / \eta_i + \eta_i M^2 T / 2$:

$$\sum_{t < T} \sum_a p_i^t(a)\, C_i^t(a) - \min_a \sum_{t < T} C_i^t(a)
  \le \frac{\ln n_i}{\eta_i} + \frac{\eta_i M^2 T}{2}.$$

Source: [S. Arora, E. Hazan and S. Kale, *The Multiplicative Weights Update Method: a
Meta-Algorithm and Applications* (§2, p. 126; §2.1, update (2.6), p. 128; Theorem 2.3,
p. 129)][arora2012multiplicative], whose Theorem 2.3 bounds the same regret of the Hedge update
on $n$ decisions, for costs $m^t(a) \in [-1, 1]$ that may depend on the algorithm's distributions
and for $\eta \le 1$, by $\eta \sum_t \sum_a p^t(a)\, m^t(a)^2 + \ln n / \eta$; the bound here
and its form for Hedge dynamics are derived here. -/
theorem externalRegret_gameDynamics_le (T : ℕ) (i : ι) :
    haveI : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
    externalRegret (fun t : Fin T => ⇑(gameDynamics hn c η t i).2.weights)
        (mixedLoss (fun j s => (c j s : ℝ))
          (fun t : Fin T => fun j => ⇑(gameDynamics hn c η t j).2.weights) i) ≤
      log (n i) / η i + η i * M ^ 2 * T / 2 := by
  have : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
  -- Player `i`'s mixed strategies and expected-cost vectors, indexed by all rounds.
  set p : ℕ → Fin (n i) → ℝ := fun t => (gameDynamics hn c η t i).2.weights
  set ℓ : ℕ → Fin (n i) → ℝ := fun t =>
    pureCost (fun j s => (c j s : ℝ)) (fun j => (gameDynamics hn c η t j).2.weights) i
  have hηi : (0 : ℝ) < η i := (η i).property
  have hlog : 0 ≤ log (n i : ℝ) := log_nonneg (by exact_mod_cast hn i)
  have habs : ∀ t b, |ℓ t b| ≤ M := fun t b => abs_pureCost_gameDynamics_le hn c η t i b
  have hM : 0 ≤ M := (abs_nonneg _).trans (habs 0 ⟨0, hn i⟩)
  rw [externalRegret_le_iff_forall_comparator_gap_le]
  intro a
  change (∑ t : Fin T, ∑ b, p t b * ℓ t b) - ∑ t : Fin T, ℓ t a ≤ _
  -- The gap against `a`, as a sum over the first `T` rounds.
  have hgap : (∑ t : Fin T, ∑ b, p t b * ℓ t b) - ∑ t : Fin T, ℓ t a =
      ∑ t ∈ range T, (∑ b, ℓ t b * p t b - ℓ t a) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => ∑ b, p t b * ℓ t b),
      Fin.sum_univ_eq_sum_range (fun t => ℓ t a), ← sum_sub_distrib]
    simp only [mul_comm]
  rw [hgap]
  rcases hM.eq_or_lt with hM0 | hMpos
  · -- With `M = 0` every expected cost vanishes.
    have h0 : ∀ t b, ℓ t b = 0 := fun t b => abs_nonpos_iff.1 ((habs t b).trans_eq hM0.symm)
    simp only [h0, zero_mul, sum_const_zero, sub_self]
    exact add_nonneg (div_nonneg hlog hηi.le) (by positivity)
  · -- The mirror descent bound for the losses `ℓ / M` at rate `η M`.
    have hγ : 0 < (η i : ℝ) * M := mul_pos hηi hMpos
    have hexp : ∀ t b, -((η i : ℝ) * M) * (ℓ t b / M) = -(η i : ℝ) * ℓ t b := fun t b => by
      field_simp
    have key : ∑ t ∈ range T, (∑ j, ℓ t j / M * p t j - ℓ t a / M) ≤
        log (n i) / ((η i : ℝ) * M) + (η i : ℝ) * M * T / 2 :=
      multiplicative_weights_regret_le (hn i) hγ (c := fun t b => ℓ t b / M)
        (x := fun t => WithLp.toLp 1 (p t))
        (Z := fun t => ∑ b, p t b * exp (-((η i : ℝ) * M) * (ℓ t b / M)))
        (congrArg (WithLp.toLp 1) (funext (gameDynamics_weights_zero hn c η i)))
        (fun t => ⟨gameDynamics_weights_pos hn c η t i,
          (gameDynamics hn c η t i).2.total_of_fintype⟩)
        (fun t => sum_pos (fun b _ => mul_pos (gameDynamics_weights_pos hn c η t i b) (exp_pos _))
          ⟨a, mem_univ a⟩)
        (fun t b => by simp only [hexp]; exact gameDynamics_weights_succ hn c η t i b)
        (fun t b => by rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]; exact habs t b)
        a T
    have hsum : ∑ t ∈ range T, (∑ j, ℓ t j / M * p t j - ℓ t a / M) =
        (∑ t ∈ range T, (∑ j, ℓ t j * p t j - ℓ t a)) / M := by
      rw [sum_div]
      refine sum_congr rfl fun t _ => ?_
      rw [sub_div, sum_div]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [hsum, div_le_iff₀ hMpos] at key
    calc ∑ t ∈ range T, (∑ j, ℓ t j * p t j - ℓ t a)
        ≤ (log (n i) / ((η i : ℝ) * M) + (η i : ℝ) * M * T / 2) * M := key
      _ = log (n i) / η i + η i * M ^ 2 * T / 2 := by field_simp

end Dynamics

/-- **Hedge dynamics at the tuned rates: regret and coarse correlated equilibria.** Fix finitely
many players, player $i$ having $n_i \ge 1$ pure strategies, and costs $c_i(s) \in [-1, 1]$ at
every pure profile $s$ (for instance costs in $[0, 1]$). In Hedge dynamics with learning rates
$\eta_i > 0$, every player starts with weight $1$ on each of its pure strategies. In round
$t = 0, 1, 2, \dots$ player $i$ plays the mixed strategy $p_i^t$ proportional to its weights, and
then multiplies the weight of each pure strategy $a$ by $\exp(-\eta_i C_i^t(a))$, where
$C_i^t(a)$ is the expected cost of $a$ for player $i$ when the other players play their round-$t$
mixed strategies independently. Run it for $T \ge 1$ rounds $t = 0, \dots, T - 1$, with
$\eta_i = \sqrt{\ln n_i / T}$ for every player with $n_i \ge 2$; a player with a single pure
strategy may use any positive rate. Then:

1. every player $i$ has external regret at most $2 \sqrt{T \ln n_i}$ against its expected-cost
   vectors, that is,
   $\sum_{t < T} \sum_a p_i^t(a)\, C_i^t(a) - \min_a \sum_{t < T} C_i^t(a) \le 2 \sqrt{T \ln n_i}$;
2. the average $\sigma(s) = \frac{1}{T} \sum_{t < T} \prod_i p_i^t(s_i)$ over the rounds of the
   product distributions on pure profiles is an $\varepsilon$-coarse correlated equilibrium for
   $\varepsilon = \max_i 2 \sqrt{\ln n_i / T}$, read as $0$ when there are no players: $\sigma$ is
   a probability distribution, and
   $\mathbb{E}_{s \sim \sigma}[c_i(s)] \le \mathbb{E}_{s \sim \sigma}[c_i(a, s_{-i})] + \varepsilon$
   for every player $i$ and every pure strategy $a$ of $i$, where $(a, s_{-i})$ is $s$ with
   player $i$'s strategy replaced by $a$.

Source: [S. Arora, E. Hazan and S. Kale, *The Multiplicative Weights Update Method: a
Meta-Algorithm and Applications* (§2, p. 126; §2.1, update (2.6), p. 128; Theorem 2.3,
p. 129)][arora2012multiplicative], whose Theorem 2.3 bounds the regret of the Hedge update on
$n$ decisions, for costs $m^t(a) \in [-1, 1]$ that may depend on the algorithm's distributions and
for $\eta \le 1$, by $\eta \sum_t \sum_a p^t(a)\, m^t(a)^2 + \ln n / \eta$; the bound
$2 \sqrt{T \ln n_i}$ for every $T \ge 1$ and the equilibrium statement are derived here. -/
theorem externalRegret_gameDynamics_le_two_sqrt_and_isCoarseCorrelatedEq (hn : ∀ i, 0 < n i)
    (c : ι → (∀ i, Fin (n i)) → Set.Icc (-1 : ℝ) 1) {T : ℕ} (hT : 0 < T)
    (η : ι → Set.Ioi (0 : ℝ)) (hη : ∀ i, 2 ≤ n i → (η i : ℝ) = √(log (n i) / T)) :
    (∀ i, haveI : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
      externalRegret (fun t : Fin T => ⇑(gameDynamics hn c η t i).2.weights)
          (mixedLoss (fun j s => (c j s : ℝ))
            (fun t : Fin T => fun j => ⇑(gameDynamics hn c η t j).2.weights) i) ≤
        2 * √(T * log (n i))) ∧
      IsCoarseCorrelatedEq (fun j s => (c j s : ℝ))
        (𝔼 t : Fin T, productDist fun j => ⇑(gameDynamics hn c η t j).2.weights)
        (⨆ i, 2 * √(log (n i) / T)) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  -- `√(T x) = T √(x / T)` for `x ≥ 0`.
  have hsqrt : ∀ x : ℝ, 0 ≤ x → √(T * x) = T * √(x / T) := fun x hx => by
    rw [show (T : ℝ) * x = x / T * T ^ 2 by field_simp, sqrt_mul (div_nonneg hx hTr.le),
      sqrt_sq hTr.le, mul_comm]
  have hreg : ∀ i, haveI : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
      externalRegret (fun t : Fin T => ⇑(gameDynamics hn c η t i).2.weights)
          (mixedLoss (fun j s => (c j s : ℝ))
            (fun t : Fin T => fun j => ⇑(gameDynamics hn c η t j).2.weights) i) ≤
        2 * √(T * log (n i)) := by
    intro i
    have : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
    rcases Nat.lt_or_ge 1 (n i) with h2 | h1
    · -- At the tuned rate the bound is `(3 / 2) √(T log nᵢ)`.
      refine (externalRegret_gameDynamics_le hn c η T i).trans ?_
      have hL : 0 < log (n i : ℝ) := log_pos (by exact_mod_cast h2)
      have hspos : 0 < √(log (n i : ℝ) / T) := sqrt_pos.2 (div_pos hL hTr)
      have hss : √(log (n i : ℝ) / T) * √(log (n i : ℝ) / T) = log (n i) / T :=
        mul_self_sqrt (div_pos hL hTr).le
      have hdiv : log (n i : ℝ) / √(log (n i : ℝ) / T) = √(log (n i : ℝ) / T) * T := by
        rw [div_eq_iff hspos.ne', mul_right_comm, hss]
        field_simp
      rw [hη i h2, hsqrt _ hL.le, hdiv]
      nlinarith [mul_pos hspos hTr]
    · -- A player with a single strategy has no regret.
      have : Subsingleton (Fin (n i)) := ⟨fun b b' => Fin.ext (by omega)⟩
      rw [externalRegret_le_iff_forall_comparator_gap_le]
      intro a
      simp only [Fintype.sum_subsingleton _ a, StdSimplex.weights_apply_eq_one, one_mul,
        sub_self]
      positivity
  refine ⟨hreg, ?_⟩
  have : NeZero T := ⟨hT.ne'⟩
  have : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0, hn i⟩⟩
  refine (isCoarseCorrelatedEq_expect_productDist_iff_externalRegret
    (σ := fun t j => ⇑(gameDynamics hn c η t j).2.weights)
    (fun t j b => (gameDynamics_weights_pos hn c η t j b).le)
    (fun t j => (gameDynamics hn c η t j).2.total_of_fintype) _).2 fun i => (hreg i).trans ?_
  have hlog : 0 ≤ log (n i : ℝ) := log_nonneg (by exact_mod_cast hn i)
  have hle : 2 * √(log (n i : ℝ) / T) ≤ ⨆ j, 2 * √(log (n j : ℝ) / T) :=
    le_ciSup (f := fun j => 2 * √(log (n j : ℝ) / T)) (Set.finite_range _).bddAbove i
  calc 2 * √(T * log (n i)) = T * (2 * √(log (n i : ℝ) / T)) := by rw [hsqrt _ hlog]; ring
    _ ≤ T * ⨆ j, 2 * √(log (n j : ℝ) / T) := mul_le_mul_of_nonneg_left hle hTr.le

end Cslib.MachineLearning.Hedge
