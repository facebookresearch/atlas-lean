/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Internal equilibria of asymmetric multiplayer games

An infinite population plays $d$-player games with $n$ strategies, labelled $0, \dots, n - 1$. A
focal player using strategy $i$ whose $d - 1$ co-players use, in their order, the strategies
$s = (s_1, \dots, s_{d-1})$ receives the payoff $\alpha_i(s)$; the game is asymmetric because the
payoff may depend on that order. At strategy frequencies $x = (x_0, \dots, x_{n-1})$ the fitness
of strategy $i$ is $\pi_i(x) = \sum_s \alpha_i(s)\, x_{s_1} \cdots x_{s_{d-1}}$, and an internal
equilibrium is a state with every frequency in $(0, 1)$ and frequencies summing to $1$ at which
the replicator dynamics $\dot x_i = x_i(\pi_i(x) - \langle \pi(x) \rangle)$ rest.

For two strategies and $d \ge 1$, the internal equilibria correspond, through $y = x_0 / x_1$, to
the positive roots of $\sum_{k=0}^{d-1} b_k y^k$, where $b_k$ sums the payoff differences
$\alpha_0(s) - \alpha_1(s)$ over the orderings $s$ in which exactly $k$ co-players use strategy
$0$. The distribution of the number of these roots is written with configurations of $d - 1$
candidate roots, $m$ positive, some negative and some pairs of complex conjugates.

## Main definitions

* `fitness α x i`: the fitness $\pi_i(x)$ of strategy $i$.
* `internalEquilibria α`, `numInternalEquilibria α`: the internal equilibria of the game and
  their number, $0$ when there are infinitely many.
* `aggregatedDifference α k`: the coefficient $b_k$ of a two-strategy game.
* `zeroConfiguration x y r θ`: the complex numbers $x_1, \dots, x_m$, $y_1, \dots, y_l$,
  $r_1 e^{i\theta_1}, \dots, r_k e^{i\theta_k}$ and $r_1 e^{-i\theta_1}, \dots, r_k e^{-i\theta_k}$.

## Main results

* `internalEquilibria_two_strategies`: for two strategies and $d \ge 1$, $x \mapsto x_0 / x_1$
  maps the internal equilibria bijectively onto the positive roots of $\sum_k b_k y^k$.
* `numInternalEquilibria_eq_ncard`: for $d \ge 1$ the two numbers agree.

## Implementation notes

The definitions are not exposed. `fitness_apply`, `mem_internalEquilibria_iff`,
`numInternalEquilibria_def`, `aggregatedDifference_def` and `zeroConfiguration_def` unfold them
for importing modules.

## References

* [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
  (§§2.1–2.5 and §3.3)][duonghan2024random].
-/

public section

open Finset

namespace Domains.Biology.Dynamics.AsymmetricGameEquilibria

variable {d n : ℕ}

/-- **Fitness in an asymmetric multiplayer game.** Consider a $d$-player game with $n$
strategies $0, \dots, n - 1$, in which a focal player using strategy $i$ whose $d - 1$ co-players
use, in their order, the strategies $s = (s_1, \dots, s_{d-1})$ receives the payoff
$\alpha_i(s)$. At strategy frequencies $x = (x_0, \dots, x_{n-1})$ the fitness of strategy $i$ is
the expected payoff against $d - 1$ co-players drawn independently from the population,

$$\pi_i(x) = \sum_{s \in \{0, \dots, n-1\}^{d-1}} \alpha_i(s)\, x_{s_1} \cdots x_{s_{d-1}}.$$

Source: introduced here, for the fitness of [M. H. Duong and T. A. Han, *Random evolutionary games
and random polynomials* (§2.1, (1))][duonghan2024random], which is defined there for frequencies
$x_i \ge 0$ summing to $1$. -/
def fitness (α : Fin n → (Fin (d - 1) → Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ s : Fin (d - 1) → Fin n, α i s * ∏ k, x (s k)

-- Unfolds `fitness`.
theorem fitness_apply (α : Fin n → (Fin (d - 1) → Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    fitness α x i = ∑ s : Fin (d - 1) → Fin n, α i s * ∏ k, x (s k) := by
  rw [fitness]

/-- **Internal equilibria of an asymmetric multiplayer game.** For a $d$-player game with $n$
strategies and payoffs $\alpha_i(s)$, as in `fitness`, an internal equilibrium is a vector
$x = (x_0, \dots, x_{n-1})$ of strategy frequencies, each in $(0, 1)$ and summing to $1$, at
which the replicator dynamics $\dot x_i = x_i(\pi_i(x) - \langle \pi(x) \rangle)$, with fitness
$\pi_i$ and mean fitness $\langle \pi(x) \rangle = \sum_j x_j \pi_j(x)$, rest: every
$x_i(\pi_i(x) - \langle \pi(x) \rangle)$ is $0$.

Source: [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
(§2.1, (4), and §2.2)][duonghan2024random]. -/
def internalEquilibria (α : Fin n → (Fin (d - 1) → Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i = 1 ∧
    MathlibExt.Biology.Dynamics.Replicator.IsRestPoint (fitness α) x}

-- Unfolds `internalEquilibria`.
theorem mem_internalEquilibria_iff {α : Fin n → (Fin (d - 1) → Fin n) → ℝ} {x : Fin n → ℝ} :
    x ∈ internalEquilibria α ↔ (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i = 1 ∧
      MathlibExt.Biology.Dynamics.Replicator.IsRestPoint (fitness α) x :=
  Iff.rfl

/-- **Number of internal equilibria of an asymmetric multiplayer game.** For a $d$-player game
with $n$ strategies and payoffs $\alpha_i(s)$, as in `fitness`, this is the number of its
internal equilibria (`internalEquilibria`), as a natural number; a game with infinitely many
internal equilibria counts as $0$.

Source: introduced here, for the number $\mathcal N_{d,n}$ of internal equilibria of
[M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
(§2.4, Lemma 2.1)][duonghan2024random]. -/
noncomputable def numInternalEquilibria (α : Fin n → (Fin (d - 1) → Fin n) → ℝ) : ℕ :=
  (internalEquilibria α).ncard

-- Unfolds `numInternalEquilibria`.
theorem numInternalEquilibria_def (α : Fin n → (Fin (d - 1) → Fin n) → ℝ) :
    numInternalEquilibria α = (internalEquilibria α).ncard := by
  rw [numInternalEquilibria]

/-- **Aggregated payoff differences of a two-strategy game.** For a $d$-player game with the two
strategies $0$ and $1$ and payoffs $\alpha_i(s)$, as in `fitness`, and a natural number $k$, the
coefficient $b_k$ is the sum of the payoff differences $\alpha_0(s) - \alpha_1(s)$ over the
orderings $s \in \{0, 1\}^{d-1}$ of the co-players in which exactly $k$ co-players use
strategy $0$. For $d \ge 1$ there are $\binom{d-1}{k}$ such orderings, and $b_k = 0$ for
$k \ge d$.

Source: [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
(§2.5, (13))][duonghan2024random]. -/
def aggregatedDifference (α : Fin 2 → (Fin (d - 1) → Fin 2) → ℝ) (k : ℕ) : ℝ :=
  ∑ s with #{j | s j = 0} = k, (α 0 s - α 1 s)

-- Unfolds `aggregatedDifference`.
theorem aggregatedDifference_def (α : Fin 2 → (Fin (d - 1) → Fin 2) → ℝ) (k : ℕ) :
    aggregatedDifference α k = ∑ s with #{j | s j = 0} = k, (α 0 s - α 1 s) := by
  rw [aggregatedDifference]

/-- **A configuration of real and complex-conjugate zeros.** For natural numbers $m$, $l$, $k$,
real numbers $x_1, \dots, x_m$ and $y_1, \dots, y_l$ and real numbers $r_1, \dots, r_k$ and
$\theta_1, \dots, \theta_k$, this is the family of $m + l + 2k$ complex numbers

$$x_1, \dots, x_m,\ y_1, \dots, y_l,\ r_1 e^{i\theta_1}, \dots, r_k e^{i\theta_k},\
r_1 e^{-i\theta_1}, \dots, r_k e^{-i\theta_k},$$

in this order: the candidate zeros of a real polynomial with real zeros $x_j$ and $y_j$ and
complex-conjugate pairs $r_j e^{\pm i\theta_j}$.

Source: introduced here, for the configurations of zeros of [M. H. Duong and T. A. Han, *Random
evolutionary games and random polynomials* (§3.3, Theorem 3.3)][duonghan2024random], which are
written there, in another order, for $x_j > 0$, $y_j < 0$, $r_j > 0$ and $\theta_j \in [0, \pi]$. -/
noncomputable def zeroConfiguration {m l k : ℕ} (x : Fin m → ℝ) (y : Fin l → ℝ)
    (r θ : Fin k → ℝ) : Fin (m + l + k + k) → ℂ :=
  Fin.append (Fin.append (Fin.append (fun j => (x j : ℂ)) fun j => (y j : ℂ))
    fun j => r j * Complex.exp (θ j * Complex.I)) fun j => r j * Complex.exp (-(θ j * Complex.I))

-- Unfolds `zeroConfiguration`.
theorem zeroConfiguration_def {m l k : ℕ} (x : Fin m → ℝ) (y : Fin l → ℝ) (r θ : Fin k → ℝ) :
    zeroConfiguration x y r θ =
      Fin.append (Fin.append (Fin.append (fun j => (x j : ℂ)) fun j => (y j : ℂ))
        fun j => r j * Complex.exp (θ j * Complex.I))
        fun j => r j * Complex.exp (-(θ j * Complex.I)) := by
  rw [zeroConfiguration]

/-! ### Two strategies -/

section TwoStrategies

open MathlibExt.Biology.Dynamics.Replicator

-- The weight of an ordering of the co-players at the frequencies `x` of two strategies.
private lemma prod_coplayers (x : Fin 2 → ℝ) {N : ℕ} (s : Fin N → Fin 2) :
    ∏ j, x (s j) = x 0 ^ #{j | s j = 0} * x 1 ^ (N - #{j | s j = 0}) := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => s j = 0)]
  have hcard : #{j | s j = 0} + #{j | ¬s j = 0} = N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const]
  · rw [Finset.prod_congr rfl fun j hj => by
      have h := (Finset.mem_filter.1 hj).2
      have h1 : s j = 1 := by
        revert h
        generalize s j = a
        fin_cases a <;> simp
      rw [h1], Finset.prod_const]
    congr 1
    omega

-- The fitness difference of a two-strategy game in terms of the aggregated payoff differences.
private lemma fitness_sub (hd : 1 ≤ d) (α : Fin 2 → (Fin (d - 1) → Fin 2) → ℝ)
    (x : Fin 2 → ℝ) :
    fitness α x 0 - fitness α x 1 =
      ∑ k ∈ range d, aggregatedDifference α k * (x 0 ^ k * x 1 ^ (d - 1 - k)) := by
  have hmaps : ∀ s ∈ (univ : Finset (Fin (d - 1) → Fin 2)), #{j | s j = 0} ∈ range d := by
    intro s _
    have := Finset.card_filter_le (univ : Finset (Fin (d - 1))) fun j => s j = 0
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Finset.mem_range.2 (by omega)
  rw [fitness, fitness, ← Finset.sum_sub_distrib,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aggregatedDifference, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← sub_mul, prod_coplayers, (Finset.mem_filter.1 hs).2]

/-- **Internal equilibria of a two-strategy game as positive roots.** For a $d$-player game with
the two strategies $0$ and $1$, $d \ge 1$, and payoffs $\alpha_i(s)$, as in `fitness`, the map
$x \mapsto x_0 / x_1$ is injective on the internal equilibria (`internalEquilibria`) and maps them
onto the positive roots $y$ of $\sum_{k=0}^{d-1} b_k y^k$, where $b_k$ is the sum of the payoff
differences $\alpha_0(s) - \alpha_1(s)$ over the orderings $s$ of the co-players in which exactly
$k$ of them use strategy $0$ (`aggregatedDifference`).

Source: [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
(§2.2, (5)–(9), and §2.5, (12)–(13))][duonghan2024random]; the proof is derived here. -/
theorem internalEquilibria_two_strategies (hd : 1 ≤ d)
    (α : Fin 2 → (Fin (d - 1) → Fin 2) → ℝ) :
    Set.InjOn (fun x : Fin 2 → ℝ => x 0 / x 1) (internalEquilibria α) ∧
      (fun x : Fin 2 → ℝ => x 0 / x 1) '' internalEquilibria α =
        {y : ℝ | 0 < y ∧ ∑ k ∈ range d, aggregatedDifference α k * y ^ k = 0} := by
  -- at an interior state, the rest-point condition is the vanishing of the gain polynomial
  have key (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Set.Ioo 0 1) (hsum : ∑ i, x i = 1) :
      IsRestPoint (fitness α) x ↔
        ∑ k ∈ range d, aggregatedDifference α k * (x 0 / x 1) ^ k = 0 := by
    have hpos : ∀ i, 0 < x i := fun i => (hx i).1
    have h1 : x 1 ≠ 0 := (hpos 1).ne'
    rw [Fin.sum_univ_two] at hsum
    have hscale : ∑ k ∈ range d, aggregatedDifference α k * (x 0 ^ k * x 1 ^ (d - 1 - k)) =
        x 1 ^ (d - 1) * ∑ k ∈ range d, aggregatedDifference α k * (x 0 / x 1) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ d - 1 := by have := Finset.mem_range.1 hk; omega
      rw [div_pow, pow_sub₀ _ h1 hk']
      field_simp
    rw [isRestPoint_iff hpos, Fin.forall_fin_two]
    simp only [meanFitness, Fin.sum_univ_two]
    have hfit := fitness_sub hd α x
    rw [hscale] at hfit
    have hpow : x 1 ^ (d - 1) ≠ 0 := pow_ne_zero _ h1
    constructor
    · rintro ⟨h0, -⟩
      have hmul : x 1 * (fitness α x 0 - fitness α x 1) = 0 := by
        linear_combination h0 + fitness α x 0 * hsum
      have : fitness α x 0 - fitness α x 1 = 0 := (mul_eq_zero.1 hmul).resolve_left h1
      rw [hfit] at this
      exact (mul_eq_zero.1 this).resolve_left hpow
    · intro h
      have heq : fitness α x 0 = fitness α x 1 := by
        rw [← sub_eq_zero, hfit, h, mul_zero]
      constructor <;> rw [heq] <;> linear_combination (-(fitness α x 1)) * hsum
  -- the ratio `x 0 / x 1` maps the internal equilibria bijectively onto the positive roots
  have himage : (fun x : Fin 2 → ℝ => x 0 / x 1) '' internalEquilibria α =
      {y : ℝ | 0 < y ∧ ∑ k ∈ range d, aggregatedDifference α k * y ^ k = 0} := by
    ext y
    simp only [Set.mem_image, internalEquilibria, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hsum, hrest⟩, rfl⟩
      exact ⟨div_pos (hx 0).1 (hx 1).1, (key x hx hsum).1 hrest⟩
    · rintro ⟨hy, hroot⟩
      have hy1 : 0 < 1 + y := by linarith
      let x : Fin 2 → ℝ := ![y / (1 + y), 1 / (1 + y)]
      have hx : ∀ i, x i ∈ Set.Ioo 0 1 := by
        intro i
        fin_cases i
        · exact ⟨div_pos hy hy1, (div_lt_one hy1).2 (by linarith)⟩
        · exact ⟨div_pos one_pos hy1, (div_lt_one hy1).2 (by linarith)⟩
      have hsum : ∑ i, x i = 1 := by
        rw [Fin.sum_univ_two]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      have hratio : x 0 / x 1 = y := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
      refine ⟨x, ⟨hx, hsum, (key x hx hsum).2 ?_⟩, hratio⟩
      rw [hratio]
      exact hroot
  have hinj : Set.InjOn (fun x : Fin 2 → ℝ => x 0 / x 1) (internalEquilibria α) := by
    rintro x ⟨hx, hsum, -⟩ x' ⟨hx', hsum', -⟩ h
    simp only at h
    rw [Fin.sum_univ_two] at hsum hsum'
    have h1 : x 1 ≠ 0 := (hx 1).1.ne'
    have h1' : x' 1 ≠ 0 := (hx' 1).1.ne'
    rw [div_eq_div_iff h1 h1'] at h
    have hx0 : x 0 = 1 - x 1 := by linarith
    have hx0' : x' 0 = 1 - x' 1 := by linarith
    rw [hx0, hx0'] at h
    have e1 : x 1 = x' 1 := by linear_combination (-1 : ℝ) * h
    have e0 : x 0 = x' 0 := by linarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
  exact ⟨hinj, himage⟩

/-- **The number of internal equilibria of a two-strategy game.** For a $d$-player game with the
two strategies $0$ and $1$, $d \ge 1$, and payoffs $\alpha_i(s)$, as in `fitness`, the number of
internal equilibria (`numInternalEquilibria`) equals the number of positive roots of
$\sum_{k=0}^{d-1} b_k y^k$, with $b_k$ as in `aggregatedDifference`; both are counted as $0$ when
there are infinitely many.

Source: [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
(§2.2, (5)–(9), and §2.5, (12)–(13))][duonghan2024random]; the proof is derived here. -/
theorem numInternalEquilibria_eq_ncard (hd : 1 ≤ d) (α : Fin 2 → (Fin (d - 1) → Fin 2) → ℝ) :
    numInternalEquilibria α =
      {y : ℝ | 0 < y ∧ ∑ k ∈ range d, aggregatedDifference α k * y ^ k = 0}.ncard := by
  obtain ⟨hinj, himage⟩ := internalEquilibria_two_strategies hd α
  rw [numInternalEquilibria, ← himage, hinj.ncard_image]

end TwoStrategies

end Domains.Biology.Dynamics.AsymmetricGameEquilibria
