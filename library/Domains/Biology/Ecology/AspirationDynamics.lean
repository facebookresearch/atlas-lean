/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Aspiration dynamics on a regular network

In the aspiration dynamics of B. Wu and L. Zhou, `N` individuals sit on a network, a simple graph
`G` on `Fin N`, and each plays strategy `A` or `B`. A strategy profile is `s : Fin N → Bool`, with
`s i = true` when individual `i` plays `A`. In a `d`-player game an `A`-player facing `k`
co-players of type `A` receives `a k`, and a `B`-player receives `b k`; on a regular network of
degree `d - 1` each individual plays with its `d - 1` neighbours. In one step an individual `i`
chosen uniformly at random obtains its payoff `π_i` and switches strategy with probability
`g_i(β (e_i - π_i))`, where `e_i` is its personal aspiration, `β` the selection intensity and
`g_i : ℝ → (0, 1)` its decision function. The average abundance of `A` in the stationary regime is
`⟨x_A⟩ = ∑_s κ_s (∑_i s_i) / N`, where `κ` is the stationary distribution.

## Main definitions

* `payoff G a b s i`: the payoff of individual `i` in the profile `s` on the network `G`.
* `transitionMatrix π e g β`: the transition matrix of the dynamics on profiles, for a payoff
  function `π`.
* `averageAbundance κ`: the average abundance `∑_s κ_s (∑_i s_i) / N` of `A` for weights `κ`.

## Main results

* `averageAbundance_eq_half`: for `N ≥ 1` individuals on a regular network of degree `d - 1` and
  decision functions with values in `(0, 1)`, the chain is stochastic, irreducible and primitive
  (ergodic), no state is absorbing, and the chain has exactly one stationary distribution `κ`. For
  it, `⟨x_A⟩ = 1/2` when `β = 0`, and, at every selection intensity, when all payoff entries are
  equal.

## Implementation notes

* The payoff entries are sequences `a b : ℕ → ℝ`. On a network of degree `d - 1` only the entries
  with `k ≤ d - 1` enter the payoffs, and the equal-payoff case assumes `a k = b k = h` for those
  `k` only (`payoff_eq_of_forall_le`). Regularity is used only there.
* The selection intensity may be any real number. The source's hypothesis `g_i(0) > 0` follows
  from `g_i : ℝ → (0, 1)`.
* Supporting results, for `N ≥ 1`: `transitionMatrix_mem_rowStochastic` (the matrix is
  stochastic when each `g i` takes values in `[0, 1]`); `transitionMatrix_apply_self_pos` and
  `transitionMatrix_apply_self_lt_one` (`0 < P s s` when each `g i` is below `1`, and `P s s < 1`
  when each `g i` is positive); `isPrimitive_transitionMatrix` (the matrix is primitive for values
  in `(0, 1)`: the chain moves from `s` to `t` in `N` steps, one individual at a time); and
  `averageAbundance_comp_relabel` (for weights of total `1`, relabelling `A ↔ B` turns `⟨x_A⟩` into
  `1 - ⟨x_A⟩`). For every `N`: `transitionMatrix_relabel` (relabelling turns the matrix for `π`
  into the one for `π ∘ relabel`) and `transitionMatrix_beta_zero` (at `β = 0` the payoffs do not
  enter).
* In both cases of the main result the relabelling `A ↔ B` maps the transition matrix to itself,
  so `κ ∘ relabel` is stationary as well; the stationary distribution is unique
  (`MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique`), so `κ ∘ relabel = κ`
  and `⟨x_A⟩ = 1 - ⟨x_A⟩`. The source's proofs (S1 File) instead follow the strategy of each
  individual, a two-state chain with equal switching probabilities in both directions.

## References

* B. Wu and L. Zhou, *Individualised aspiration dynamics: Calculation by proofs*, PLoS Comput.
  Biol. 14(9) (2018), e1006035, <https://doi.org/10.1371/journal.pcbi.1006035>: the Models
  section (the model, its ergodicity and `⟨x_A⟩`; the case `β = 0` in its subsection "An
  equivalent condition that strategy A is favored"; Lemma 2 in its subsection "The criterion is a
  linear inequality") and S1 File (the sections "The average abundance is 1/2 for vanishing
  selection intensity" and "The average abundance is 1/2 for neutral mutants for any selection
  intensity").
-/

@[expose] public section

open Finset Matrix
open MathlibExt.Probability.FiniteMarkovChainConvergence

namespace Domains.Biology.Ecology.AspirationDynamics

variable {N : ℕ}

/-! ### Strategy profiles -/

/-- **Switching one strategy.** For a strategy profile $s$ and an individual $i$, the profile $s$
with the strategy of $i$ switched.

Source: as defined on the repository page `transition-matrix.md` in the folder
`aspiration-dynamics/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`evolutionary-dynamics-and-games/`, which credits B. Wu and L. Zhou, PLoS Comput. Biol. 14(9)
(2018), e1006035 (Models section), and gives no full reference for it (not read; unverified). -/
def switchAt (s : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  Function.update s i (!s i)

-- The global relabelling `A ↔ B` of strategy profiles.
def relabel : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun s i => !s i) fun s => funext fun i => Bool.not_not (s i)

@[simp]
theorem relabel_apply (s : Fin N → Bool) (i : Fin N) : relabel s i = !s i :=
  rfl

theorem relabel_relabel (s : Fin N → Bool) : relabel (relabel s) = s :=
  funext fun i => Bool.not_not (s i)

theorem switchAt_ne (s : Fin N → Bool) (i : Fin N) : switchAt s i ≠ s := fun h => by
  have := congrFun h i
  rw [switchAt, Function.update_self] at this
  cases hs : s i <;> simp_all

theorem switchAt_inj {s : Fin N → Bool} {i j : Fin N} :
    switchAt s i = switchAt s j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hij
  have := congrFun h i
  rw [switchAt, switchAt, Function.update_self, Function.update_of_ne hij] at this
  cases hs : s i <;> simp_all

theorem relabel_switchAt (s : Fin N → Bool) (i : Fin N) :
    relabel (switchAt s i) = switchAt (relabel s) i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [switchAt]
  · simp [switchAt, hj]

/-! ### The model -/

/-- **Payoff in aspiration dynamics on a network.** On the network `G` with individuals `Fin N`,
in the strategy profile `s` (`s j = true` when individual `j` plays `A`, and `false` when it plays
`B`), let `k` be the number of neighbours `j` of `i` with `s j = true`. Individual `i` receives
`a k` if it plays `A` and `b k` if it plays `B`: `a k` and `b k` are the payoffs of an `A`-player
and of a `B`-player facing `k` co-players of type `A` in the source's `d`-player game. The payoff
entries are given as sequences `a b : ℕ → ℝ`, indexed by `k`.

Source: B. Wu and L. Zhou, PLoS Comput. Biol. 14(9) (2018), e1006035, Models section and
Table 1. -/
def payoff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (a b : ℕ → ℝ) (s : Fin N → Bool)
    (i : Fin N) : ℝ :=
  if s i then a #{j ∈ G.neighborFinset i | s j} else b #{j ∈ G.neighborFinset i | s j}

/-- **Transition matrix of aspiration dynamics.** For a payoff function `π` (`π s i` is the payoff
of individual `i` in the strategy profile `s : Fin N → Bool`), aspirations `e i`, decision
functions `g i : ℝ → ℝ` and a selection intensity `β`, write `p_i(s) = g_i(β (e_i - π s i))`, and
`switchAt s i` for the profile `s` with the strategy of `i` switched. The entry from `s` to `t` is
`∑ i, N⁻¹ * (p_i(s) [t = switchAt s i] + (1 - p_i(s)) [t = s])`, where `[t = u]` is `1` if
`t = u` and `0` otherwise. Read for `N ≥ 1` and decision functions with values in `[0, 1]`, it is
the update rule of the source: an individual `i` chosen uniformly at random switches strategy with
probability `p_i(s)`.

Source: B. Wu and L. Zhou, PLoS Comput. Biol. 14(9) (2018), e1006035, Models section. -/
noncomputable def transitionMatrix (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (β : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  Matrix.of fun s t => ∑ i, (N : ℝ)⁻¹ *
    ((if t = switchAt s i then g i (β * (e i - π s i)) else 0) +
      if t = s then 1 - g i (β * (e i - π s i)) else 0)

/-- **Average abundance of strategy `A` in aspiration dynamics.** For weights `κ s` on the
strategy profiles `s : Fin N → Bool`, the sum `∑ s, κ s * (#{i | s i} / N)`, where `#{i | s i}`
is the number of individuals playing `A` (`s i = true`), with the convention `x / 0 = 0`. For a
stationary distribution `κ` of the dynamics it is the source's average abundance
`⟨x_A⟩ = ∑_s κ_s (∑_i s_i) / N`, with `s_i = 1` for `A` and `s_i = 0` for `B`.

Source: B. Wu and L. Zhou, PLoS Comput. Biol. 14(9) (2018), e1006035, Models section. -/
noncomputable def averageAbundance (κ : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ s, κ s * ((#{i | s i} : ℝ) / N)

/-! ### The payoff -/

-- On a regular network of degree `d - 1`, equal payoff entries `a k = b k = h` for `k ≤ d - 1`
-- give every individual the payoff `h` in every profile.
theorem payoff_eq_of_forall_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree (d - 1)) {a b : ℕ → ℝ} {h : ℝ}
    (hab : ∀ k ≤ d - 1, a k = h ∧ b k = h) (s : Fin N → Bool) (i : Fin N) :
    payoff G a b s i = h := by
  have hk : #{j ∈ G.neighborFinset i | s j} ≤ d - 1 := by
    rw [← hG.degree_eq i, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_filter_le _ _
  unfold payoff
  split_ifs
  · exact (hab _ hk).1
  · exact (hab _ hk).2

/-! ### The transition matrix -/

section Transition

variable {π : (Fin N → Bool) → Fin N → ℝ} {e : Fin N → ℝ} {g : Fin N → ℝ → ℝ} {β : ℝ}

theorem transitionMatrix_apply_self (s : Fin N → Bool) :
    transitionMatrix π e g β s s = (N : ℝ)⁻¹ * ∑ i, (1 - g i (β * (e i - π s i))) := by
  simp only [transitionMatrix, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (switchAt_ne s i).symm, ite_true, zero_add]

theorem transitionMatrix_apply_switchAt (s : Fin N → Bool) (i : Fin N) :
    transitionMatrix π e g β s (switchAt s i) = (N : ℝ)⁻¹ * g i (β * (e i - π s i)) := by
  have hterm : ∀ j, (N : ℝ)⁻¹ *
      ((if switchAt s i = switchAt s j then g j (β * (e j - π s j)) else 0) +
        if switchAt s i = s then 1 - g j (β * (e j - π s j)) else 0) =
      if i = j then (N : ℝ)⁻¹ * g i (β * (e i - π s i)) else 0 := by
    intro j
    rw [ite_eq_right (switchAt_ne s i), add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right (mt switchAt_inj.1 hij), ite_eq_right hij, mul_zero]
  simp only [transitionMatrix, Matrix.of_apply, hterm, sum_ite_eq, mem_univ, ite_true]

theorem transitionMatrix_nonneg (hg : ∀ i x, g i x ∈ Set.Icc 0 1) (s t : Fin N → Bool) :
    0 ≤ transitionMatrix π e g β s t := by
  simp only [transitionMatrix, Matrix.of_apply]
  refine sum_nonneg fun i _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (add_nonneg ?_ ?_)
  · split_ifs
    exacts [(hg _ _).1, le_rfl]
  · split_ifs
    exacts [sub_nonneg.2 (hg _ _).2, le_rfl]

-- For `N ≥ 1` and decision functions with values in `[0, 1]`, the matrix is stochastic.
theorem transitionMatrix_mem_rowStochastic (hN : 0 < N) (hg : ∀ i x, g i x ∈ Set.Icc 0 1) :
    transitionMatrix π e g β ∈ rowStochastic ℝ (Fin N → Bool) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun s t => transitionMatrix_nonneg hg s t, fun s => ?_⟩
  simp only [transitionMatrix, Matrix.of_apply]
  rw [sum_comm]
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_sub_cancel,
    mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem transitionMatrix_apply_self_pos (hN : 0 < N) (hg : ∀ i x, g i x < 1)
    (s : Fin N → Bool) : 0 < transitionMatrix π e g β s s := by
  rw [transitionMatrix_apply_self]
  have hne : (univ : Finset (Fin N)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hN)) (sum_pos (fun i _ => sub_pos.2 (hg _ _)) hne)

theorem transitionMatrix_apply_self_lt_one (hN : 0 < N) (hg : ∀ i x, 0 < g i x)
    (s : Fin N → Bool) : transitionMatrix π e g β s s < 1 := by
  rw [transitionMatrix_apply_self]
  have hne : (univ : Finset (Fin N)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩
  have hlt : ∑ i, (1 - g i (β * (e i - π s i))) < ∑ _i : Fin N, (1 : ℝ) :=
    sum_lt_sum_of_nonempty hne fun i _ => sub_lt_self 1 (hg _ _)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
  calc (N : ℝ)⁻¹ * ∑ i, (1 - g i (β * (e i - π s i))) < (N : ℝ)⁻¹ * N :=
        mul_lt_mul_of_pos_left hlt (inv_pos.2 hN')
    _ = 1 := inv_mul_cancel₀ hN'.ne'

-- For a matrix `P` with nonnegative entries and states `f 0, f 1, …, f m` with each one-step
-- entry `P (f k) (f (k + 1))` positive, the entry of `P ^ m` from `f 0` to `f m` is positive.
private theorem pow_apply_pos_of_chain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) (f : ℕ → S) (m : ℕ)
    (hf : ∀ k < m, 0 < P (f k) (f (k + 1))) : 0 < (P ^ m) (f 0) (f m) := by
  let := toQuiver P
  have hpath : ∀ n ≤ m, Nonempty {p : Quiver.Path (f 0) (f n) // p.length = n} := by
    intro n hn
    induction n with
    | zero => exact ⟨⟨Quiver.Path.nil, rfl⟩⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      exact ⟨⟨p.cons ⟨hf n (by omega)⟩, by rw [Quiver.Path.length_cons, hp]⟩⟩
  exact (pow_apply_pos_iff_nonempty_path hP m (f 0) (f m)).2 (hpath m le_rfl)

-- For `N ≥ 1` and decision functions with values in `(0, 1)`, the matrix is primitive.
theorem isPrimitive_transitionMatrix (hN : 0 < N) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) :
    (transitionMatrix π e g β).IsPrimitive := by
  have hg' : ∀ i x, g i x ∈ Set.Icc 0 1 := fun i x => Set.Ioo_subset_Icc_self (hg i x)
  refine ⟨transitionMatrix_nonneg hg', N, hN, fun s t => ?_⟩
  -- The profile that agrees with `t` below `m` and with `s` from `m` on.
  let f : ℕ → Fin N → Bool := fun m j => if (j : ℕ) < m then t j else s j
  have hf0 : f 0 = s := funext fun j => by simp [f]
  have hfN : f N = t := funext fun j => by simp [f, j.isLt]
  have step : ∀ k < N, 0 < transitionMatrix π e g β (f k) (f (k + 1)) := by
    intro k hk
    by_cases hst : s ⟨k, hk⟩ = t ⟨k, hk⟩
    · have hfk : f (k + 1) = f k := by
        funext j
        simp only [f]
        rcases lt_trichotomy (j : ℕ) k with hj | hj | hj
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · have hjk : j = ⟨k, hk⟩ := Fin.ext hj
          subst hjk
          rw [ite_eq_left (by omega), ite_eq_right (by omega), hst]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hfk]
      exact transitionMatrix_apply_self_pos hN (fun i x => (hg i x).2) _
    · have hfk : f (k + 1) = switchAt (f k) ⟨k, hk⟩ := by
        funext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj
          rw [switchAt, Function.update_self]
          simp only [f, lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
          cases hs : s ⟨k, hk⟩ <;> cases ht : t ⟨k, hk⟩ <;> simp_all
        · rw [switchAt, Function.update_of_ne hj]
          have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          simp only [f]
          by_cases hjlt : (j : ℕ) < k
          · rw [ite_eq_left hjlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hjlt, ite_eq_right (by omega)]
      rw [hfk, transitionMatrix_apply_switchAt]
      exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hN)) (hg _ _).1
  have := pow_apply_pos_of_chain (transitionMatrix_nonneg hg') f N step
  rwa [hf0, hfN] at this

-- Relabelling `A ↔ B` turns the matrix for the payoff function `π` into the one for `π ∘ relabel`.
theorem transitionMatrix_relabel (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (β : ℝ) (s t : Fin N → Bool) :
    transitionMatrix π e g β (relabel s) (relabel t) =
      transitionMatrix (fun u => π (relabel u)) e g β s t := by
  simp only [transitionMatrix, Matrix.of_apply, ← relabel_switchAt,
    EmbeddingLike.apply_eq_iff_eq]

-- At selection intensity `0` the matrix does not depend on the payoff function.
theorem transitionMatrix_beta_zero (π π' : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) : transitionMatrix π e g 0 = transitionMatrix π' e g 0 := by
  simp only [transitionMatrix, zero_mul]

end Transition

/-! ### The average abundance -/

-- For `N ≥ 1` and weights of total `1`, relabelling `A ↔ B` turns `⟨x_A⟩` into `1 - ⟨x_A⟩`.
theorem averageAbundance_comp_relabel (hN : 0 < N) {κ : (Fin N → Bool) → ℝ}
    (hκ : ∑ s, κ s = 1) : averageAbundance (κ ∘ relabel) = 1 - averageAbundance κ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hcard : ∀ s : Fin N → Bool, ((#{i | relabel s i} : ℕ) : ℝ) = N - #{i | s i} := by
    intro s
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (p := fun i => s i = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
    simp only [relabel_apply, Bool.not_eq_true']
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  unfold averageAbundance
  calc ∑ s, (κ ∘ relabel) s * ((#{i | s i} : ℝ) / N)
      = ∑ s, κ (relabel (relabel s)) * ((#{i | relabel s i} : ℝ) / N) :=
        (Equiv.sum_comp relabel fun s => (κ ∘ relabel) s * ((#{i | s i} : ℝ) / N)).symm
    _ = ∑ s, κ s * ((N - #{i | s i}) / N) := by
        simp only [relabel_relabel, hcard]
    _ = 1 - ∑ s, κ s * ((#{i | s i} : ℝ) / N) := by
        simp only [sub_div, div_self hN', mul_sub, mul_one, sum_sub_distrib, hκ]

/-! ### Equal abundance -/

/-- **Aspiration dynamics gives abundance one half without selection or payoff differences.**
Let `N ≥ 1` individuals sit on a regular network `G` of degree `d - 1` (with `d - 1` truncated at
`0`), let `a k` and `b k` be the payoff entries of the `d`-player game, `e i` the aspirations,
`g i : ℝ → (0, 1)` the decision functions and `β` any real selection intensity, and let `P` be the
transition matrix `transitionMatrix (payoff G a b) e g β` of the aspiration dynamics. Then:

* `P` is a stochastic matrix;
* every profile `s` has `0 < P s s < 1`: no state is absorbing, and the chain is aperiodic;
* `P` is irreducible and primitive (`Matrix.IsIrreducible`, `Matrix.IsPrimitive`: some power of
  `P` has all entries positive), so the chain is ergodic;
* the chain has exactly one stationary distribution `κ` (`κ ≥ 0`, `∑_s κ s = 1`, `κ P = κ`);
* for it, the average abundance `⟨x_A⟩ = averageAbundance κ` of `A` is `1/2` if `β = 0`, and it
  is `1/2` if all payoff entries are equal, `a k = b k = h` for every `k ≤ d - 1`.

Each part holds for all aspirations and all decision functions with values in `(0, 1)`. The source
takes `β ≥ 0` and, for the abundance, assumes `g_i(0) > 0`, which follows from
`g_i : ℝ → (0, 1)`.

Source: B. Wu and L. Zhou, PLoS Comput. Biol. 14(9) (2018), e1006035. Its Models section states
the model, that the chain has no absorbing state and is ergodic, and `⟨x_A⟩`; its subsection "An
equivalent condition that strategy A is favored" states `⟨x_A⟩ = 1/2` for `β = 0`, and its
Lemma 2 the equal-payoff case, both proved in S1 File through the two-state chain of each
individual. The proofs of stochasticity, ergodicity and uniqueness, and the proofs of both
abundance statements by relabelling `A ↔ B`, are derived here. -/
theorem averageAbundance_eq_half (hN : 0 < N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsRegularOfDegree (d - 1)) (a b : ℕ → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (β : ℝ) :
    transitionMatrix (payoff G a b) e g β ∈ rowStochastic ℝ (Fin N → Bool) ∧
      (∀ s, 0 < transitionMatrix (payoff G a b) e g β s s ∧
        transitionMatrix (payoff G a b) e g β s s < 1) ∧
      (transitionMatrix (payoff G a b) e g β).IsIrreducible ∧
      (transitionMatrix (payoff G a b) e g β).IsPrimitive ∧
      (∃! κ : (Fin N → Bool) → ℝ, (∀ s, 0 ≤ κ s) ∧ ∑ s, κ s = 1 ∧
        κ ᵥ* transitionMatrix (payoff G a b) e g β = κ) ∧
      ∀ κ : (Fin N → Bool) → ℝ, (∀ s, 0 ≤ κ s) → ∑ s, κ s = 1 →
        κ ᵥ* transitionMatrix (payoff G a b) e g β = κ →
        (β = 0 → averageAbundance κ = 1 / 2) ∧
        ∀ h : ℝ, (∀ k ≤ d - 1, a k = h ∧ b k = h) → averageAbundance κ = 1 / 2 := by
  have hg' : ∀ i x, g i x ∈ Set.Icc 0 1 := fun i x => Set.Ioo_subset_Icc_self (hg i x)
  have hstoch := transitionMatrix_mem_rowStochastic (π := payoff G a b) (e := e) (β := β) hN hg'
  have hprim := isPrimitive_transitionMatrix (π := payoff G a b) (e := e) (β := β) hN hg
  -- A stationary distribution of a chain invariant under `relabel` has abundance one half.
  have key : ∀ κ : (Fin N → Bool) → ℝ, (∀ s, 0 ≤ κ s) → ∑ s, κ s = 1 →
      κ ᵥ* transitionMatrix (payoff G a b) e g β = κ →
      (transitionMatrix (payoff G a b) e g β).submatrix relabel relabel =
        transitionMatrix (payoff G a b) e g β → averageAbundance κ = 1 / 2 := by
    intro κ hκ0 hκ1 hκP hsym
    have hκ1' : ∑ s, (κ ∘ relabel) s = 1 := by
      rw [← hκ1]
      exact Equiv.sum_comp relabel κ
    have hκP' : (κ ∘ relabel) ᵥ* transitionMatrix (payoff G a b) e g β = κ ∘ relabel := by
      conv_lhs => rw [← hsym]
      rw [submatrix_vecMul_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
        hκP]
    have heq : κ = κ ∘ relabel := stationary_unique hstoch hprim hκ0 hκ1 hκP hκ1' hκP'
    have habund := averageAbundance_comp_relabel hN hκ1
    rw [← heq] at habund
    linarith
  refine ⟨hstoch, fun s => ⟨transitionMatrix_apply_self_pos hN (fun i x => (hg i x).2) s,
    transitionMatrix_apply_self_lt_one hN (fun i x => (hg i x).1) s⟩, hprim.isIrreducible,
    hprim, ?_, fun κ hκ0 hκ1 hκP => ⟨fun hβ => key κ hκ0 hκ1 hκP ?_,
      fun h hab => key κ hκ0 hκ1 hκP ?_⟩⟩
  · obtain ⟨κ, hκ0, hκ1, hκP⟩ := exists_stationary hstoch
    exact ⟨κ, ⟨hκ0, hκ1, hκP⟩, fun κ' hκ' =>
      (stationary_unique hstoch hprim hκ0 hκ1 hκP hκ'.2.1 hκ'.2.2).symm⟩
  · subst hβ
    ext s t
    rw [submatrix_apply, transitionMatrix_relabel, transitionMatrix_beta_zero]
  · have hπ : (fun u => payoff G a b (relabel u)) = payoff G a b :=
      funext fun u => funext fun i => by
        rw [payoff_eq_of_forall_le G hG hab, payoff_eq_of_forall_le G hG hab]
    ext s t
    rw [submatrix_apply, transitionMatrix_relabel, hπ]

end Domains.Biology.Ecology.AspirationDynamics
