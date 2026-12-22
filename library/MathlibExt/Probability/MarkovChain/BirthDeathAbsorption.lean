/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import MathlibExt.Probability.MarkovChain.AbsorptionTimes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Absorption times of birth–death chains

A birth–death chain on `{0, 1, …, N}` moves from `i` up to `i + 1` with probability `a i`, down to
`i - 1` with probability `b i`, and stays at `i` otherwise (`BirthDeathChain.prob`); here the
endpoints `0` and `N` absorb (`a 0 = b 0 = a N = b N = 0`) and `a i, b i > 0` at the interior
states `0 < i < N`. With

* `ρ k = ∏_{m=1}^{k} b m / a m` (`BirthDeathChain.rho`) and the scale function
  `S i = ∑_{k < i} ρ k` (`BirthDeathChain.scale`),

the first-step (Poisson) equation `u i = f i + a i u (i + 1) + b i u (i - 1) + (1 - a i - b i) u i`
at the interior states, with `u 0 = u N = 0`, is solved by the potential

`u i = ((S N - S i) ∑_{j=1}^{i} S j w j + S i ∑_{j=i+1}^{N-1} (S N - S j) w j) / S N`,
`w j = f j / (a j ρ j)` (`BirthDeathChain.potential`, `BirthDeathChain.potential_poisson`),

that is, `u i = ∑_{j=1}^{N-1} G(i, j) f j` with the Green function
`G(i, j) = S (min i j) (S N - S (max i j)) / (S N a j ρ j)`.

When absorption is certain, the probability of absorption at `N` from `i` is `S i / S N`
(`BirthDeathChain.tendsto_matPow_last`; Durrett, Theorem 5.3.10, for the exit probabilities of a
birth–death chain), the mean absorption time is the potential of `f = 1`
(`BirthDeathChain.meanAbsorptionTime_eq_potential`), and the mean absorption times conditioned on
absorption at `N` and at `0` are the potentials of `f = S / S N` and `f = 1 - S / S N` divided by
the corresponding absorption probabilities (`BirthDeathChain.condMeanAbsorptionTime_last_eq`,
`BirthDeathChain.condMeanAbsorptionTime_zero_eq`). In particular the mean absorption time from `1`
conditioned on absorption at `N` equals the mean absorption time from `N - 1` conditioned on
absorption at `0` (`BirthDeathChain.condMeanAbsorptionTime_one_last_eq`), the symmetry of
conditional fixation times of Taylor, Iwasa and Nowak.

## Main results

* `BirthDeathChain.potential_poisson`: the potential solves the first-step equation.
* `BirthDeathChain.tendsto_matPow_last`: the absorption probability at `N` is `S i / S N`.
* `BirthDeathChain.meanAbsorptionTime_eq_potential`,
  `BirthDeathChain.condMeanAbsorptionTime_last_eq`,
  `BirthDeathChain.condMeanAbsorptionTime_zero_eq`: the mean absorption times.
* `BirthDeathChain.condMeanAbsorptionTime_one_last_eq`: the symmetry of conditional absorption
  times from the states next to the endpoints.
* `BirthDeathChain.of_prob_mem_rowStochastic`, `BirthDeathChain.exists_pow_apply_pos_last` and
  `BirthDeathChain.tendsto_pow_apply_last`: the chain as the matrix `Matrix.of (prob a b N)`, its
  reachability of the top state, and its absorption probability `S i / S N` there, which needs
  no hypothesis of certain absorption.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Theorem 5.3.10.
* C. Taylor, Y. Iwasa and M. A. Nowak, *A symmetry of fixation times in evolutionary dynamics*,
  J. Theor. Biol. 243 (2006), 245–251.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace MathlibExt.Probability.BirthDeathChain

variable (a b : ℕ → ℝ)

/-- **Ratio products of a birth–death chain.** For up-step probabilities `a` and down-step
probabilities `b`, `ρ k = ∏_{m=1}^{k} b m / a m`, with `ρ 0 = 1`. -/
noncomputable def rho (k : ℕ) : ℝ :=
  ∏ m ∈ range k, b (m + 1) / a (m + 1)

/-- **Scale function of a birth–death chain.** For up-step probabilities `a` and down-step
probabilities `b`, `S i = ∑_{k < i} ρ k`, where `ρ k = ∏_{m=1}^{k} b m / a m`; so `S 0 = 0` and
`S (i + 1) - S i = ρ i`. -/
noncomputable def scale (i : ℕ) : ℝ :=
  ∑ k ∈ range i, rho a b k

/-- **Transition probabilities of a birth–death chain.** On the states `{0, …, N}`, from `i` the
chain moves to `i + 1` with probability `a i`, to `i - 1` with probability `b i`, stays at `i`
with probability `1 - a i - b i`, and moves nowhere else; a step that would leave `{0, …, N}`
(down from `0`, up from `N`) is dropped. -/
noncomputable def prob (N : ℕ) (i j : Fin (N + 1)) : ℝ :=
  if (j : ℕ) = i + 1 then a i
  else if (j : ℕ) + 1 = i then b i
  else if j = i then 1 - a i - b i
  else 0

/-- **Potential of a birth–death chain.** For up-step probabilities `a`, down-step probabilities
`b`, a number of states `N + 1` and a reward `f`, with `S` the scale function, `ρ` the ratio
products and `w j = f j / (a j ρ j)`,
`u i = ((S N - S i) ∑_{j=1}^{i} S j w j + S i ∑_{j=i+1}^{N-1} (S N - S j) w j) / S N`. -/
noncomputable def potential (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((scale a b N - scale a b i) * ∑ j ∈ Ico 1 (i + 1), scale a b j * (f j / (a j * rho a b j)) +
    scale a b i * ∑ j ∈ Ico (i + 1) N, (scale a b N - scale a b j) * (f j / (a j * rho a b j))) /
    scale a b N

theorem rho_zero : rho a b 0 = 1 := by simp [rho]

theorem rho_succ (k : ℕ) : rho a b (k + 1) = rho a b k * (b (k + 1) / a (k + 1)) := by
  unfold rho
  rw [prod_range_succ]

theorem scale_zero : scale a b 0 = 0 := by simp [scale]

theorem scale_one : scale a b 1 = 1 := by simp [scale, rho_zero]

theorem scale_succ (i : ℕ) : scale a b (i + 1) = scale a b i + rho a b i := by
  simp [scale, sum_range_succ]

variable {a b}

-- **Positivity of the ratio products.** If `a m > 0` and `b m > 0` for `0 < m < N`, then
-- `ρ k > 0` for every `k < N`.
theorem rho_pos {N : ℕ} (hab : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m) {k : ℕ} (hk : k < N) :
    0 < rho a b k := by
  induction k with
  | zero => simp [rho_zero]
  | succ k ih =>
    rw [rho_succ]
    obtain ⟨ha, hb⟩ := hab (k + 1) (by omega) hk
    exact mul_pos (ih (by omega)) (div_pos hb ha)

-- **Positivity of the scale function.** If `a m > 0` and `b m > 0` for `0 < m < N`, then
-- `S i > 0` for `0 < i ≤ N`.
theorem scale_pos {N : ℕ} (hab : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m) {i : ℕ} (hi0 : 0 < i)
    (hiN : i ≤ N) : 0 < scale a b i := by
  unfold scale
  refine sum_pos (fun k hk => rho_pos hab (by simp at hk; omega)) ⟨0, by simp; omega⟩

-- **Monotonicity of the scale function.** If `a m > 0` and `b m > 0` for `0 < m < N`, then
-- `S i < S j` for `i < j ≤ N`.
theorem scale_lt_scale {N : ℕ} (hab : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m) {i j : ℕ}
    (hij : i < j) (hjN : j ≤ N) : scale a b i < scale a b j := by
  unfold scale
  rw [← sum_range_add_sum_Ico _ hij.le]
  have : 0 < ∑ k ∈ Ico i j, rho a b k :=
    sum_pos (fun k hk => rho_pos hab (by simp at hk; omega)) ⟨i, by simp; omega⟩
  linarith

-- One step of the potential: `u (i + 1) - u i = ρ i (B i - A i) / S N`.
private theorem potential_succ_sub {N : ℕ} (f : ℕ → ℝ) {i : ℕ} (hi : i < N)
    (hS : scale a b N ≠ 0) :
    potential a b N f (i + 1) - potential a b N f i = rho a b i *
      (∑ j ∈ Ico (i + 1) N, (scale a b N - scale a b j) * (f j / (a j * rho a b j)) -
        ∑ j ∈ Ico 1 (i + 1), scale a b j * (f j / (a j * rho a b j))) / scale a b N := by
  set S := scale a b
  set w : ℕ → ℝ := fun j => f j / (a j * rho a b j)
  have hA : ∑ j ∈ Ico 1 (i + 1 + 1), S j * w j = ∑ j ∈ Ico 1 (i + 1), S j * w j +
      S (i + 1) * w (i + 1) := sum_Ico_succ_top (by omega) _
  have hB : ∑ j ∈ Ico (i + 1) N, (S N - S j) * w j = (S N - S (i + 1)) * w (i + 1) +
      ∑ j ∈ Ico (i + 1 + 1) N, (S N - S j) * w j := by
    rcases Nat.lt_or_ge (i + 1) N with h | h
    · exact sum_eq_sum_Ico_succ_bot h _
    · have hN : i + 1 = N := by omega
      subst hN
      simp
  have hS1 : S (i + 1) = S i + rho a b i := scale_succ a b i
  unfold potential
  change ((S N - S (i + 1)) * ∑ j ∈ Ico 1 (i + 1 + 1), S j * w j +
      S (i + 1) * ∑ j ∈ Ico (i + 1 + 1) N, (S N - S j) * w j) / S N -
    ((S N - S i) * ∑ j ∈ Ico 1 (i + 1), S j * w j +
      S i * ∑ j ∈ Ico (i + 1) N, (S N - S j) * w j) / S N =
    rho a b i * (∑ j ∈ Ico (i + 1) N, (S N - S j) * w j - ∑ j ∈ Ico 1 (i + 1), S j * w j) / S N
  rw [hA, hB, hS1]
  field_simp
  ring

-- **The potential vanishes at `0`.**
theorem potential_zero (N : ℕ) (f : ℕ → ℝ) : potential a b N f 0 = 0 := by
  simp [potential, scale_zero]

-- **The potential vanishes at `N`.**
theorem potential_self (N : ℕ) (f : ℕ → ℝ) : potential a b N f N = 0 := by
  simp [potential]

-- **The potential solves the first-step equation.** Let `a m > 0` and `b m > 0` for
-- `0 < m < N`, and let `f` be a reward. Then `u = potential a b N f` satisfies, at every state
-- `0 < i < N`, `a i (u (i + 1) - u i) - b i (u i - u (i - 1)) = -f i`, that is,
-- `u i = f i + a i u (i + 1) + b i u (i - 1) + (1 - a i - b i) u i`.
theorem potential_poisson {N : ℕ} (hab : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m)
    (f : ℕ → ℝ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    a i * (potential a b N f (i + 1) - potential a b N f i) -
      b i * (potential a b N f i - potential a b N f (i - 1)) = -f i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hS : scale a b N ≠ 0 := (scale_pos hab (by omega) le_rfl).ne'
  have h1 := potential_succ_sub f (a := a) (b := b) hiN hS
  have h0 := potential_succ_sub f (a := a) (b := b) (i := k) (by omega) hS
  rw [Nat.add_sub_cancel, h1, h0]
  obtain ⟨ha, hb⟩ := hab (k + 1) hi0 hiN
  have hρk := rho_pos hab (k := k) (by omega)
  have hρ : rho a b (k + 1) = rho a b k * (b (k + 1) / a (k + 1)) := rho_succ a b k
  set S := scale a b
  set w : ℕ → ℝ := fun j => f j / (a j * rho a b j)
  have hA : ∑ j ∈ Ico 1 (k + 1 + 1), S j * w j = ∑ j ∈ Ico 1 (k + 1), S j * w j +
      S (k + 1) * w (k + 1) := sum_Ico_succ_top (by omega) _
  have hB : ∑ j ∈ Ico (k + 1) N, (S N - S j) * w j = (S N - S (k + 1)) * w (k + 1) +
      ∑ j ∈ Ico (k + 1 + 1) N, (S N - S j) * w j := sum_eq_sum_Ico_succ_bot hiN _
  change a (k + 1) * (rho a b (k + 1) * (∑ j ∈ Ico (k + 1 + 1) N, (S N - S j) * w j -
      ∑ j ∈ Ico 1 (k + 1 + 1), S j * w j) / S N) -
    b (k + 1) * (rho a b k * (∑ j ∈ Ico (k + 1) N, (S N - S j) * w j -
      ∑ j ∈ Ico 1 (k + 1), S j * w j) / S N) = -f (k + 1)
  rw [hA, hB]
  have hw : w (k + 1) = f (k + 1) / (a (k + 1) * rho a b (k + 1)) := rfl
  rw [hw, hρ]
  field_simp
  ring

-- **One step of a birth–death chain.** For an interior state `0 < i < N` and a function `u` on
-- `ℕ`, `∑_j P(i, j) u j = a i u (i + 1) + b i u (i - 1) + (1 - a i - b i) u i` for the transition
-- probabilities `P = prob a b N`.
theorem sum_prob_mul {N : ℕ} (i : Fin (N + 1)) (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N)
    (u : ℕ → ℝ) :
    ∑ j, prob a b N i j * u j = a i * u (i + 1) + b i * u (i - 1) + (1 - a i - b i) * u i := by
  have key : ∀ j : Fin (N + 1), prob a b N i j * u j =
      (if (j : ℕ) = i + 1 then a i * u (i + 1) else 0)
      + (if (j : ℕ) = i - 1 then b i * u (i - 1) else 0)
      + (if (j : ℕ) = i then (1 - a i - b i) * u i else 0) := by
    intro j
    unfold prob
    simp only [Fin.ext_iff]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> first
      | omega
      | (have hj : (j : ℕ) = i - 1 := by omega
         simp [hj])
      | simp_all
  have hsum : ∀ (c : ℕ) (x : ℝ), (∑ j : Fin (N + 1), if (j : ℕ) = c then x else 0) =
      if c < N + 1 then x else 0 := fun c x => by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = c then x else 0), sum_ite_eq']
    simp only [mem_range]
  rw [sum_congr rfl fun j _ => key j, sum_add_distrib, sum_add_distrib]
  simp only [hsum, show (i : ℕ) + 1 < N + 1 by omega, show (i : ℕ) - 1 < N + 1 by omega,
    show (i : ℕ) < N + 1 by omega, ite_true]

-- **The endpoint `0` absorbs.** If `a 0 = b 0 = 0`, then `prob a b N 0 j` is `1` for `j = 0`
-- and `0` otherwise.
theorem prob_zero {N : ℕ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (j : Fin (N + 1)) :
    prob a b N 0 j = if j = 0 then 1 else 0 := by
  unfold prob
  by_cases hj : j = 0
  · subst hj; simp [ha0, hb0]
  · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [ha0, hj, hj']

-- **The endpoint `N` absorbs.** If `a N = b N = 0`, then `prob a b N N j` is `1` for `j = N`
-- and `0` otherwise.
theorem prob_last {N : ℕ} (haN : a N = 0) (hbN : b N = 0) (j : Fin (N + 1)) :
    prob a b N (Fin.last N) j = if j = Fin.last N then 1 else 0 := by
  unfold prob
  have hj1 : (j : ℕ) ≠ N + 1 := by omega
  by_cases hj : j = Fin.last N
  · subst hj; simp [haN, hbN]
  · have hj' : (j : ℕ) ≠ N := fun h => hj (Fin.ext h)
    simp [hbN, hj, hj1]

/-- Hypotheses on a stochastic matrix `P` on `{0, …, N}` that make it the birth–death chain with
up-step probabilities `a` and down-step probabilities `b`, positive at the interior states, with
absorbing endpoints, from which absorption is certain. -/
structure IsAbsorbingBirthDeath {N : ℕ} (P : StochasticMatrix N) (a b : ℕ → ℝ) : Prop where
  prob_eq : P.prob = prob a b N
  pos : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m
  a_zero : a 0 = 0
  b_zero : b 0 = 0
  a_last : a N = 0
  b_last : b N = 0
  absorption : ∀ i, Tendsto (fun t => P.matPow t i 0 + P.matPow t i (Fin.last N)) atTop (𝓝 1)

namespace IsAbsorbingBirthDeath

variable {N : ℕ} {P : StochasticMatrix N} (h : IsAbsorbingBirthDeath P a b)
include h

theorem isAbsorbing_zero : P.IsAbsorbing 0 := fun j => by
  rw [h.prob_eq, prob_zero h.a_zero h.b_zero]

theorem isAbsorbing_last : P.IsAbsorbing (Fin.last N) := fun j => by
  rw [h.prob_eq, prob_last h.a_last h.b_last]

-- The first-step equation of a function on `ℕ` at an interior state, in terms of `P`.
theorem poisson_of {u f : ℕ → ℝ} {i : Fin (N + 1)} (hi0 : i ≠ 0) (hiN : i ≠ Fin.last N)
    (hu : a i * (u (i + 1) - u i) - b i * (u i - u (i - 1)) = -f i) :
    u i = f i + ∑ k, P.prob i k * u k := by
  have hi0' : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
  have hiN' : (i : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) fun h => hiN (Fin.ext h)
  rw [h.prob_eq, sum_prob_mul i hi0' hiN' u]
  linarith

end IsAbsorbingBirthDeath

/-- **Absorption probability at `N`.** For a birth–death chain `P` on `{0, …, N}`, `N ≠ 0`, with
up- and down-step probabilities `a`, `b` positive at the interior states, absorbing endpoints and
certain absorption, the probability `P^t(i, N)` of absorption at `N` by time `t` tends to
`S i / S N` as `t → ∞`, for every state `i`. -/
theorem tendsto_matPow_last {N : ℕ} (hN : N ≠ 0) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) (i : Fin (N + 1)) :
    Tendsto (fun t => P.matPow t i (Fin.last N)) atTop
      (𝓝 (scale a b i / scale a b N)) := by
  classical
  have hS : 0 < scale a b N := scale_pos h.pos (Nat.pos_of_ne_zero hN) le_rfl
  set hh : Fin (N + 1) → ℝ := fun j => scale a b j / scale a b N
  -- `hh` is harmonic.
  have hharm : ∀ j, hh j = ∑ k, P.prob j k * hh k := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rw [h.isAbsorbing_zero.sum_prob_mul]
    by_cases hjN : j = Fin.last N
    · subst hjN; rw [h.isAbsorbing_last.sum_prob_mul]
    have := h.poisson_of (u := fun n => scale a b n / scale a b N) (f := fun _ => 0) hj0 hjN ?_
    · simpa using this
    have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
    have hjN' : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => hjN (Fin.ext h)
    obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨ha, hb⟩ := h.pos (k + 1) (by omega) (by omega)
    have hρ := rho_succ a b k
    simp only [hk, Nat.add_sub_cancel, scale_succ]
    rw [hρ]
    field_simp
    ring
  have hpow : ∀ t j, hh j = ∑ k, P.matPow t j k * hh k := by
    intro t
    induction t with
    | zero => intro j; simp [StochasticMatrix.matPow]
    | succ t ih =>
      intro j
      rw [hharm j]
      simp only [StochasticMatrix.matPow, sum_mul, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← mul_sum, ← ih k]
  -- `hh` with its value at `N` removed vanishes at both endpoints.
  set g : Fin (N + 1) → ℝ := fun j => if j = Fin.last N then 0 else hh j
  have hg0 : g 0 = 0 := by
    have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := by
      intro h0; exact hN (by simpa using (congrArg Fin.val h0).symm)
    simp [g, hh, h0N, scale_zero]
  have hgN : g (Fin.last N) = 0 := by simp [g]
  have hlim := StochasticMatrix.tendsto_sum_matPow_mul_zero P hN hg0 hgN (h.absorption i)
  have hval : hh (Fin.last N) = 1 := by simp [hh, hS.ne']
  have heq : ∀ t, ∑ j, P.matPow t i j * g j = hh i - P.matPow t i (Fin.last N) := by
    intro t
    rw [hpow t i]
    have : ∀ j, P.matPow t i j * g j = P.matPow t i j * hh j -
        (if j = Fin.last N then P.matPow t i j else 0) := by
      intro j
      by_cases hj : j = Fin.last N
      · subst hj; simp [g, hval]
      · simp [g, hj]
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have := (tendsto_const_nhds (x := hh i)).sub hlim
  simp only [heq, sub_zero, sub_sub_cancel] at this
  exact this

/-- **Mean absorption time of a birth–death chain.** For a birth–death chain `P` on
`{0, …, N}`, `N ≠ 0`, with up- and down-step probabilities `a`, `b` positive at the interior
states, absorbing endpoints and certain absorption, the mean absorption time from every state `i`
is `potential a b N 1 i`. -/
theorem meanAbsorptionTime_eq_potential {N : ℕ} (hN : N ≠ 0) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) (i : Fin (N + 1)) :
    P.meanAbsorptionTime i = potential a b N (fun _ => 1) i := by
  refine P.meanAbsorptionTime_eq hN h.isAbsorbing_zero h.isAbsorbing_last h.absorption
    (u := fun j => potential a b N (fun _ => 1) j) ?_ ?_ ?_ i
  · exact potential_zero N _
  · exact potential_self N _
  · intro j hj0 hjN
    have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
    have hjN' : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => hjN (Fin.ext h)
    exact h.poisson_of hj0 hjN (potential_poisson h.pos _ hj0' hjN')

/-- **Mean absorption time conditioned on absorption at `N`.** For a birth–death chain `P` on
`{0, …, N}`, `N ≠ 0`, with up- and down-step probabilities `a`, `b` positive at the interior
states, absorbing endpoints and certain absorption, and every state `0 < i ≤ N`, the mean
absorption time from `i` conditioned on absorption at `N` is `potential a b N h i / h i`, where
`h j = S j / S N` is the absorption probability at `N` from `j`. -/
theorem condMeanAbsorptionTime_last_eq {N : ℕ} (hN : N ≠ 0) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) {i : Fin (N + 1)} (hi : i ≠ 0) :
    P.condMeanAbsorptionTime i (Fin.last N) =
      potential a b N (fun j => scale a b j / scale a b N) i /
        (scale a b i / scale a b N) := by
  have h0N : Fin.last N ≠ 0 := by
    intro h0; exact hN (by simpa using congrArg Fin.val h0)
  have hS : 0 < scale a b N := scale_pos h.pos (Nat.pos_of_ne_zero hN) le_rfl
  refine P.condMeanAbsorptionTime_eq h0N h.isAbsorbing_last h.isAbsorbing_zero
    (fun j => by simpa [add_comm] using h.absorption j) (tendsto_matPow_last hN h)
    (θ := fun j => potential a b N (fun j => scale a b j / scale a b N) j)
    (potential_self N _) (potential_zero N _) ?_ ?_
  · intro j hjN hj0
    have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
    have hjN' : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => hjN (Fin.ext h)
    exact h.poisson_of hj0 hjN (potential_poisson h.pos _ hj0' hjN')
  · have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    exact (div_pos (scale_pos h.pos hi0 (Nat.lt_succ_iff.1 i.2)) hS).ne'

/-- **Mean absorption time conditioned on absorption at `0`.** For a birth–death chain `P` on
`{0, …, N}`, `N ≠ 0`, with up- and down-step probabilities `a`, `b` positive at the interior
states, absorbing endpoints and certain absorption, and every state `0 ≤ i < N`, the mean
absorption time from `i` conditioned on absorption at `0` is
`potential a b N (1 - h) i / (1 - h i)`, where `h j = S j / S N`, so that `1 - h j` is the
absorption probability at `0` from `j`. -/
theorem condMeanAbsorptionTime_zero_eq {N : ℕ} (hN : N ≠ 0) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) {i : Fin (N + 1)} (hi : i ≠ Fin.last N) :
    P.condMeanAbsorptionTime i 0 =
      potential a b N (fun j => 1 - scale a b j / scale a b N) i /
        (1 - scale a b i / scale a b N) := by
  have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h0; exact hN (by simpa using (congrArg Fin.val h0).symm)
  have hS : 0 < scale a b N := scale_pos h.pos (Nat.pos_of_ne_zero hN) le_rfl
  have hπ : ∀ j, Tendsto (fun t => P.matPow t j 0) atTop
      (𝓝 (1 - scale a b j / scale a b N)) := by
    intro j
    have := (h.absorption j).sub (tendsto_matPow_last hN h j)
    simpa using this
  refine P.condMeanAbsorptionTime_eq h0N h.isAbsorbing_zero h.isAbsorbing_last h.absorption hπ
    (θ := fun j => potential a b N (fun j => 1 - scale a b j / scale a b N) j)
    (potential_zero N _) (potential_self N _) ?_ ?_
  · intro j hj0 hjN
    have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
    have hjN' : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => hjN (Fin.ext h)
    exact h.poisson_of hj0 hjN (potential_poisson h.pos _ hj0' hjN')
  · have hiN : (i : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) fun h => hi (Fin.ext h)
    have := scale_lt_scale h.pos hiN le_rfl
    have : scale a b i / scale a b N < 1 := (div_lt_one hS).2 this
    linarith

-- **The potential at `1`.** For `1 < N`, with `S 1 = 1`,
-- `potential a b N f 1 = ∑_{j=1}^{N-1} (S N - S j) w j / S N`, `w j = f j / (a j ρ j)`.
theorem potential_one {N : ℕ} (hN : 1 < N) (f : ℕ → ℝ) :
    potential a b N f 1 = (∑ j ∈ Ico 1 N, (scale a b N - scale a b j) *
      (f j / (a j * rho a b j))) / scale a b N := by
  unfold potential
  rw [sum_eq_sum_Ico_succ_bot hN]
  simp [scale_one]

-- **The potential at `N - 1`.** For `1 ≤ N`,
-- `potential a b N f (N - 1) = (S N - S (N - 1)) ∑_{j=1}^{N-1} S j w j / S N`,
-- `w j = f j / (a j ρ j)`.
theorem potential_pred {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    potential a b N f (N - 1) = (scale a b N - scale a b (N - 1)) *
      (∑ j ∈ Ico 1 N, scale a b j * (f j / (a j * rho a b j))) / scale a b N := by
  unfold potential
  rw [show N - 1 + 1 = N by omega]
  simp

-- **Mean absorption time from `1`.** For a birth–death chain `P` on `{0, …, N}`, `N ≥ 2`, with
-- up- and down-step probabilities `a`, `b` positive at the interior states, absorbing endpoints and
-- certain absorption, the mean absorption time from `1` is
-- `∑_{j=1}^{N-1} (S N - S j) / (S N a j ρ j)`.
theorem meanAbsorptionTime_one_eq_sum {N : ℕ} (hN : 2 ≤ N) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) :
    P.meanAbsorptionTime ⟨1, by omega⟩ =
      ∑ j ∈ Ico 1 N, (scale a b N - scale a b j) / (scale a b N * (a j * rho a b j)) := by
  rw [meanAbsorptionTime_eq_potential (by omega) h]
  simp only
  rw [potential_one (by omega), sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

-- **Mean conditional absorption time from `1`.** For a birth–death chain `P` on `{0, …, N}`,
-- `N ≥ 2`, with up- and down-step probabilities `a`, `b` positive at the interior states, absorbing
-- endpoints and certain absorption, the mean absorption time from `1` conditioned on absorption at
-- `N` is `∑_{j=1}^{N-1} S j (S N - S j) / (S N a j ρ j)`.
theorem condMeanAbsorptionTime_one_last_eq_sum {N : ℕ} (hN : 2 ≤ N) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) :
    P.condMeanAbsorptionTime ⟨1, by omega⟩ (Fin.last N) =
      ∑ j ∈ Ico 1 N, scale a b j * (scale a b N - scale a b j) /
        (scale a b N * (a j * rho a b j)) := by
  have hS : 0 < scale a b N := scale_pos h.pos (by omega) le_rfl
  rw [condMeanAbsorptionTime_last_eq (by omega) h (by simp [Fin.ext_iff])]
  simp only
  rw [potential_one (by omega), scale_one]
  have hfrac : ∀ X : ℝ, X / scale a b N / (1 / scale a b N) = X := fun X => by
    field_simp
  rw [hfrac]
  refine sum_congr rfl fun j _ => ?_
  rw [div_div]
  ring

/-- **Symmetry of conditional absorption times.** For a birth–death chain `P` on `{0, …, N}`,
`N ≥ 2`, with up- and down-step probabilities `a`, `b` positive at the interior states, absorbing
endpoints and certain absorption, the mean absorption time from `1` conditioned on absorption at
`N` equals the mean absorption time from `N - 1` conditioned on absorption at `0`. -/
theorem condMeanAbsorptionTime_one_last_eq {N : ℕ} (hN : 2 ≤ N) {P : StochasticMatrix N}
    (h : IsAbsorbingBirthDeath P a b) :
    P.condMeanAbsorptionTime ⟨1, by omega⟩ (Fin.last N) =
      P.condMeanAbsorptionTime ⟨N - 1, by omega⟩ 0 := by
  have hN0 : N ≠ 0 := by omega
  have hS : 0 < scale a b N := scale_pos h.pos (by omega) le_rfl
  have hlt : scale a b (N - 1) < scale a b N := scale_lt_scale h.pos (by omega) le_rfl
  rw [condMeanAbsorptionTime_one_last_eq_sum hN h,
    condMeanAbsorptionTime_zero_eq hN0 h (by simp [Fin.ext_iff]; omega)]
  simp only
  rw [potential_pred (by omega)]
  have hne : scale a b N - scale a b (N - 1) ≠ 0 := by linarith
  have hfrac : ∀ X : ℝ, (scale a b N - scale a b (N - 1)) * X / scale a b N /
      (1 - scale a b (N - 1) / scale a b N) = X := fun X => by
    rw [one_sub_div hS.ne']
    field_simp
  rw [hfrac]
  refine sum_congr rfl fun j _ => ?_
  rw [one_sub_div hS.ne', div_div]
  ring

/-! ### The chain as a matrix, and its absorption probability at the top state

`Matrix.of (prob a b N)` is the chain's transition matrix as an ordinary matrix over the states
`{0, …, N}`, rather than as a `StochasticMatrix`. For step probabilities that are nonnegative,
sum to at most `1` and vanish at the endpoints, it is stochastic; when they are also positive at
the interior states, every state but `0` reaches `N`, and, for `N ≠ 0`, the probability of
being at `N` after `n` steps converges to `S i / S N`. This repeats `tendsto_matPow_last`
without its hypothesis of certain absorption, which the maximum principle gives for free here.
-/

section OfProb

variable {N : ℕ}

-- The entries of the chain's matrix are nonnegative when the step probabilities are
-- nonnegative and sum to at most `1` at every state.
theorem of_prob_nonneg (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (i j : Fin (N + 1)) : 0 ≤ Matrix.of (prob a b N) i j := by
  obtain ⟨ha, hb, hab⟩ := hle i (Nat.lt_succ_iff.1 i.2)
  change 0 ≤ prob a b N i j
  unfold prob
  split_ifs
  · exact ha
  · exact hb
  · linarith
  · exact le_rfl

/-- **A birth–death chain is a stochastic matrix.** Let `a` and `b` be step probabilities that
are nonnegative and sum to at most `1` at every state `i ≤ N`, and that vanish at the endpoints,
`a 0 = b 0 = a N = b N = 0`. Then the chain's transition matrix `Matrix.of (prob a b N)` is
row-stochastic.

Source: derived here, from the one-step expectation `BirthDeathChain.sum_prob_mul` at the
interior states and from `BirthDeathChain.prob_zero` and `BirthDeathChain.prob_last` at the
endpoints. -/
theorem of_prob_mem_rowStochastic (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) :
    Matrix.of (prob a b N) ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨of_prob_nonneg hle, fun i => ?_⟩
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  change ∑ j, prob a b N i j = 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [Finset.sum_congr rfl fun j _ => prob_zero ha0 hb0 j]
    simp
  rcases eq_or_lt_of_le hiN with hiN' | hlt
  · obtain rfl : i = Fin.last N := Fin.ext (by simpa using hiN')
    rw [Finset.sum_congr rfl fun j _ => prob_last haN hbN j]
    simp
  · simpa using sum_prob_mul i hi0 hlt (fun _ => 1)

-- When both step probabilities vanish at `0`, that endpoint absorbs: its diagonal entry is `1`.
theorem of_prob_zero_zero (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    Matrix.of (prob a b N) 0 0 = 1 := by
  change prob a b N 0 0 = 1
  rw [prob_zero ha0 hb0]
  simp

-- When both step probabilities vanish at `N`, that endpoint absorbs: its diagonal entry is `1`.
theorem of_prob_last_last (haN : a N = 0) (hbN : b N = 0) :
    Matrix.of (prob a b N) (Fin.last N) (Fin.last N) = 1 := by
  change prob a b N (Fin.last N) (Fin.last N) = 1
  rw [prob_last haN hbN]
  simp

/-- **Every state but `0` reaches the top state.** Let `a` and `b` be step probabilities that are
nonnegative and sum to at most `1` at every state `i ≤ N`, with `a` positive at the interior
states, `0 < a m` for `0 < m < N`. Then from every state `i` with `0 < i` some power of the
chain's matrix has a positive entry at `N`: `0 < (Matrix.of (prob a b N) ^ n) i N` for some
`n`.

Source: derived here, from `Matrix.exists_pow_apply_pos_iff_reflTransGen` and the up-steps
`i → i + 1`, which have positive probability at the interior states; the argument is the one of
`Domains.Biology.Ecology.BdDbMoran.exists_pow_pos_univ`, which walks to the absorbing state one
step at a time. -/
theorem exists_pow_apply_pos_last (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (hpos : ∀ m, 0 < m → m < N → 0 < a m) (i : Fin (N + 1)) (hi : 0 < (i : ℕ)) :
    ∃ n, 0 < (Matrix.of (prob a b N) ^ n) i (Fin.last N) := by
  rw [Matrix.exists_pow_apply_pos_iff_reflTransGen (of_prob_nonneg hle)]
  suffices key : ∀ k, ∀ i : Fin (N + 1), (i : ℕ) + k = N → 0 < (i : ℕ) →
      Relation.ReflTransGen (fun x y => 0 < Matrix.of (prob a b N) x y) i (Fin.last N) from
    key (N - (i : ℕ)) i (by omega) hi
  intro k
  induction k with
  | zero =>
    intro i hik _
    obtain rfl : i = Fin.last N := Fin.ext (by simpa using hik)
    exact .refl
  | succ k ih =>
    intro i hik hi0
    have hiN : (i : ℕ) < N := by omega
    have hstep : 0 < Matrix.of (prob a b N) i ⟨(i : ℕ) + 1, by omega⟩ := by
      have hval : prob a b N i ⟨(i : ℕ) + 1, by omega⟩ = a i := by
        unfold prob
        simp
      change 0 < prob a b N i _
      rw [hval]
      exact hpos i hi0 hiN
    exact .head hstep (ih ⟨(i : ℕ) + 1, by omega⟩ (by simp; omega) (by simp))

-- With step probabilities positive at the interior states, the normalized scale function is
-- harmonic at an interior state `0 < i < N`: the first-step equation holds there.
private theorem sum_prob_mul_scale (hpos : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m)
    (i : Fin (N + 1))
    (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N) :
    ∑ j, Matrix.of (prob a b N) i j * (scale a b j / scale a b N) =
      scale a b i / scale a b N := by
  obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = p + 1 := ⟨(i : ℕ) - 1, by omega⟩
  obtain ⟨hai, hbi⟩ := hpos i hi0 hiN
  have hsum := sum_prob_mul (a := a) (b := b) i hi0 hiN (fun n => scale a b n / scale a b N)
  have hstep : a i * (scale a b ((i : ℕ) + 1) - scale a b i) =
      b i * (scale a b i - scale a b ((i : ℕ) - 1)) := by
    have h1 : scale a b ((i : ℕ) + 1) = scale a b i + rho a b i := scale_succ a b _
    have h2 : scale a b (p + 1) = scale a b p + rho a b p := scale_succ a b p
    have hrho : rho a b (p + 1) = rho a b p * (b (p + 1) / a (p + 1)) := rho_succ a b p
    rw [hp] at h1 ⊢
    rw [Nat.add_sub_cancel, h1, h2, hrho, ← hp]
    field_simp
    ring
  change ∑ j, prob a b N i j * (scale a b j / scale a b N) = _
  rw [hsum]
  rcases eq_or_ne (scale a b N) 0 with hz | hz
  · simp [hz]
  · field_simp
    linarith [hstep]

/-- **Absorption probability of a birth–death chain at the top state.** Let `N ≠ 0` and let `a`
and `b` be step probabilities that are nonnegative and sum to at most `1` at every state `i ≤ N`,
that are positive at the interior states and that vanish at the endpoints,
`a 0 = b 0 = a N = b N = 0`. Then for every state `i`, the entry at `N` of the `n`-th power of
the chain's matrix converges, as `n → ∞`, to `S i / S N`, where `S` is the scale function
`BirthDeathChain.scale`. Since the state `N` absorbs, that entry is the probability that the
chain started at `i` has been absorbed at `N` by time `n`, so its limit is the probability of
absorption at `N`.

Source: derived here. `BirthDeathChain.tendsto_matPow_last` is the same limit for the chain as a
`StochasticMatrix`, under the additional hypothesis that absorption at an endpoint is certain;
here the maximum principle `Matrix.limUnder_pow_apply_eq_of_harmonic` needs only that every
state but `0` reaches `N`, as in
`Domains.Biology.Ecology.BdDbMoran.fixationProbFrom_replacementMatrix_eq`. -/
theorem tendsto_pow_apply_last (hN : N ≠ 0)
    (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (hpos : ∀ m, 0 < m → m < N → 0 < a m ∧ 0 < b m) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (haN : a N = 0) (hbN : b N = 0) (i : Fin (N + 1)) :
    Tendsto (fun n => (Matrix.of (prob a b N) ^ n) i (Fin.last N)) atTop
      (𝓝 (scale a b i / scale a b N)) := by
  have hP := of_prob_mem_rowStochastic hle ha0 hb0 haN hbN
  have hzz := of_prob_last_last (a := a) (b := b) (N := N) haN hbN
  have hSN : 0 < scale a b N := scale_pos hpos (Nat.pos_of_ne_zero hN) le_rfl
  have hlim := Matrix.limUnder_pow_apply_eq_of_harmonic hP (B := {0, Fin.last N})
    (by
      rintro x (rfl | rfl)
      · exact of_prob_zero_zero ha0 hb0
      · exact hzz)
    (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      obtain ⟨n, hn⟩ := exists_pow_apply_pos_last hle (fun m hm0 hmN => (hpos m hm0 hmN).1) x
        (Nat.pos_of_ne_zero fun h => hx.1 (Fin.ext h))
      exact ⟨n, Fin.last N, by simp, hn⟩)
    (z := Fin.last N) (by simp) (φ := fun j => scale a b j / scale a b N)
    (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      exact (sum_prob_mul_scale hpos x (Nat.pos_of_ne_zero fun h => hx.1 (Fin.ext h))
        (lt_of_le_of_ne (Nat.lt_succ_iff.1 x.2) fun h => hx.2 (Fin.ext h))).symm)
    (by simp [div_self hSN.ne'])
    (by
      rintro x (rfl | rfl) hx
      · simp [scale_zero]
      · exact absurd rfl hx) i
  have htend := Matrix.tendsto_pow_apply_of_absorbing hP hzz i
  rwa [hlim] at htend

end OfProb

end MathlibExt.Probability.BirthDeathChain
