/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
import MathlibExt.Combinatorics.SimpleGraph.Lattice.PathVisitsRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cover time of the simple random walk on a path

How long does uniform random exploration take to see every state of a corridor? For $L \ge 1$,
consider the discrete-time simple random walk on the path $0, \dots, L$: given the past, the next
state is chosen uniformly among the neighbors of the current state in the path. So an inner state
moves to each of its two neighbors with probability $1/2$, and an end moves inward with probability
$1$. The cover time is the first step by which every state has been seen, the starting state being
seen at step $0$. Started at $x$, its mean is $x(L - x) + L^2$: $L^2$ from an end, and $5L^2/4$ from
the middle when $L$ is even.

* `corridor`, `coverTime`, `corridorLaw`: the transition probabilities of the walk, the cover time
  of a path, and the law of the walk started at a state.
* `lintegral_coverTime`: for $L \ge 1$, the discrete-time simple random walk on the path
  $0, \dots, L$ started at $x$ has a finite mean cover time, equal to $x(L - x) + L^2$.
* `coverTime_bounds`: for $L \ge 1$, the mean cover time of the discrete-time simple random walk on
  the path $0, \dots, L$ started at $x$ lies between $L^2$ and $5L^2/4$, and equals $5L^2/4$ when
  $2x = L$.

**Reading.** For $L \ge 1$, the discrete-time simple random walk on the path $0, \dots, L$ started
at $x$ has mean cover time $L^2 + x(L - x)$. The extra time compared with a start at an end is zero
at either end and positive at every inner state. For even $L$, a start in the middle costs $25\%$
more than a start at an end, and no start costs more.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley
  (1968), ch. XIV.
-/

@[expose] public section

namespace MathlibExt.Probability.CorridorCoverTime

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.FiniteMarkovChain (finiteChainKernel)
open MathlibExt.Probability.MarkovChainPath (shiftPath measurable_shiftPath)

-- the corridor walk as a birth–death chain: inward steps at the ends, uniform moves inside
private lemma birthDeath_prob_eq (L : ℕ) (hL : 1 ≤ L) (v j : Fin (L + 1)) :
    BirthDeathChain.prob (fun v => if v = 0 then 1 else if v = L then 0 else 1 / 2)
      (fun v => if v = 0 then 0 else if v = L then 1 else 1 / 2) L v j =
    if (v : ℕ) = 0 then (if (j : ℕ) = 1 then 1 else 0)
    else if (v : ℕ) = L then (if (j : ℕ) + 1 = L then 1 else 0)
    else (if (j : ℕ) = v + 1 then 1 / 2 else 0) + (if (j : ℕ) + 1 = v then 1 / 2 else 0) := by
  unfold BirthDeathChain.prob
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | norm_num

/-- **The simple random walk on the path $0, \dots, L$.** For $L \ge 1$, the transition
probabilities on the states $0, \dots, L$ that move from $0$ to $1$ and from $L$ to $L - 1$ with
probability $1$, and from an inner state to each of its two neighbors with probability $1/2$. They
are written as a birth–death chain with the up-step probabilities $1$ at $0$, $1/2$ inside and $0$
at $L$, and the down-step probabilities $0$ at $0$, $1/2$ inside and $1$ at $L$.

Source: introduced here as notation. -/
noncomputable def corridor (L : ℕ) (hL : 1 ≤ L) : StochasticMatrix L where
  prob := BirthDeathChain.prob (fun v => if v = 0 then 1 else if v = L then 0 else 1 / 2)
    (fun v => if v = 0 then 0 else if v = L then 1 else 1 / 2) L
  nonneg v j := BirthDeathChain.of_prob_nonneg
    (a := fun v => if v = 0 then (1 : ℝ) else if v = L then 0 else 1 / 2)
    (b := fun v => if v = 0 then (0 : ℝ) else if v = L then 1 else 1 / 2)
    (fun i _ => by split_ifs <;> norm_num) v j
  row_sum v := by
    by_cases h0 : (v : ℕ) = 0
    · have h1 : ∀ j : Fin (L + 1), (j : ℕ) = 1 ↔ (⟨1, by omega⟩ : Fin (L + 1)) = j := fun j => by
        rw [Fin.ext_iff]; exact eq_comm
      simp only [birthDeath_prob_eq L hL, h0, ↓reduceIte, h1, Finset.sum_ite_eq, Finset.mem_univ]
    · by_cases hL' : (v : ℕ) = L
      · have h1 : ∀ j : Fin (L + 1), (j : ℕ) + 1 = L ↔ (⟨L - 1, by omega⟩ : Fin (L + 1)) = j :=
          fun j => by rw [Fin.ext_iff]; simp only; omega
        simp only [birthDeath_prob_eq L hL, hL', show ¬ L = 0 by omega, ↓reduceIte, h1,
          Finset.sum_ite_eq, Finset.mem_univ]
      · have h := BirthDeathChain.sum_prob_mul
          (a := fun v => if v = 0 then (1 : ℝ) else if v = L then 0 else 1 / 2)
          (b := fun v => if v = 0 then (0 : ℝ) else if v = L then 1 else 1 / 2) v (by omega)
          (by omega) fun _ => 1
        simp only [mul_one, h0, hL', ↓reduceIte] at h
        rw [h]
        norm_num

-- the moves of the corridor walk
private lemma corridor_prob {L : ℕ} (hL : 1 ≤ L) (v j : Fin (L + 1)) :
    (corridor L hL).prob v j =
      if (v : ℕ) = 0 then (if (j : ℕ) = 1 then 1 else 0)
      else if (v : ℕ) = L then (if (j : ℕ) + 1 = L then 1 else 0)
      else (if (j : ℕ) = v + 1 then 1 / 2 else 0) + (if (j : ℕ) + 1 = v then 1 / 2 else 0) :=
  birthDeath_prob_eq L hL v j

/-- **Cover time.** For a path $\omega$ of states $0, \dots, L$ in discrete time, the first step $n$
by which every state has appeared among $\omega_0, \dots, \omega_n$, and $\infty$ when some state
never appears.

Source: introduced here as notation. -/
noncomputable def coverTime {L : ℕ} (ω : ℕ → Fin (L + 1)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∀ s, ∃ k ≤ n, ω k = s), (n : ℕ∞)

/-- **Law of the corridor walk.** For $L \ge 1$ and a state $x$, the law on paths of the Markov
chain with the transition probabilities of the corridor walk, started at $x$.

Source: introduced here as notation. -/
noncomputable def corridorLaw (L : ℕ) (hL : 1 ≤ L) (x : Fin (L + 1)) :
    Measure (ℕ → Fin (L + 1)) :=
  markovChainMeasure (finiteChainKernel (corridor L hL)) (Measure.dirac x)

section Proofs

variable {L : ℕ} (hL : 1 ≤ L)

-- one step from the end `0`, weighted by a function of the states
private lemma sum_prob_mul_zero (g : Fin (L + 1) → ℝ) :
    ∑ j, (corridor L hL).prob ⟨0, by omega⟩ j * g j = g ⟨1, by omega⟩ := by
  have h1 : ∀ j : Fin (L + 1), (j : ℕ) = 1 ↔ (⟨1, by omega⟩ : Fin (L + 1)) = j := fun j => by
    rw [Fin.ext_iff]; exact eq_comm
  simp only [corridor_prob hL, ↓reduceIte, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ]

-- one step from the end `L`, weighted by a function of the states
private lemma sum_prob_mul_last (g : Fin (L + 1) → ℝ) :
    ∑ j, (corridor L hL).prob ⟨L, by omega⟩ j * g j = g ⟨L - 1, by omega⟩ := by
  have h1 : ∀ j : Fin (L + 1), (j : ℕ) + 1 = L ↔ (⟨L - 1, by omega⟩ : Fin (L + 1)) = j :=
    fun j => by rw [Fin.ext_iff]; simp only; omega
  simp only [corridor_prob hL, show ¬ L = 0 by omega, ↓reduceIte, h1, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ]

-- one step from an inner state, weighted by a function of the states
private lemma sum_prob_mul_inner (v : Fin (L + 1)) (hi0 : 0 < (v : ℕ)) (hi : (v : ℕ) < L)
    (g : Fin (L + 1) → ℝ) :
    ∑ j, (corridor L hL).prob v j * g j =
      (g ⟨v + 1, by omega⟩ + g ⟨v - 1, by omega⟩) / 2 := by
  set u : ℕ → ℝ := fun k => if h : k < L + 1 then g ⟨k, h⟩ else 0 with hu
  have hg : ∀ j : Fin (L + 1), g j = u j := fun j => by
    change g j = if h : (j : ℕ) < L + 1 then g ⟨j, h⟩ else 0
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have h := BirthDeathChain.sum_prob_mul
    (a := fun v => if v = 0 then (1 : ℝ) else if v = L then 0 else 1 / 2)
    (b := fun v => if v = 0 then (0 : ℝ) else if v = L then 1 else 1 / 2) v hi0 hi u
  simp only [show ¬ (v : ℕ) = 0 by omega, show ¬ (v : ℕ) = L by omega, ↓reduceIte] at h
  change ∑ j, BirthDeathChain.prob
    (fun v : ℕ => if v = 0 then (1 : ℝ) else if v = L then 0 else 1 / 2)
    (fun v : ℕ => if v = 0 then (0 : ℝ) else if v = L then 1 else 1 / 2) L v j * g j = _
  rw [show (g ⟨v + 1, by omega⟩ + g ⟨v - 1, by omega⟩) / 2 = (u (v + 1) + u (v - 1)) / 2 by
    rw [hg, hg]]
  simp only [hg]
  rw [h]
  ring

-- a step towards `L` has probability at least one half
private lemma half_le_prob_up (v : Fin (L + 1)) (hi : (v : ℕ) < L) :
    1 / 2 ≤ (corridor L hL).prob v ⟨v + 1, by omega⟩ := by
  rw [corridor_prob hL]
  by_cases h0 : (v : ℕ) = 0
  · simp only [h0, ↓reduceIte, zero_add]
    norm_num
  · simp only [h0, show ¬ (v : ℕ) = L by omega, ↓reduceIte,
      show ¬ ((v : ℕ) + 1 + 1 = v) by omega]
    norm_num

-- a step towards `0` has probability at least one half
private lemma half_le_prob_down (v : Fin (L + 1)) (hi : 0 < (v : ℕ)) :
    1 / 2 ≤ (corridor L hL).prob v ⟨v - 1, by omega⟩ := by
  rw [corridor_prob hL]
  by_cases hL' : (v : ℕ) = L
  · simp only [hL', show ¬ L = 0 by omega, ↓reduceIte, show L - 1 + 1 = L by omega]
    norm_num
  · simp only [show ¬ (v : ℕ) = 0 by omega, hL', ↓reduceIte,
      show ¬ ((v : ℕ) - 1 = v + 1) by omega, show (v : ℕ) - 1 + 1 = v by omega]
    norm_num

-- from `v`, the walk is at `L` after `L - v` steps with probability at least `2^(v - L)`
private lemma pow_le_matPow_up : ∀ (n v : ℕ) (hin : v + n = L),
    (1 / 2 : ℝ) ^ n ≤ (corridor L hL).matPow n ⟨v, by omega⟩ ⟨L, by omega⟩
  | 0, v, hin => by
    simp only [StochasticMatrix.matPow, pow_zero]
    rw [ite_eq_left_iff.2 (fun h => absurd (Fin.ext (by simp; omega)) h)]
  | n + 1, v, hin => by
    have ih := pow_le_matPow_up n (v + 1) (by omega)
    change (1 / 2 : ℝ) ^ (n + 1) ≤ ∑ k, (corridor L hL).prob ⟨v, by omega⟩ k *
      (corridor L hL).matPow n k ⟨L, by omega⟩
    have hsingle := Finset.single_le_sum (f := fun k =>
      (corridor L hL).prob ⟨v, by omega⟩ k * (corridor L hL).matPow n k ⟨L, by omega⟩)
      (fun k _ => mul_nonneg ((corridor L hL).nonneg _ _)
        (StochasticMatrix.matPow_nonneg _ n k _))
      (Finset.mem_univ (⟨v + 1, by omega⟩ : Fin (L + 1)))
    have hp := half_le_prob_up hL ⟨v, by omega⟩ (by simp; omega)
    simp only at hsingle hp
    calc (1 / 2 : ℝ) ^ (n + 1) = 1 / 2 * (1 / 2) ^ n := by ring
      _ ≤ (corridor L hL).prob ⟨v, by omega⟩ ⟨v + 1, by omega⟩ *
          (corridor L hL).matPow n ⟨v + 1, by omega⟩ ⟨L, by omega⟩ :=
          mul_le_mul hp ih (by positivity) ((corridor L hL).nonneg _ _)
      _ ≤ _ := hsingle

-- from `v`, the walk is at `0` after `v` steps with probability at least `2^(-v)`
private lemma pow_le_matPow_down : ∀ (n : ℕ) (hn : n ≤ L),
    (1 / 2 : ℝ) ^ n ≤ (corridor L hL).matPow n ⟨n, by omega⟩ ⟨0, by omega⟩
  | 0, _ => by
    simp [StochasticMatrix.matPow]
  | n + 1, hn => by
    have ih := pow_le_matPow_down n (by omega)
    change (1 / 2 : ℝ) ^ (n + 1) ≤ ∑ k, (corridor L hL).prob ⟨n + 1, by omega⟩ k *
      (corridor L hL).matPow n k ⟨0, by omega⟩
    have hsingle := Finset.single_le_sum (f := fun k =>
      (corridor L hL).prob ⟨n + 1, by omega⟩ k * (corridor L hL).matPow n k ⟨0, by omega⟩)
      (fun k _ => mul_nonneg ((corridor L hL).nonneg _ _)
        (StochasticMatrix.matPow_nonneg _ n k _))
      (Finset.mem_univ (⟨n, by omega⟩ : Fin (L + 1)))
    have hp := half_le_prob_down hL ⟨n + 1, by omega⟩ (by simp)
    simp only [Nat.add_sub_cancel] at hsingle hp
    calc (1 / 2 : ℝ) ^ (n + 1) = 1 / 2 * (1 / 2) ^ n := by ring
      _ ≤ (corridor L hL).prob ⟨n + 1, by omega⟩ ⟨n, by omega⟩ *
          (corridor L hL).matPow n ⟨n, by omega⟩ ⟨0, by omega⟩ :=
          mul_le_mul hp ih (by positivity) ((corridor L hL).nonneg _ _)
      _ ≤ _ := hsingle

-- the walk enters a set almost surely from every state, when it can reach the set from outside
private lemma ae_hitting (A : Set (Fin (L + 1)))
    (hA : ∀ x ∉ A, ∃ n, ∃ a ∈ A, 0 < (corridor L hL).matPow n x a) (x : Fin (L + 1)) :
    ∀ᵐ ω ∂corridorLaw L hL x, hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) A 0 ω < ⊤ := by
  refine MathlibExt.Probability.FiniteMarkovChain.ae_hittingAfter_lt_top _ A (fun y hy => ?_) x
  obtain ⟨n, a, ha, hpow⟩ := hA y hy
  have hmeas := MathlibExt.Probability.FiniteMarkovChain.measureReal_eval_eq_matPow
    (corridor L hL) n y a
  have hpos' : 0 < markovChainMeasure (finiteChainKernel (corridor L hL))
      (Measure.dirac y) {ω | ω n = a} := by
    rw [← hmeas] at hpow
    exact ENNReal.toReal_pos_iff.1 hpow |>.1
  refine lt_of_lt_of_le hpos' (measure_mono fun ω hω => ?_)
  exact (MathlibExt.Probability.FiniteMarkovChain.hittingAfter_coord_lt_top_iff A ω).2
    ⟨n, by rw [show ω n = a from hω]; exact ha⟩

-- every state reaches the end `L` with positive probability
private lemma reach_last (x : Fin (L + 1)) :
    0 < (corridor L hL).matPow (L - x) x ⟨L, by omega⟩ := by
  have h := pow_le_matPow_up hL (L - x) x (by omega)
  exact lt_of_lt_of_le (by positivity) h

-- every state reaches the end `0` with positive probability
private lemma reach_zero (x : Fin (L + 1)) :
    0 < (corridor L hL).matPow x x ⟨0, by omega⟩ := by
  have h := pow_le_matPow_down hL x (by omega)
  exact lt_of_lt_of_le (by positivity) h

-- the mean entry time into a set is the solution of its Poisson equation
private lemma meanHit_eq (A : Set (Fin (L + 1)))
    (hT : ∀ x, ∀ᵐ ω ∂corridorLaw L hL x,
      hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) A 0 ω < ⊤)
    (u : Fin (L + 1) → ℝ) (hu : ∀ x ∉ A, u x = 1 + ∑ y, (corridor L hL).prob x y * u y)
    (hA : ∀ a ∈ A, u a = 0) (x : Fin (L + 1)) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) A 0 ω)
        ∂corridorLaw L hL x < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) A 0 ω)
        ∂corridorLaw L hL x).toReal = u x := by
  have H := MathlibExt.Probability.FiniteMarkovChain.lintegral_hittingAfter_unique
    (corridor L hL) A hT
  dsimp only at H
  obtain ⟨hfin, -, -, huniq⟩ := H
  exact ⟨hfin x, (congrFun (huniq u hu hA) x).symm⟩

-- the mean time to reach either end: `x (L - x)`
private lemma meanHit_ends (x : Fin (L + 1)) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
        {y | (y : ℕ) = 0 ∨ (y : ℕ) = L} 0 ω) ∂corridorLaw L hL x < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
          {y | (y : ℕ) = 0 ∨ (y : ℕ) = L} 0 ω) ∂corridorLaw L hL x).toReal =
        (x : ℝ) * (L - x) := by
  refine (meanHit_eq hL _ (fun y => ae_hitting hL _ (fun z _ =>
    ⟨L - z, ⟨L, by omega⟩, Or.inr rfl, reach_last hL z⟩) y)
    (fun y => (y : ℝ) * (L - y)) (fun y hy => ?_) (fun a ha => ?_) x)
  · have hy' : 0 < (y : ℕ) ∧ (y : ℕ) < L := by
      simp only [Set.mem_ofPred_eq, not_or] at hy
      omega
    rw [sum_prob_mul_inner hL y hy'.1 hy'.2]
    simp only
    rw [show (((y : ℕ) + 1 : ℕ) : ℝ) = (y : ℝ) + 1 by push_cast; ring,
      show (((y : ℕ) - 1 : ℕ) : ℝ) = (y : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    ring
  · rcases ha with ha | ha
    · simp [ha]
    · simp [ha]

-- the mean time to reach the end `L`: `L² - x²`
private lemma meanHit_last (x : Fin (L + 1)) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
        {y | (y : ℕ) = L} 0 ω) ∂corridorLaw L hL x < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
          {y | (y : ℕ) = L} 0 ω) ∂corridorLaw L hL x).toReal = (L : ℝ) ^ 2 - (x : ℝ) ^ 2 := by
  refine (meanHit_eq hL _ (fun y => ae_hitting hL _ (fun z _ =>
    ⟨L - z, ⟨L, by omega⟩, rfl, reach_last hL z⟩) y)
    (fun y => (L : ℝ) ^ 2 - (y : ℝ) ^ 2) (fun y hy => ?_) (fun a ha => ?_) x)
  · have hy' : (y : ℕ) < L := by
      simp only [Set.mem_ofPred_eq] at hy
      omega
    by_cases h0 : (y : ℕ) = 0
    · have hy0 : y = ⟨0, by omega⟩ := Fin.ext h0
      rw [hy0, sum_prob_mul_zero hL]
      simp
    · rw [sum_prob_mul_inner hL y (by omega) hy']
      simp only
      rw [show (((y : ℕ) + 1 : ℕ) : ℝ) = (y : ℝ) + 1 by push_cast; ring,
        show (((y : ℕ) - 1 : ℕ) : ℝ) = (y : ℝ) - 1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
      ring
  · simp only [Set.mem_ofPred_eq] at ha
    simp [ha]

-- the mean time to reach the end `0`: `x (2 L - x)`
private lemma meanHit_zero (x : Fin (L + 1)) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
        {y | (y : ℕ) = 0} 0 ω) ∂corridorLaw L hL x < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
          {y | (y : ℕ) = 0} 0 ω) ∂corridorLaw L hL x).toReal = (x : ℝ) * (2 * L - x) := by
  refine (meanHit_eq hL _ (fun y => ae_hitting hL _ (fun z _ =>
    ⟨z, ⟨0, by omega⟩, rfl, reach_zero hL z⟩) y)
    (fun y => (y : ℝ) * (2 * L - y)) (fun y hy => ?_) (fun a ha => ?_) x)
  · have hy' : 0 < (y : ℕ) := by
      simp only [Set.mem_ofPred_eq] at hy
      omega
    by_cases hL' : (y : ℕ) = L
    · have hyL : y = ⟨L, by omega⟩ := Fin.ext hL'
      rw [hyL, sum_prob_mul_last hL]
      simp only
      rw [show ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 by rw [Nat.cast_sub hL]; push_cast; ring]
      ring
    · rw [sum_prob_mul_inner hL y hy' (by omega)]
      simp only
      rw [show (((y : ℕ) + 1 : ℕ) : ℝ) = (y : ℝ) + 1 by push_cast; ring,
        show (((y : ℕ) - 1 : ℕ) : ℝ) = (y : ℝ) - 1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
      ring
  · simp only [Set.mem_ofPred_eq] at ha
    simp [ha]

-- a move to a state other than a neighbor has probability zero
private lemma prob_eq_zero_of_not_adj (y z : Fin (L + 1))
    (hz : ¬ ((z : ℕ) = y + 1 ∨ (z : ℕ) + 1 = y)) : (corridor L hL).prob y z = 0 := by
  rw [corridor_prob hL]
  simp only [not_or] at hz
  by_cases h0 : (y : ℕ) = 0
  · simp [h0, show ¬ (z : ℕ) = 1 by omega]
  · by_cases hL' : (y : ℕ) = L
    · simp [hL', show ¬ L = 0 by omega, show ¬ (z : ℕ) + 1 = L by omega]
    · simp [h0, hL', hz.1, hz.2]

-- the walk moves to a neighbor at every step, almost surely
private lemma ae_step (x : Fin (L + 1)) :
    ∀ᵐ ω ∂corridorLaw L hL x, ∀ n, (ω (n + 1) : ℕ) = ω n + 1 ∨ (ω (n + 1) : ℕ) + 1 = ω n := by
  set B : Set (ℕ → Fin (L + 1)) :=
    {ω | ¬ ((ω 1 : ℕ) = ω 0 + 1 ∨ (ω 1 : ℕ) + 1 = ω 0)} with hB_def
  have hBm : MeasurableSet B := by
    have h : B = (fun ω : ℕ → Fin (L + 1) => (ω 0, ω 1)) ⁻¹'
        {p | ¬ ((p.2 : ℕ) = p.1 + 1 ∨ (p.2 : ℕ) + 1 = p.1)} := rfl
    rw [h]
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
      (Set.toFinite _).measurableSet
  -- from every start the first step goes to a neighbor
  have hB0 : ∀ y, corridorLaw L hL y B = 0 := by
    intro y
    have hcongr := MathlibExt.Probability.FiniteMarkovChain.measure_congr_of_eval_zero
      (corridor L hL) y (E := B)
      (F := ⋃ z ∈ (Finset.univ.filter fun z : Fin (L + 1) =>
        ¬ ((z : ℕ) = y + 1 ∨ (z : ℕ) + 1 = y)), {ω | ω 1 = z})
      (fun ω hω => by
        simp only [hB_def, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, exists_prop, hω]
        exact ⟨fun h => ⟨ω 1, h, rfl⟩, fun ⟨z, hz, h1⟩ => h1 ▸ hz⟩)
    change markovChainMeasure (finiteChainKernel (corridor L hL)) (Measure.dirac y) B = 0
    rw [hcongr]
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
    refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
    have hz' := (Finset.mem_filter.1 hz).2
    have h1 := MathlibExt.Probability.FiniteMarkovChain.measureReal_eval_one (corridor L hL) y z
    rw [prob_eq_zero_of_not_adj hL y z hz'] at h1
    exact (ENNReal.toReal_eq_zero_iff _).1 h1 |>.resolve_right (measure_ne_top _ _)
  -- and so does every later step
  have hBn : ∀ n y, corridorLaw L hL y (shiftPath n ⁻¹' B) = 0 := by
    intro n
    induction n with
    | zero =>
      intro y
      have : shiftPath (S := Fin (L + 1)) 0 = id := by
        funext ω k
        change ω (0 + k) = ω k
        rw [Nat.zero_add]
      rw [this, Set.preimage_id]
      exact hB0 y
    | succ n ih =>
      intro y
      have hcomp : ∀ ω : ℕ → Fin (L + 1), shiftPath (n + 1) ω = shiftPath n (shiftPath 1 ω) :=
        fun ω => funext fun k => by
          change ω (n + 1 + k) = ω (1 + (n + k))
          congr 1
          omega
      have hset : shiftPath (n + 1) ⁻¹' B = shiftPath 1 ⁻¹' (shiftPath n ⁻¹' B) := by
        ext ω
        simp only [Set.mem_preimage, hcomp]
      have h := MathlibExt.Probability.FiniteMarkovChain.measureReal_preimage_shiftPath_one
        (corridor L hL) y (E := shiftPath n ⁻¹' B) (measurable_shiftPath n hBm)
      have ih' : ∀ y', markovChainMeasure (finiteChainKernel (corridor L hL)) (Measure.dirac y')
          (shiftPath n ⁻¹' B) = 0 := ih
      simp only [ih', ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero] at h
      change markovChainMeasure (finiteChainKernel (corridor L hL)) (Measure.dirac y)
        (shiftPath (n + 1) ⁻¹' B) = 0
      rw [hset]
      exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (measure_ne_top _ _)
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (hBn n x)
  change ¬ ((ω (n + 1) : ℕ) = ω (n + 0) + 1 ∨ (ω (n + 1) : ℕ) + 1 = ω (n + 0))
  simpa using hω

omit hL in
-- two extended naturals with the same naturals below them are equal
private lemma enat_eq_of_lt_iff {a b : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) < a ↔ (n : ℕ∞) < b) :
    a = b := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top k),
      ENat.add_one_le_iff (ENat.natCast_ne_top k)]
    exact h k

omit hL in
-- the cover time exceeds `m` exactly when some state is not seen by time `m`
private lemma lt_coverTime_iff (ω : ℕ → Fin (L + 1)) (m : ℕ) :
    (m : ℕ∞) < coverTime ω ↔ ∃ s, ∀ k ≤ m, ω k ≠ s := by
  constructor
  · intro h
    by_contra hc
    simp only [not_exists, not_forall, not_not] at hc
    have hle : coverTime ω ≤ m := iInf₂_le m fun s => by
      obtain ⟨k, hk, hks⟩ := hc s
      exact ⟨k, hk, hks⟩
    exact absurd h (not_lt.2 hle)
  · rintro ⟨s, hs⟩
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ coverTime ω := by
      refine le_iInf₂ fun n hn => ?_
      have hmn : m < n := by
        by_contra hnm
        obtain ⟨k, hk, hks⟩ := hn s
        exact hs k (by omega) hks
      exact_mod_cast hmn
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hle

omit hL in
-- along a nearest-neighbor path, some state is unseen exactly when an end is unseen
private lemma exists_unseen_iff {ω : ℕ → Fin (L + 1)}
    (hω : ∀ n, (ω (n + 1) : ℕ) = ω n + 1 ∨ (ω (n + 1) : ℕ) + 1 = ω n) (m : ℕ) :
    (∃ s, ∀ k ≤ m, ω k ≠ s) ↔ (∀ k ≤ m, (ω k : ℕ) ≠ 0) ∨ (∀ k ≤ m, (ω k : ℕ) ≠ L) := by
  constructor
  · rintro ⟨s, hs⟩
    by_contra hc
    simp only [not_or, not_forall, not_not] at hc
    obtain ⟨⟨k₁, hk₁, h₁⟩, ⟨k₂, hk₂, h₂⟩⟩ := hc
    have hsL : (s : ℕ) ≤ L := by omega
    obtain ⟨k, hk1, hk⟩ : ∃ k, k ≤ m ∧ (ω k : ℕ) = s := by
      rcases le_total k₁ k₂ with h12 | h21
      · obtain ⟨i, hi, hfi⟩ := StatMech.Lattice.pvr_discrete_ivt
          (fun i => ((ω (k₁ + i) : ℕ) : ℤ)) (k₂ - k₁) (fun i _ => by
            simp only [← Nat.add_assoc]
            rcases hω (k₁ + i) with h | h <;> omega) s (by simp [h₁])
          (by simp only [Nat.add_sub_cancel' h12, h₂]; exact_mod_cast hsL)
        exact ⟨k₁ + i, by omega, by exact_mod_cast hfi⟩
      · obtain ⟨i, hi, hfi⟩ := StatMech.Lattice.pvr_discrete_ivt
          (fun i => -((ω (k₂ + i) : ℕ) : ℤ)) (k₁ - k₂) (fun i _ => by
            simp only [← Nat.add_assoc]
            rcases hω (k₂ + i) with h | h <;> omega) (-(s : ℤ))
          (by simp only [Nat.add_zero, h₂, neg_le_neg_iff]; exact_mod_cast hsL)
          (by simp [Nat.add_sub_cancel' h21, h₁])
        exact ⟨k₂ + i, by omega, by omega⟩
    exact hs k hk1 (Fin.ext hk)
  · rintro (h | h)
    · exact ⟨⟨0, by omega⟩, fun k hk hks => h k hk (by rw [hks])⟩
    · exact ⟨⟨L, by omega⟩, fun k hk hks => h k hk (by rw [hks])⟩

omit hL in
-- along a nearest-neighbor path the cover time is the later of the entry times into the ends
private lemma coverTime_eq_max {ω : ℕ → Fin (L + 1)}
    (hω : ∀ n, (ω (n + 1) : ℕ) = ω n + 1 ∨ (ω (n + 1) : ℕ) + 1 = ω n) :
    coverTime ω = @max ℕ∞ _
      (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) {y | (y : ℕ) = 0} 0 ω)
      (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) {y | (y : ℕ) = L} 0 ω) := by
  refine enat_eq_of_lt_iff fun n => ?_
  have h0 := MathlibExt.Probability.FiniteMarkovChain.lt_hittingAfter_coord_iff
    {y : Fin (L + 1) | (y : ℕ) = 0} ω n
  have h1 := MathlibExt.Probability.FiniteMarkovChain.lt_hittingAfter_coord_iff
    {y : Fin (L + 1) | (y : ℕ) = L} ω n
  rw [lt_coverTime_iff, exists_unseen_iff hω]
  exact (or_congr h0.symm h1.symm).trans lt_max_iff.symm

omit hL in
-- the entry time into the two ends is the earlier of the entry times into each end
private lemma hitting_ends_eq_min (ω : ℕ → Fin (L + 1)) :
    @Eq ℕ∞ (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
        {y | (y : ℕ) = 0 ∨ (y : ℕ) = L} 0 ω)
      (@min ℕ∞ _ (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) {y | (y : ℕ) = 0} 0 ω)
        (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) {y | (y : ℕ) = L} 0 ω)) := by
  refine enat_eq_of_lt_iff fun n => ?_
  have h0 := MathlibExt.Probability.FiniteMarkovChain.lt_hittingAfter_coord_iff
    {y : Fin (L + 1) | (y : ℕ) = 0} ω n
  have h1 := MathlibExt.Probability.FiniteMarkovChain.lt_hittingAfter_coord_iff
    {y : Fin (L + 1) | (y : ℕ) = L} ω n
  have h2 := MathlibExt.Probability.FiniteMarkovChain.lt_hittingAfter_coord_iff
    {y : Fin (L + 1) | (y : ℕ) = 0 ∨ (y : ℕ) = L} ω n
  have h3 : (∀ k ≤ n, ω k ∉ {y : Fin (L + 1) | (y : ℕ) = 0 ∨ (y : ℕ) = L}) ↔
      (∀ k ≤ n, ω k ∉ {y : Fin (L + 1) | (y : ℕ) = 0}) ∧
        (∀ k ≤ n, ω k ∉ {y : Fin (L + 1) | (y : ℕ) = L}) := by
    simp only [Set.mem_ofPred_eq, not_or]
    exact ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩,
      fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩
  exact h2.trans (h3.trans ((and_congr h0.symm h1.symm).trans lt_min_iff.symm))

omit hL in
-- an extended natural function with measurable tail events is measurable
private lemma measurable_enat {T : (ℕ → Fin (L + 1)) → ℕ∞}
    (h : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < T ω}) : Measurable T := by
  refine ENat.measurable_iff.2 fun m => ?_
  cases m with
  | zero =>
    have hset : T ⁻¹' {((0 : ℕ) : ℕ∞)} = {ω | ((0 : ℕ) : ℕ∞) < T ω}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Nat.cast_zero, pos_iff_ne_zero, not_not]
    rw [hset]
    exact (h 0).compl
  | succ k =>
    have hset : T ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
        {ω | (k : ℕ∞) < T ω} \ {ω | ((k + 1 : ℕ) : ℕ∞) < T ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · intro hω
        rw [hω]
        exact ⟨by exact_mod_cast Nat.lt_succ_self k, lt_irrefl _⟩
      · rintro ⟨h1, h2⟩
        refine le_antisymm (not_lt.1 h2) ?_
        have := Order.add_one_le_of_lt h1
        exact_mod_cast this
    rw [hset]
    exact (h k).diff (h (k + 1))

omit hL in
-- the entry time into a set, as an extended real, is measurable
private lemma measurable_hitting (A : Set (Fin (L + 1))) :
    Measurable fun ω : ℕ → Fin (L + 1) =>
      ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) A 0 ω) := by
  have hT : Measurable (β := ℕ∞) fun ω : ℕ → Fin (L + 1) =>
      hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) A 0 ω :=
    measurable_enat fun n => by
      exact MathlibExt.Probability.FiniteMarkovChain.measurableSet_lt_hittingAfter_coord A n
  exact (measurable_of_countable ENat.toENNReal).comp hT

end Proofs

/-- **For $L \ge 1$, the discrete-time simple random walk on the path $0, \dots, L$ started at $x$
has mean cover time $x(L - x) + L^2$.** Let $L \ge 1$ and let $x$ be a state. Then, under the law of
the corridor walk started at $x$, the mean of the cover time is finite and equals $x(L - x) + L^2$.

Source: in substance, the walk between two absorbing ends and its mean duration $x(L - x)$ are in W.
Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley (1968),
ch. XIV. Derived here: the mean cover time and its proof. -/
theorem lintegral_coverTime {L : ℕ} (hL : 1 ≤ L) (x : Fin (L + 1)) :
    ∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw L hL x < ⊤ ∧
      (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw L hL x).toReal =
        (x : ℝ) * (L - x) + L ^ 2 := by
  obtain ⟨h0fin, h0⟩ := meanHit_zero hL x
  obtain ⟨hLfin, hLv⟩ := meanHit_last hL x
  obtain ⟨hEfin, hEv⟩ := meanHit_ends hL x
  set T0 : (ℕ → Fin (L + 1)) → ENNReal := fun ω =>
    ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) {y | (y : ℕ) = 0} 0 ω)
    with hT0
  set TL : (ℕ → Fin (L + 1)) → ENNReal := fun ω =>
    ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n) {y | (y : ℕ) = L} 0 ω)
    with hTL
  -- the cover time is the later entry time into an end, almost surely
  have hcov : ∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw L hL x =
      ∫⁻ ω, max (T0 ω) (TL ω) ∂corridorLaw L hL x :=
    lintegral_congr_ae ((ae_step hL x).mono fun ω hω => by
      simp only [hT0, hTL]
      rw [coverTime_eq_max hω]
      exact ENat.toENNReal_max _ _)
  -- the entry time into the two ends is the earlier one
  have hmin : ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
      {y | (y : ℕ) = 0 ∨ (y : ℕ) = L} 0 ω) ∂corridorLaw L hL x =
      ∫⁻ ω, min (T0 ω) (TL ω) ∂corridorLaw L hL x := by
    refine lintegral_congr fun ω => ?_
    simp only [hT0, hTL]
    rw [hitting_ends_eq_min]
    exact ENat.toENNReal_min _ _
  -- the later plus the earlier is the sum of the two entry times
  have hsum : ∫⁻ ω, max (T0 ω) (TL ω) ∂corridorLaw L hL x +
      ∫⁻ ω, min (T0 ω) (TL ω) ∂corridorLaw L hL x =
      ∫⁻ ω, T0 ω ∂corridorLaw L hL x + ∫⁻ ω, TL ω ∂corridorLaw L hL x := by
    rw [← lintegral_add_left ((measurable_hitting _).max (measurable_hitting _)),
      ← lintegral_add_left (measurable_hitting _)]
    exact lintegral_congr fun ω => max_add_min _ _
  rw [hcov]
  rw [← hmin] at hsum
  have hmaxfin : ∫⁻ ω, max (T0 ω) (TL ω) ∂corridorLaw L hL x < ⊤ := by
    have h := le_self_add (a := ∫⁻ ω, max (T0 ω) (TL ω) ∂corridorLaw L hL x)
      (b := ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (L + 1)) => ω n)
        {y | (y : ℕ) = 0 ∨ (y : ℕ) = L} 0 ω) ∂corridorLaw L hL x)
    rw [hsum] at h
    exact lt_of_le_of_lt h (ENNReal.add_lt_top.2 ⟨h0fin, hLfin⟩)
  refine ⟨hmaxfin, ?_⟩
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hmaxfin.ne hEfin.ne, ENNReal.toReal_add h0fin.ne hLfin.ne] at hreal
  have e0 : (∫⁻ ω, T0 ω ∂corridorLaw L hL x).toReal = (x : ℝ) * (2 * L - x) := h0
  have eL : (∫⁻ ω, TL ω ∂corridorLaw L hL x).toReal = (L : ℝ) ^ 2 - (x : ℝ) ^ 2 := hLv
  rw [e0, eL, hEv] at hreal
  linarith

/-- **For $L \ge 1$, the discrete-time simple random walk on the path $0, \dots, L$ started at any
state $x$ has mean cover time between $L^2$ and $5L^2/4$, and $5L^2/4$ from the middle $2x = L$.**
Let $L \ge 1$ and let $x$ be a state. Then the mean cover time of the corridor walk started at $x$
is at least $L^2$ and at most $5L^2/4$, and it equals $5L^2/4$ when $2x = L$.

Source: derived here, with its proof. -/
theorem coverTime_bounds {L : ℕ} (hL : 1 ≤ L) (x : Fin (L + 1)) :
    (L : ℝ) ^ 2 ≤ (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw L hL x).toReal ∧
      (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw L hL x).toReal ≤ 5 * (L : ℝ) ^ 2 / 4 ∧
      (2 * (x : ℕ) = L →
        (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw L hL x).toReal = 5 * (L : ℝ) ^ 2 / 4) := by
  rw [(lintegral_coverTime hL x).2]
  have hx : (x : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 x.isLt
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  refine ⟨by nlinarith, by nlinarith [sq_nonneg ((L : ℝ) - 2 * x)], fun h => ?_⟩
  have h' : (L : ℝ) = 2 * x := by exact_mod_cast h.symm
  rw [h']
  ring

end MathlibExt.Probability.CorridorCoverTime
