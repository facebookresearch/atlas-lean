/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing the corridor $0, \dots, L \ge 1$ keeping the direction with probability $0 < p \le 1$

An agent moves on the positions $0, \dots, L$ of a corridor, $L \ge 1$, one move per step, in
discrete time, and remembers the direction of its last move. At an inner position it moves again in
the same direction with probability $p$ and in the other direction with probability $1 - p$,
$0 < p \le 1$. At position $0$ it moves to $1$ whatever its direction, and at position $L$ it moves
to $L - 1$. Started at position $0$, in either direction, the mean number of steps to reach $L$ is
finite and equals $L + L(L - 1)(1 - p)/p$.

* `persistentWalk`: for $L \ge 1$ and $0 \le p \le 1$, the transition probabilities of the walk on
  the pairs of a position and a direction, the pair of position $k$ and direction $b \in \{0, 1\}$
  ($1$ heading right) being numbered $b + 2k$ as by Mathlib's equivalence of
  $\{0, \dots, L\} \times \{0, 1\}$ with $\{0, \dots, 2L + 1\}$.
* `lintegral_arrivalTime`: for $L \ge 1$ and $0 < p \le 1$, started at a position $k < L$, the mean
  first step at position $L$ is finite and equals $(L - k) + (L(L - 1) - k(k - 1))(1 - p)/p$ heading
  right, and that plus $2k(2p - 1)/p$ heading left.
* `lintegral_arrivalTime_zero`: for $L \ge 1$ and $0 < p \le 1$, started at position $0$ in either
  direction, the mean first step at position $L$ is finite and equals $L + L(L - 1)(1 - p)/p$.

**Reading.** For $L \ge 1$ and $0 < p \le 1$, started at $0$, the mean arrival time at $L$ is the
$L$ steps of a straight run plus $L(L - 1)(1 - p)/p$. For $p = 1/2$, moves in a uniformly random
direction at the inner positions, it is $L^2$; for $p = 1$ it is $L$; for $L = 100$ and $p = 19/20$
it is $11800/19$, against $10000$ for $p = 1/2$ (tests).

## References

* G. I. Taylor, *Diffusion by continuous movements*, Proceedings of the London Mathematical Society
  (2) 20 (1922).
* S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*, Quarterly
  Journal of Mechanics and Applied Mathematics 4 (1951).
-/

@[expose] public section

namespace MathlibExt.Probability.PersistentCorridor

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.FiniteMarkovChain (finiteChainKernel)

local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

-- Mathlib's `Finset.sum_ite_eq'` for a condition on the value of a state
private lemma sum_ite_val_mul {N : ℕ} (m : ℕ) (hm : m < N) (a : ℝ) (g : Fin N → ℝ) :
    ∑ j : Fin N, (if (j : ℕ) = m then a else 0) * g j = a * g ⟨m, hm⟩ := by
  have h : ∀ j : Fin N, (j : ℕ) = m ↔ j = ⟨m, hm⟩ := fun j => by rw [Fin.ext_iff]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **For $L \ge 1$ and $0 \le p \le 1$, the walk on the corridor $0, \dots, L$ that keeps its
direction with probability $p$ at the inner positions and turns at the ends.** The transition
probabilities on the numbers $0, \dots, 2L + 1$, the number $s$ standing for the position
$\lfloor s/2 \rfloor$ heading right when $s$ is odd and heading left when $s$ is even. From position
$0$ the walk moves to $1$ heading right, and from position $L$ to $L - 1$ heading left, with
probability $1$. From an inner position $k$ it moves to $k + 1$ heading right with probability $p$
when it heads right and $1 - p$ when it heads left, and to $k - 1$ heading left with probability
$1 - p$ when it heads right and $p$ when it heads left. The subtractions $2L - 2$ and $2k - 2$ are
of natural numbers, used only for $L \ge 1$ and $k \ge 1$.

Source: introduced here, as notation; the persistent random walk on a line is that of G. I. Taylor,
*Diffusion by continuous movements*, Proceedings of the London Mathematical Society (2) 20 (1922),
and of S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*,
Quarterly Journal of Mechanics and Applied Mathematics 4 (1951). -/
noncomputable def persistentWalk (L : ℕ) (hL : 1 ≤ L) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    StochasticMatrix (2 * L + 1) where
  prob s t :=
    if (s : ℕ) / 2 = 0 then (if (t : ℕ) = 3 then 1 else 0)
    else if (s : ℕ) / 2 = L then (if (t : ℕ) = 2 * L - 2 then 1 else 0)
    else (if (t : ℕ) = 2 * ((s : ℕ) / 2) + 3 then (if (s : ℕ) % 2 = 1 then p else 1 - p) else 0) +
      (if (t : ℕ) = 2 * ((s : ℕ) / 2) - 2 then (if (s : ℕ) % 2 = 1 then 1 - p else p) else 0)
  nonneg s t := by
    split_ifs <;> linarith
  row_sum s := by
    have hs := s.isLt
    by_cases h0 : (s : ℕ) / 2 = 0
    · simp only [h0, ↓reduceIte]
      simpa using sum_ite_val_mul (N := 2 * L + 1 + 1) 3 (by omega) 1 (fun _ => 1)
    by_cases hL' : (s : ℕ) / 2 = L
    · simp only [hL', show ¬ L = 0 by omega, ↓reduceIte]
      simpa using sum_ite_val_mul (N := 2 * L + 1 + 1) (2 * L - 2) (by omega) 1 (fun _ => 1)
    simp only [h0, hL', ↓reduceIte]
    have h1 := sum_ite_val_mul (N := 2 * L + 1 + 1) (2 * ((s : ℕ) / 2) + 3) (by omega)
      (if (s : ℕ) % 2 = 1 then p else 1 - p) (fun _ => 1)
    have h2 := sum_ite_val_mul (N := 2 * L + 1 + 1) (2 * ((s : ℕ) / 2) - 2) (by omega)
      (if (s : ℕ) % 2 = 1 then 1 - p else p) (fun _ => 1)
    simp only [mul_one] at h1 h2
    rw [Finset.sum_add_distrib, h1, h2]
    split_ifs <;> ring

section Proofs

variable {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

-- one step from position `0`, weighted by a function of the states
private lemma sum_prob_mul_zero (s : Fin (2 * L + 1 + 1)) (hs : (s : ℕ) / 2 = 0)
    (g : Fin (2 * L + 1 + 1) → ℝ) :
    ∑ t, (persistentWalk L hL p hp0 hp1).prob s t * g t = g ⟨3, by omega⟩ := by
  simp only [persistentWalk, hs, ↓reduceIte]
  rw [sum_ite_val_mul 3 (by omega) 1 g, one_mul]

-- one step from an inner position, weighted by a function of the states
private lemma sum_prob_mul_inner (s : Fin (2 * L + 1 + 1)) (h0 : (s : ℕ) / 2 ≠ 0)
    (hL' : (s : ℕ) / 2 ≠ L) (g : Fin (2 * L + 1 + 1) → ℝ) :
    ∑ t, (persistentWalk L hL p hp0 hp1).prob s t * g t =
      (if (s : ℕ) % 2 = 1 then p else 1 - p) *
          g ⟨2 * ((s : ℕ) / 2) + 3, by have := s.isLt; omega⟩ +
        (if (s : ℕ) % 2 = 1 then 1 - p else p) *
          g ⟨2 * ((s : ℕ) / 2) - 2, by have := s.isLt; omega⟩ := by
  have hs := s.isLt
  simp only [persistentWalk, h0, hL', ↓reduceIte, add_mul, Finset.sum_add_distrib]
  rw [sum_ite_val_mul (2 * ((s : ℕ) / 2) + 3) (by omega), sum_ite_val_mul (2 * ((s : ℕ) / 2) - 2)
    (by omega)]

-- the move that keeps the direction, or turns at an end
private def next (s : Fin (2 * L + 1 + 1)) : Fin (2 * L + 1 + 1) :=
  if h0 : (s : ℕ) / 2 = 0 then ⟨3, by omega⟩
  else if hL' : (s : ℕ) / 2 = L then ⟨2 * L - 2, by omega⟩
  else if (s : ℕ) % 2 = 1 then ⟨2 * ((s : ℕ) / 2) + 3, by have := s.isLt; omega⟩
  else ⟨2 * ((s : ℕ) / 2) - 2, by have := s.isLt; omega⟩

-- the move that keeps the direction, or turns at an end, has probability at least `p`
private lemma le_prob_next (s : Fin (2 * L + 1 + 1)) :
    p ≤ (persistentWalk L hL p hp0 hp1).prob s (next hL s) := by
  have hs := s.isLt
  by_cases h0 : (s : ℕ) / 2 = 0
  · have hn : next hL s = ⟨3, by omega⟩ := by simp only [next, h0, ↓reduceDIte]
    rw [hn]
    simp only [persistentWalk, h0, ↓reduceIte]
    exact hp1
  by_cases hL' : (s : ℕ) / 2 = L
  · have hn : next hL s = ⟨2 * L - 2, by omega⟩ := by
      simp only [next, hL', show ¬ L = 0 by omega, ↓reduceDIte]
    rw [hn]
    simp only [persistentWalk, hL', show ¬ L = 0 by omega, ↓reduceIte]
    exact hp1
  by_cases hr : (s : ℕ) % 2 = 1
  · have hn : next hL s = ⟨2 * ((s : ℕ) / 2) + 3, by omega⟩ := by
      simp only [next, h0, hL', hr, ↓reduceDIte, ↓reduceIte]
    rw [hn]
    simp only [persistentWalk, h0, hL', hr, ↓reduceIte,
      show ¬ (2 * ((s : ℕ) / 2) + 3 = 2 * ((s : ℕ) / 2) - 2) by omega]
    linarith
  · have hn : next hL s = ⟨2 * ((s : ℕ) / 2) - 2, by omega⟩ := by
      simp only [next, h0, hL', hr, ↓reduceDIte, ↓reduceIte]
    rw [hn]
    simp only [persistentWalk, h0, hL', hr, ↓reduceIte,
      show ¬ (2 * ((s : ℕ) / 2) - 2 = 2 * ((s : ℕ) / 2) + 3) by omega]
    linarith

-- after `n` moves that keep the direction or turn at an end, the probability is at least `p ^ n`
private lemma pow_le_matPow_next :
    ∀ (n : ℕ) (s : Fin (2 * L + 1 + 1)),
      p ^ n ≤ (persistentWalk L hL p hp0 hp1).matPow n s ((next hL)^[n] s)
  | 0, s => by simp [StochasticMatrix.matPow]
  | n + 1, s => by
    have ih := pow_le_matPow_next n (next hL s)
    rw [Function.iterate_succ_apply]
    change p ^ (n + 1) ≤ ∑ k, (persistentWalk L hL p hp0 hp1).prob s k *
      (persistentWalk L hL p hp0 hp1).matPow n k ((next hL)^[n] (next hL s))
    have hsingle := Finset.single_le_sum (f := fun k =>
      (persistentWalk L hL p hp0 hp1).prob s k *
        (persistentWalk L hL p hp0 hp1).matPow n k ((next hL)^[n] (next hL s)))
      (fun k _ => mul_nonneg ((persistentWalk L hL p hp0 hp1).nonneg _ _)
        (StochasticMatrix.matPow_nonneg _ n k _))
      (Finset.mem_univ (next hL s))
    calc p ^ (n + 1) = p * p ^ n := by ring
      _ ≤ (persistentWalk L hL p hp0 hp1).prob s (next hL s) *
          (persistentWalk L hL p hp0 hp1).matPow n (next hL s) ((next hL)^[n] (next hL s)) :=
          mul_le_mul (le_prob_next hL hp0 hp1 s) ih (pow_nonneg hp0 n)
            ((persistentWalk L hL p hp0 hp1).nonneg _ _)
      _ ≤ _ := hsingle

-- heading right, the moves that keep the direction go up one position at a time
private lemma iterate_next_right : ∀ (j k : ℕ) (hk : k + j ≤ L),
    (next hL)^[j] (⟨2 * k + 1, by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨2 * (k + j) + 1, by omega⟩
  | 0, k, _ => rfl
  | j + 1, k, hk => by
    rw [Function.iterate_succ_apply]
    have hnext : next hL (⟨2 * k + 1, by omega⟩ : Fin (2 * L + 1 + 1)) =
        ⟨2 * (k + 1) + 1, by omega⟩ := by
      unfold next
      apply Fin.ext
      by_cases h0 : (2 * k + 1) / 2 = 0
      · simp only [h0, ↓reduceDIte]
        omega
      · simp only [h0, show ¬ ((2 * k + 1) / 2 = L) by omega,
          show (2 * k + 1) % 2 = 1 by omega, ↓reduceDIte, ↓reduceIte]
        omega
    rw [hnext, iterate_next_right j (k + 1) (by omega)]
    congr 2
    omega

-- heading left at an inner position, the moves that keep the direction go down
private lemma iterate_next_left : ∀ (j k : ℕ) (hj : j ≤ k) (hk : k < L),
    (next hL)^[j] (⟨2 * k, by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨2 * (k - j), by omega⟩
  | 0, k, _, _ => rfl
  | j + 1, k, hj, hk => by
    rw [Function.iterate_succ_apply]
    have hnext : next hL (⟨2 * k, by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨2 * (k - 1), by omega⟩ := by
      unfold next
      apply Fin.ext
      simp only [show ¬ ((2 * k) / 2 = 0) by omega, show ¬ ((2 * k) / 2 = L) by omega,
        show ¬ ((2 * k) % 2 = 1) by omega, ↓reduceDIte, ↓reduceIte]
      omega
    rw [hnext, iterate_next_left j (k - 1) (by omega) (by omega)]
    congr 2
    omega

-- from every state, the moves that keep the direction or turn at an end reach position `L`
private lemma exists_iterate_next (s : Fin (2 * L + 1 + 1)) :
    ∃ n, ((next hL)^[n] s : ℕ) / 2 = L := by
  have hs := s.isLt
  obtain ⟨k, hk⟩ : ∃ k, k = (s : ℕ) / 2 := ⟨_, rfl⟩
  by_cases hr : (s : ℕ) % 2 = 1
  · have hse : s = ⟨2 * k + 1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [hse]
    refine ⟨L - k, ?_⟩
    rw [iterate_next_right hL (L - k) k (by omega)]
    simp only
    omega
  · by_cases hL' : k = L
    · exact ⟨0, by simpa [← hk] using hL'⟩
    have hse : s = ⟨2 * k, by omega⟩ := Fin.ext (by simp only; omega)
    rw [hse]
    refine ⟨L + k, ?_⟩
    rw [Function.iterate_add_apply, iterate_next_left hL k k le_rfl (by omega)]
    have h0 : (⟨2 * (k - k), by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [h0]
    obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    have hstep : next hL (⟨0, by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨2 * 1 + 1, by omega⟩ := by
      simp [next]
    have hiter : (next hL)^[L] (⟨0, by omega⟩ : Fin (2 * L + 1 + 1)) =
        (next hL)^[m] (next hL ⟨0, by omega⟩) := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hm]
    rw [hiter, hstep, iterate_next_right hL m 1 (by omega)]
    simp only
    omega

-- the walk reaches position `L` almost surely, from every state
private lemma ae_arrival (hp : 0 < p) (x : Fin (2 * L + 1 + 1)) :
    ∀ᵐ ω ∂ℙ[persistentWalk L hL p hp0 hp1, x],
      hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n) {s | (s : ℕ) / 2 = L} 0 ω < ⊤ := by
  refine MathlibExt.Probability.FiniteMarkovChain.ae_hittingAfter_lt_top _ _ (fun y _ => ?_) x
  obtain ⟨n, hn⟩ := exists_iterate_next hL y
  have hpow : 0 < (persistentWalk L hL p hp0 hp1).matPow n y ((next hL)^[n] y) :=
    lt_of_lt_of_le (pow_pos hp n) (pow_le_matPow_next hL hp0 hp1 n y)
  have hmeas := MathlibExt.Probability.FiniteMarkovChain.measureReal_eval_eq_matPow
    (persistentWalk L hL p hp0 hp1) n y ((next hL)^[n] y)
  have hpos' : 0 < ℙ[persistentWalk L hL p hp0 hp1, y] {ω | ω n = (next hL)^[n] y} := by
    rw [← hmeas] at hpow
    exact ENNReal.toReal_pos_iff.1 hpow |>.1
  refine lt_of_lt_of_le hpos' (measure_mono fun ω hω => ?_)
  exact (MathlibExt.Probability.FiniteMarkovChain.hittingAfter_coord_lt_top_iff _ ω).2
    ⟨n, by rw [show ω n = (next hL)^[n] y from hω]; exact hn⟩

-- the mean arrival times, as a function of the state
private noncomputable def meanArrival (L : ℕ) (p : ℝ) (s : Fin (2 * L + 1 + 1)) : ℝ :=
  if (s : ℕ) / 2 = L then 0
  else ((L : ℝ) - ((s : ℕ) / 2 : ℕ)) +
      ((L : ℝ) * (L - 1) - ((s : ℕ) / 2 : ℕ) * (((s : ℕ) / 2 : ℕ) - 1)) * (1 - p) / p +
    if (s : ℕ) % 2 = 1 then 0 else 2 * ((s : ℕ) / 2 : ℕ) * (2 * p - 1) / p

-- heading right, the formula also holds at position `L`
private lemma meanArrival_right (k : ℕ) (hk : k ≤ L) :
    meanArrival L p ⟨2 * k + 1, by omega⟩ =
      ((L : ℝ) - k) + ((L : ℝ) * (L - 1) - k * (k - 1)) * (1 - p) / p := by
  unfold meanArrival
  simp only [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte,
    add_zero]
  split_ifs with h
  · subst h
    ring
  · rfl

-- the first-step equations of the mean arrival times
private lemma meanArrival_eq (hp : 0 < p) (s : Fin (2 * L + 1 + 1)) (hs : (s : ℕ) / 2 ≠ L) :
    meanArrival L p s = 1 + ∑ t, (persistentWalk L hL p hp0 hp1).prob s t * meanArrival L p t := by
  have hsl := s.isLt
  have hp' : p ≠ 0 := hp.ne'
  by_cases h0 : (s : ℕ) / 2 = 0
  · rw [sum_prob_mul_zero hL hp0 hp1 s h0]
    rw [show (⟨3, by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨2 * 1 + 1, by omega⟩ from rfl,
      meanArrival_right 1 hL]
    unfold meanArrival
    simp only [h0, show ¬ ((0 : ℕ) = L) by omega, ↓reduceIte, CharP.cast_eq_zero, mul_zero,
      zero_mul, sub_zero]
    split_ifs <;> (push_cast; field_simp; ring)
  · rw [sum_prob_mul_inner hL hp0 hp1 s h0 hs]
    set k := (s : ℕ) / 2 with hk
    have hk1 : 1 ≤ k := by omega
    have hkL : k < L := by omega
    rw [show (⟨2 * k + 3, by omega⟩ : Fin (2 * L + 1 + 1)) = ⟨2 * (k + 1) + 1, by omega⟩ from
      Fin.ext (by simp only; omega), meanArrival_right (k + 1) (by omega)]
    have hleft : meanArrival L p ⟨2 * k - 2, by omega⟩ =
        ((L : ℝ) - (k - 1 : ℕ)) +
          ((L : ℝ) * (L - 1) - (k - 1 : ℕ) * (((k - 1 : ℕ) : ℝ) - 1)) * (1 - p) / p +
          2 * (k - 1 : ℕ) * (2 * p - 1) / p := by
      unfold meanArrival
      simp only [show (2 * k - 2) / 2 = k - 1 by omega, show ¬ (k - 1 = L) by omega,
        show ¬ ((2 * k - 2) % 2 = 1) by omega, ↓reduceIte]
    rw [hleft]
    unfold meanArrival
    simp only [hs, ↓reduceIte, ← hk]
    rw [Nat.cast_sub hk1]
    split_ifs <;> (push_cast; field_simp; ring)

-- the mean arrival time is the solution of the first-step equations
private lemma lintegral_arrivalTime_eq (hp : 0 < p) (x : Fin (2 * L + 1 + 1)) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
          {s | (s : ℕ) / 2 = L} 0 ω) ∂ℙ[persistentWalk L hL p hp0 hp1, x] < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
          {s | (s : ℕ) / 2 = L} 0 ω) ∂ℙ[persistentWalk L hL p hp0 hp1, x]).toReal =
        meanArrival L p x := by
  have H := MathlibExt.Probability.FiniteMarkovChain.lintegral_hittingAfter_unique
    (persistentWalk L hL p hp0 hp1) {s | (s : ℕ) / 2 = L} (ae_arrival hL hp0 hp1 hp)
  dsimp only at H
  obtain ⟨hfin, -, -, huniq⟩ := H
  refine ⟨hfin x, (congrFun (huniq (meanArrival L p) (fun y hy => meanArrival_eq hL hp0 hp1 hp y hy)
    (fun a ha => ?_)) x).symm⟩
  simp only [Set.mem_ofPred_eq] at ha
  simp [meanArrival, ha]

end Proofs

/-- **For $L \ge 1$ and $0 < p \le 1$, started at position $k < L$, the mean arrival time at $L$ is
$(L - k) + (L(L - 1) - k(k - 1))(1 - p)/p$ heading right, and that plus $2k(2p - 1)/p$ heading
left.** Let $L \ge 1$, $0 < p \le 1$, let $k < L$ be a position and $b \in \{0, 1\}$ a direction
($1$ heading right), and start the persistent walk at the number $b + 2k$ of the pair $(k, b)$ under
Mathlib's equivalence of $\{0, \dots, L\} \times \{0, 1\}$ with $\{0, \dots, 2L + 1\}$. The mean of
the first step at position $L$ (Lean's lower integral of the hitting time, $\infty$ on the paths
that never reach $L$) is finite and equals $(L - k) + (L(L - 1) - k(k - 1))(1 - p)/p$ when $b = 1$,
and $(L - k) + (L(L - 1) - k(k - 1))(1 - p)/p + 2k(2p - 1)/p$ when $b = 0$.

Source: derived here, with its proof. -/
theorem lintegral_arrivalTime {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (k : Fin (L + 1)) (hk : (k : ℕ) < L) (b : Fin 2) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
          {s | (s : ℕ) / 2 = L} 0 ω)
        ∂ℙ[persistentWalk L hL p hp.le hp1, Fin.cast (by omega) (finProdFinEquiv (k, b))] < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
          {s | (s : ℕ) / 2 = L} 0 ω)
        ∂ℙ[persistentWalk L hL p hp.le hp1, Fin.cast (by omega) (finProdFinEquiv (k, b))]).toReal =
        ((L : ℝ) - k) + ((L : ℝ) * (L - 1) - k * (k - 1)) * (1 - p) / p +
          if b = 1 then 0 else 2 * k * (2 * p - 1) / p := by
  obtain ⟨hfin, heq⟩ := lintegral_arrivalTime_eq hL hp.le hp1 hp
    (Fin.cast (by omega) (finProdFinEquiv (k, b)))
  refine ⟨hfin, ?_⟩
  rw [heq]
  have hval : ((Fin.cast (by omega) (finProdFinEquiv (k, b)) : Fin (2 * L + 1 + 1)) : ℕ) =
      b + 2 * k := rfl
  unfold meanArrival
  rw [hval]
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · simp only [Fin.val_zero, zero_add, show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte,
      show (2 * (k : ℕ)) / 2 = k by omega, show ¬ ((k : ℕ) = L) by omega,
      show ¬ ((2 * (k : ℕ)) % 2 = 1) by omega]
  · simp only [Fin.val_one, ↓reduceIte, show (1 + 2 * (k : ℕ)) / 2 = k by omega,
      show ¬ ((k : ℕ) = L) by omega, show (1 + 2 * (k : ℕ)) % 2 = 1 by omega, add_zero]

/-- **For $L \ge 1$ and $0 < p \le 1$, started at position $0$ in either direction, the mean arrival
time at $L$ is $L + L(L - 1)(1 - p)/p$.** Let $L \ge 1$, $0 < p \le 1$ and $b \in \{0, 1\}$, and
start the persistent walk at the number $b$ of the pair $(0, b)$. The mean of the first step at
position $L$ is finite and equals $L + L(L - 1)(1 - p)/p$.

Source: derived here, with its proof. -/
theorem lintegral_arrivalTime_zero {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (b : Fin 2) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
          {s | (s : ℕ) / 2 = L} 0 ω)
        ∂ℙ[persistentWalk L hL p hp.le hp1,
          Fin.cast (by omega) (finProdFinEquiv ((0 : Fin (L + 1)), b))] < ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * L + 1 + 1)) => ω n)
          {s | (s : ℕ) / 2 = L} 0 ω)
        ∂ℙ[persistentWalk L hL p hp.le hp1,
          Fin.cast (by omega) (finProdFinEquiv ((0 : Fin (L + 1)), b))]).toReal =
        L + L * (L - 1) * (1 - p) / p := by
  obtain ⟨hfin, heq⟩ := lintegral_arrivalTime hL hp hp1 0 (by simp; omega) b
  refine ⟨hfin, ?_⟩
  rw [heq]
  split_ifs <;> simp

end MathlibExt.Probability.PersistentCorridor
