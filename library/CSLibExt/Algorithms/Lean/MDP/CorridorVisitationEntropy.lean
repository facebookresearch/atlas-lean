/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How evenly can a discounted agent spread its visits along a corridor?

An agent walks along a corridor of rooms $0, \dots, N$. It starts in room $0$; in room $i$ it moves
to room $i + 1$ with probability $a(i)$ and stays with probability $1 - a(i)$, and room $N$ keeps
it. With a discount $0 \le \gamma < 1$, its discounted visits
$d(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(\text{room } s \text{ at time } t)$ form a law on
the rooms. How evenly the visits are spread is measured by the entropy $-\sum_s d(s) \log d(s)$.

* `corridor_mem_iff`: which move probabilities are allowed.
* `prefix_visits_ge`: whatever the move probabilities, the first $k$ rooms receive at least
  $1 - \gamma^k$ of the visits, for $k \le N + 1$.
* `exists_uniform_iff`: equal visits $1/(N + 1)$ in all rooms are possible exactly when
  $(N + 1)(1 - \gamma) \le 1$.
* `evenRooms`, `bestMoves`, `bestVisits`, `bestMoves_visits`, `entropy_le`: let
  $k = \min(N + 1, \lfloor 1/(1 - \gamma) \rfloor)$ and $m = N + 1 - k$. The policy that moves on
  with probability $\min(1, (1 - \gamma)(N - s)/\gamma)$ in room $s$ has the visits
  $(1 - \gamma)\gamma^s$ in each of the first $m$ rooms and $\gamma^m/k$ in each of the last $k$
  rooms, and no move probabilities give visits of larger entropy.

**Reading.** With $\gamma = 9/10$ and $20$ rooms, equal visits are impossible: room $0$ alone
receives at least $1/10$, more than $1/20$. The policy of the third item walks through the first
$10$ rooms without stopping, giving them the visits $(1/10)(9/10)^s$, and spreads the rest of the
mass, $(9/10)^{10}$, equally over the last $10$ rooms.

The corridor is the birth–death chain with no down steps. The move probabilities depend on the room
only.

## References

* E. Hazan, S. Kakade, K. Singh and A. Van Soest, *Provably efficient maximum entropy exploration*,
  Proceedings of the 36th International Conference on Machine Learning (2019), on policies whose
  discounted state distribution has large entropy.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.CorridorVisits

open Finset Matrix MathlibExt.Probability Cslib.Algorithms.Lean.MarkovDecision.Simplex
open scoped Fin.NatCast

variable {N : ℕ} {a : ℕ → ℝ}

-- the entries of the corridor matrix
private lemma prob_corridor (i j : Fin (N + 1)) :
    BirthDeathChain.prob a 0 N i j =
      (if (j : ℕ) = i + 1 then a i else 0) + (if (j : ℕ) = i then 1 - a i else 0) := by
  unfold BirthDeathChain.prob
  simp only [Pi.zero_apply, Fin.ext_iff, sub_zero]
  split_ifs <;> first | omega | simp_all

-- a sum over the rooms of a value at one room
private lemma sum_fin_ite (c : ℕ) (x : ℝ) :
    (∑ j : Fin (N + 1), if (j : ℕ) = c then x else 0) = if c < N + 1 then x else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = c then x else 0), sum_ite_eq']
  simp only [mem_range]

-- one step of the corridor chain
private lemma row_corridor (haN : a N = 0) (i : Fin (N + 1)) (u : ℕ → ℝ) :
    ∑ j, Matrix.of (BirthDeathChain.prob a 0 N) i j * u j =
      (1 - a i) * u i + a i * u (i + 1) := by
  have key : ∀ j : Fin (N + 1), Matrix.of (BirthDeathChain.prob a 0 N) i j * u j =
      (if (j : ℕ) = i + 1 then a i * u (i + 1) else 0) +
        (if (j : ℕ) = i then (1 - a i) * u i else 0) := by
    intro j
    rw [Matrix.of_apply, prob_corridor]
    split_ifs with h1 h2 <;> simp_all
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, sum_fin_ite, sum_fin_ite]
  have hi : (i : ℕ) < N + 1 := i.2
  by_cases h : (i : ℕ) + 1 < N + 1
  · simp only [h, hi, ite_true]
    ring
  · have hiN : (i : ℕ) = N := by omega
    simp [hiN, haN]

/-- **The corridor matrix with move probabilities $a$ is stochastic exactly when
$0 \le a(i) \le 1$ for $i < N$ and $a(N) = 0$.** On the rooms $0, \dots, N$, let the corridor
matrix send room $i$ to room $i + 1$ with probability $a(i)$ and keep it in room $i$ with
probability $1 - a(i)$, a move beyond room $N$ being dropped. Its rows are laws (nonnegative
entries summing to $1$) exactly when $0 \le a(i) \le 1$ for every $i < N$ and $a(N) = 0$.

Source: derived here. -/
theorem corridor_mem_iff :
    Matrix.of (BirthDeathChain.prob a 0 N) ∈ rowStochastic ℝ (Fin (N + 1)) ↔
      (∀ i < N, 0 ≤ a i ∧ a i ≤ 1) ∧ a N = 0 := by
  constructor
  · intro hP
    have hnn : ∀ i j : Fin (N + 1), 0 ≤ Matrix.of (BirthDeathChain.prob a 0 N) i j :=
      fun i j => nonneg_of_mem_rowStochastic hP
    have hlast := sum_row_of_mem_rowStochastic hP (Fin.last N)
    refine ⟨fun i hi => ⟨?_, ?_⟩, ?_⟩
    · have := hnn ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      simpa [prob_corridor] using this
    · have := hnn ⟨i, by omega⟩ ⟨i, by omega⟩
      simp [prob_corridor] at this
      linarith
    · rw [Finset.sum_congr rfl fun j _ => by rw [Matrix.of_apply, prob_corridor],
        Finset.sum_add_distrib, sum_fin_ite, sum_fin_ite] at hlast
      simp at hlast
      linarith
  · rintro ⟨ha, haN⟩
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => BirthDeathChain.of_prob_nonneg (a := a) (b := 0) (fun k hk => ?_) i j,
      fun i => ?_⟩
    · rcases lt_or_eq_of_le hk with hk | rfl
      · exact ⟨(ha k hk).1, le_rfl, by simp [(ha k hk).2]⟩
      · simp [haN]
    · have := row_corridor haN i (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      ring

-- the discounted visits of any chain satisfy the flow equation, tested against a function
private lemma sum_visitation_mul_eq {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S) (f : S → ℝ) :
    ∑ s, visitation hP hγ0 hγ1 s₀ s * f s =
      (1 - γ) * f s₀ + γ * ∑ s, visitation hP hγ0 hγ1 s₀ s * ∑ s', P s s' * f s' := by
  rw [sum_visitation_mul hP hγ0 hγ1, sum_visitation_mul hP hγ0 hγ1]
  have hW : mrpValue P hP hγ0 hγ1 (fun s => ∑ s', P s s' * f s') =
      fun s => ∑ s', P s s' * mrpValue P hP hγ0 hγ1 f s' := by
    symm
    refine eq_mrpValue hP hγ0 hγ1 fun s => ?_
    calc ∑ s', P s s' * mrpValue P hP hγ0 hγ1 f s'
        = ∑ s', P s s' * (f s' + γ * ∑ s'', P s' s'' * mrpValue P hP hγ0 hγ1 f s'') :=
          Finset.sum_congr rfl fun s' _ => by rw [← mrpValue_eq hP hγ0 hγ1 f s']
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s' _ => by ring
  rw [hW, mrpValue_eq hP hγ0 hγ1 f s₀]
  ring

-- a sum over the rooms as a sum over the first natural numbers
private lemma sum_fin_eq_range (g : Fin (N + 1) → ℝ) :
    ∑ s, g s = ∑ i ∈ range (N + 1), g (i : Fin (N + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => g (i : Fin (N + 1)))]
  exact Finset.sum_congr rfl fun s _ => by rw [Fin.cast_val_eq_self]

-- the cast of a room number to a room keeps the number
private lemma val_cast {i : ℕ} (hi : i < N + 1) : ((i : Fin (N + 1)) : ℕ) = i :=
  Fin.val_cast_of_lt hi

-- the mass of the first `k` rooms, through the flux out of room `k - 1`
private lemma prefix_identity (hP : Matrix.of (BirthDeathChain.prob a 0 N) ∈
    rowStochastic ℝ (Fin (N + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ N + 1) :
    (1 - γ) * ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) =
      (1 - γ) - γ * a (k - 1) * visitation hP hγ0 hγ1 0 ((k - 1 : ℕ) : Fin (N + 1)) := by
  have haN : a N = 0 := (corridor_mem_iff.1 hP).2
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun j => if j < k then 1 else 0 := ⟨_, rfl⟩
  have hu1 : ∀ j, j < k → u j = 1 := fun j hj => by simp [hu, hj]
  have hu0 : ∀ j, k ≤ j → u j = 0 := fun j hj => by simp [hu, not_lt.2 hj]
  have h := sum_visitation_mul_eq hP hγ0 hγ1 0 (fun s => u s)
  simp only [row_corridor haN] at h
  rw [sum_fin_eq_range, sum_fin_eq_range] at h
  have hc : ∀ i ∈ range (N + 1), ((i : Fin (N + 1)) : ℕ) = i :=
    fun i hi => val_cast (mem_range.1 hi)
  have e1 : ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
      u ((i : Fin (N + 1)) : ℕ) = ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
      u i := Finset.sum_congr rfl fun i hi => by rw [hc i hi]
  have e2 : ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
      ((1 - a ((i : Fin (N + 1)) : ℕ)) * u ((i : Fin (N + 1)) : ℕ) +
        a ((i : Fin (N + 1)) : ℕ) * u (((i : Fin (N + 1)) : ℕ) + 1)) =
      ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
        ((1 - a i) * u i + a i * u (i + 1)) := Finset.sum_congr rfl fun i hi => by rw [hc i hi]
  rw [e1, e2] at h
  -- the mass of the first `k` rooms
  have h1 : ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) * u i =
      ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hk]
    have hA : ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) * u i =
        ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) :=
      Finset.sum_congr rfl fun i hi => by rw [hu1 i (mem_range.1 hi), mul_one]
    have hB : ∑ i ∈ Ico k (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) * u i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hu0 i (mem_Ico.1 hi).1, mul_zero]
    rw [hA, hB, add_zero]
  -- one step keeps the mass except the flux out of room `k - 1`
  have h2 : ∀ i : ℕ, visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
      ((1 - a i) * u i + a i * u (i + 1)) =
      visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) * u i -
        (if i = k - 1 then a (k - 1) * visitation hP hγ0 hγ1 0 ((k - 1 : ℕ) : Fin (N + 1))
          else 0) := by
    intro i
    by_cases hi : i + 1 < k
    · rw [hu1 i (by omega), hu1 (i + 1) hi, ite_eq_right_iff.2 (fun h => absurd h (by omega))]
      ring
    · by_cases hi' : i = k - 1
      · subst hi'
        rw [hu1 _ (by omega), hu0 _ (by omega), ite_eq_left_iff.2 (fun h => absurd rfl h)]
        ring
      · rw [hu0 i (by omega), hu0 (i + 1) (by omega), ite_eq_right_iff.2 (fun h => absurd h hi')]
        ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, h1, Finset.sum_ite_eq',
    ite_eq_left_iff.2 (fun h => absurd (mem_range.2 (by omega)) h), Fin.val_zero,
    hu1 0 (by omega)] at h
  linear_combination h

-- the recursion of the visits: room `k` receives the flux of room `k - 1`
private lemma visit_rec (hP : Matrix.of (BirthDeathChain.prob a 0 N) ∈
    rowStochastic ℝ (Fin (N + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk : k ≤ N) :
    visitation hP hγ0 hγ1 0 (k : Fin (N + 1)) * (1 - γ + γ * a k) =
      if k = 0 then 1 - γ else γ * a (k - 1) * visitation hP hγ0 hγ1 0 ((k - 1 : ℕ) : Fin (N + 1))
      := by
  have hk1 := prefix_identity hP hγ0 hγ1 (k := k + 1) (by omega) (by omega)
  rw [Finset.sum_range_succ, Nat.add_sub_cancel] at hk1
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp only [Finset.range_zero, Finset.sum_empty, zero_add, ite_true] at hk1 ⊢
    linear_combination hk1
  · have hk0 := prefix_identity hP hγ0 hγ1 (k := k) hpos (by omega)
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    linear_combination hk1 - hk0

/-- **In a corridor, a discounted agent spends at least $1 - \gamma^k$ of its discounted visits in
the first $k$ rooms.** On the rooms $0, \dots, N$, let an agent start in room $0$ and, in room
$i$, move to room $i + 1$ with probability $a(i)$ and stay with probability $1 - a(i)$, where the
corridor matrix is stochastic, that is $0 \le a(i) \le 1$ for $i < N$ and $a(N) = 0$ (room $N$
keeps it). For $0 \le \gamma < 1$ let
$d(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(\text{room } s \text{ at time } t)$ be its
discounted visits. Then for every $k \le N + 1$, $\sum_{i < k} d(i) \ge 1 - \gamma^k$.

Source: derived here. -/
theorem prefix_visits_ge (hP : Matrix.of (BirthDeathChain.prob a 0 N) ∈
    rowStochastic ℝ (Fin (N + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ}
    (hk : k ≤ N + 1) :
    1 - γ ^ k ≤ ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) := by
  obtain ⟨ha, haN⟩ := corridor_mem_iff.1 hP
  have h1γ : 0 < 1 - γ := by linarith
  have hale : ∀ i ≤ N, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => by
    rcases lt_or_eq_of_le hi with hi | rfl
    · exact ha i hi
    · simp [haN]
  -- the flux into room `k` is at most `(1 - γ) γ ^ k`
  suffices H : ∀ k ≤ N + 1,
      (1 - γ) * (1 - ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1))) ≤ (1 - γ) * γ ^ k by
    have := H k hk
    nlinarith
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hid := prefix_identity hP hγ0 hγ1 (k := k + 1) (by omega) hk
    rw [Nat.add_sub_cancel] at hid
    have hF : (1 - γ) * (1 - ∑ i ∈ range k, visitation hP hγ0 hγ1 0 (i : Fin (N + 1))) =
        visitation hP hγ0 hγ1 0 (k : Fin (N + 1)) * (1 - γ + γ * a k) := by
      rw [visit_rec hP hγ0 hγ1 (by omega)]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      · rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
        linear_combination -(prefix_identity hP hγ0 hγ1 (k := k) hpos (by omega))
    have hd := visitation_nonneg hP hγ0 hγ1 0 (k : Fin (N + 1))
    obtain ⟨ha0, ha1⟩ := hale k (by omega)
    have := ih (by omega)
    rw [pow_succ]
    nlinarith [mul_nonneg (mul_nonneg h1γ.le (sub_nonneg.2 ha1)) hd]

/-- **Number of rooms that the best corridor policy visits evenly.** For a real number $\gamma$
and $N + 1$ rooms, $k = \min(N + 1, \lfloor 1/(1 - \gamma) \rfloor)$, where $\lfloor x \rfloor$
is the integer part of $x \ge 0$ and $0$ for $x < 0$, and $1/0 = 0$. For $0 \le \gamma < 1$ it
lies between $1$ and $N + 1$.

Source: introduced here as notation. -/
noncomputable def evenRooms (γ : ℝ) (N : ℕ) : ℕ := min (N + 1) ⌊(1 - γ)⁻¹⌋₊

/-- **Discounted visits of the best corridor policy.** For a real number $\gamma$, $N + 1$ rooms
$0, \dots, N$, $k$ the number of rooms visited evenly and $m = N + 1 - k$, room $s$ receives
$(1 - \gamma) \gamma^s$ when $s < m$ and $\gamma^m / k$ otherwise.

Source: introduced here as notation. -/
noncomputable def bestVisits (γ : ℝ) (N : ℕ) (s : ℕ) : ℝ :=
  if s < N + 1 - evenRooms γ N then (1 - γ) * γ ^ s
  else γ ^ (N + 1 - evenRooms γ N) / evenRooms γ N

/-- **Move probabilities of the best corridor policy.** For a real number $\gamma$ and $N + 1$
rooms, in room $s$ the policy moves on with probability
$\min(1, (1 - \gamma)(N - s)/\gamma)$, with $x/0 = 0$.

Source: introduced here as notation. -/
noncomputable def bestMoves (γ : ℝ) (N : ℕ) (s : ℕ) : ℝ := min 1 ((1 - γ) * ((N : ℝ) - s) / γ)

-- the number of rooms visited evenly: at least one, at most all, and `k (1 - γ) ≤ 1`; when it is
-- not all the rooms, `γ < k (1 - γ)`
private lemma evenRooms_facts {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    1 ≤ evenRooms γ N ∧ evenRooms γ N ≤ N + 1 ∧ (evenRooms γ N : ℝ) * (1 - γ) ≤ 1 ∧
      (evenRooms γ N < N + 1 → γ < (evenRooms γ N : ℝ) * (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hinv : 1 ≤ (1 - γ)⁻¹ := one_le_inv₀ h1γ |>.2 (by linarith)
  refine ⟨le_min (by omega) (Nat.le_floor (by simpa using hinv)), min_le_left _ _, ?_, ?_⟩
  · have hk : (evenRooms γ N : ℝ) ≤ (1 - γ)⁻¹ :=
      (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    calc (evenRooms γ N : ℝ) * (1 - γ) ≤ (1 - γ)⁻¹ * (1 - γ) := by gcongr
      _ = 1 := inv_mul_cancel₀ h1γ.ne'
  · intro hlt
    have hk : evenRooms γ N = ⌊(1 - γ)⁻¹⌋₊ := by
      unfold evenRooms at hlt ⊢
      omega
    have hlt' : (1 - γ)⁻¹ < (evenRooms γ N : ℝ) + 1 := by
      rw [hk]
      exact Nat.lt_floor_add_one _
    have := mul_lt_mul_of_pos_right hlt' h1γ
    rw [inv_mul_cancel₀ h1γ.ne'] at this
    linarith

-- the move probabilities of the best policy are probabilities, and room `N` keeps the agent
private lemma bestMoves_mem {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ i < N, 0 ≤ bestMoves γ N i ∧ bestMoves γ N i ≤ 1) ∧ bestMoves γ N N = 0 := by
  refine ⟨fun i hi => ⟨le_min zero_le_one ?_, min_le_left _ _⟩, ?_⟩
  · have : (0 : ℝ) ≤ (N : ℝ) - i := by
      have : (i : ℝ) ≤ N := by exact_mod_cast hi.le
      linarith
    exact div_nonneg (mul_nonneg (by linarith) this) hγ0
  · simp [bestMoves]

-- before the rooms visited evenly, the best policy always moves on
private lemma bestMoves_eq_one {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {i : ℕ}
    (hi : i + evenRooms γ N < N + 1) : bestMoves γ N i = 1 := by
  obtain ⟨-, -, -, hlt⟩ := evenRooms_facts (N := N) hγ.le hγ1
  have hK := hlt (by omega)
  have hNi : (evenRooms γ N : ℝ) ≤ (N : ℝ) - i := by
    have : ((i + evenRooms γ N : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : i + evenRooms γ N ≤ N)
    push_cast at this
    linarith
  refine min_eq_left ?_
  rw [le_div_iff₀ hγ, one_mul]
  nlinarith

-- in the rooms visited evenly, `γ` times the move probability is `(1 - γ)(N - i)`
private lemma mul_bestMoves_tail {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {i : ℕ}
    (hi1 : N + 1 ≤ i + evenRooms γ N) (hi2 : i ≤ N) :
    γ * bestMoves γ N i = (1 - γ) * ((N : ℝ) - i) := by
  obtain ⟨hK1, -, hK, -⟩ := evenRooms_facts (N := N) hγ0 hγ1
  have hNi : (N : ℝ) - i ≤ (evenRooms γ N : ℝ) - 1 := by
    have : ((N + 1 : ℕ) : ℝ) ≤ ((i + evenRooms γ N : ℕ) : ℝ) := by exact_mod_cast hi1
    push_cast at this
    linarith
  rcases eq_or_lt_of_le hγ0 with rfl | hγ
  · have hK1' : (1 : ℝ) ≤ evenRooms 0 N := by exact_mod_cast hK1
    simp only [sub_zero, mul_one] at hK
    have hi : (i : ℝ) = N := by
      have : (i : ℝ) ≤ N := by exact_mod_cast hi2
      linarith
    rw [hi, zero_mul]
    ring
  · have hx : (1 - γ) * ((N : ℝ) - i) / γ ≤ 1 := by
      rw [div_le_iff₀ hγ, one_mul]
      nlinarith
    rw [bestMoves, min_eq_right hx]
    field_simp

-- the visits of the best policy satisfy the recursion of the corridor
private lemma bestVisits_rec {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk : k ≤ N) :
    bestVisits γ N k * (1 - γ + γ * bestMoves γ N k) =
      if k = 0 then 1 - γ else γ * bestMoves γ N (k - 1) * bestVisits γ N (k - 1) := by
  obtain ⟨hK1, hKN, hK, -⟩ := evenRooms_facts (N := N) hγ0 hγ1
  set K := evenRooms γ N with hKdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  rcases eq_or_lt_of_le hγ0 with rfl | hγ
  · -- discount `0`: the agent stays in room `0`
    have hK1' : K = 1 := by
      have : (K : ℝ) ≤ 1 := by simpa using hK
      have : K ≤ 1 := by exact_mod_cast this
      omega
    have hbv : ∀ j, bestVisits 0 N j = if j < N then (0 : ℝ) ^ j else 0 ^ N := by
      intro j
      simp only [bestVisits, ← hKdef, hK1', Nat.add_sub_cancel, Nat.cast_one, div_one, sub_zero,
        one_mul]
    rw [hbv, zero_mul, add_zero, sub_zero, mul_one]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
      by_cases hN : 0 < N
      · rw [ite_eq_left_iff.2 (fun h => absurd hN h), pow_zero]
      · rw [ite_eq_right_iff.2 (fun h => absurd h hN), show N = 0 by omega, pow_zero]
    · simp only [show k ≠ 0 by omega, ↓reduceIte, zero_mul]
      split_ifs <;> exact zero_pow (by omega)
  · by_cases hkm : k + K < N + 1
    · -- before the rooms visited evenly
      rw [bestMoves_eq_one hγ hγ1 hkm]
      have hk0 : k < N + 1 - K := by omega
      simp only [bestVisits, ← hKdef, hk0, ↓reduceIte]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      · rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)),
          bestMoves_eq_one hγ hγ1 (by omega : k - 1 + K < N + 1),
          ite_eq_left_iff.2 (fun h => absurd (show k - 1 < N + 1 - K by omega) h)]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    · -- in the rooms visited evenly
      have hmul := mul_bestMoves_tail hγ0 hγ1 (by omega : N + 1 ≤ k + K) hk
      have hcast : ((N + 1 - K : ℕ) : ℝ) = N + 1 - K := by
        rw [Nat.cast_sub hKN]
        push_cast
        ring
      have hk0 : ¬ k < N + 1 - K := by omega
      simp only [bestVisits, ← hKdef, hk0, ↓reduceIte]
      rw [mul_add, show γ ^ (N + 1 - K) / K * (γ * bestMoves γ N k) =
        γ ^ (N + 1 - K) / K * ((1 - γ) * ((N : ℝ) - k)) by rw [hmul]]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hK0 : K = N + 1 := by omega
        simp only [ite_true, hK0, Nat.sub_self, pow_zero, Nat.cast_zero, sub_zero]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
        by_cases hkm' : k - 1 + K < N + 1
        · have hk1 : k - 1 < N + 1 - K := by omega
          rw [bestMoves_eq_one hγ hγ1 hkm']
          simp only [hk1, ↓reduceIte]
          have hkeq : k = N + 1 - K := by omega
          have hk' : (k : ℝ) = N + 1 - K := by rw [hkeq, hcast]
          obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [← hkeq, hk', hj, Nat.add_sub_cancel, pow_succ]
          field_simp
          ring
        · rw [ite_eq_right_iff.2 (fun h => absurd h (show ¬ k - 1 < N + 1 - K by omega))]
          have hmul' := mul_bestMoves_tail hγ0 hγ1 (by omega : N + 1 ≤ k - 1 + K) (by omega)
          rw [show γ * bestMoves γ N (k - 1) * (γ ^ (N + 1 - K) / K) =
            (γ * bestMoves γ N (k - 1)) * (γ ^ (N + 1 - K) / K) by ring, hmul',
            Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast
          field_simp
          ring

-- the move probabilities of the best policy give positive factors in the recursion
private lemma best_factor_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk : k ≤ N) :
    0 < 1 - γ + γ * bestMoves γ N k := by
  have h0 : 0 ≤ bestMoves γ N k := by
    rcases lt_or_eq_of_le hk with hk | hk
    · exact ((bestMoves_mem hγ0 hγ1).1 k hk).1
    · rw [hk, (bestMoves_mem (N := N) hγ0 hγ1).2]
  nlinarith

/-- **The best corridor policy, which in room $s$ moves on with probability
$\min(1, (1 - \gamma)(N - s)/\gamma)$, has the discounted visits $(1 - \gamma)\gamma^s$ for
$s < m$ and $\gamma^m/k$ for $s \ge m$, where $k = \min(N + 1, \lfloor 1/(1 - \gamma) \rfloor)$
and $m = N + 1 - k$.** On the rooms $0, \dots, N$, for $0 \le \gamma < 1$, the corridor matrix of
these move probabilities is stochastic, and its discounted visits from room $0$,
$d(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(\text{room } s \text{ at time } t)$, are the
stated numbers. The quotient by $\gamma = 0$ is taken to be $0$.

Source: derived here. -/
theorem bestMoves_visits {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Matrix.of (BirthDeathChain.prob (bestMoves γ N) 0 N) ∈ rowStochastic ℝ (Fin (N + 1)) ∧
    ∀ (hP : Matrix.of (BirthDeathChain.prob (bestMoves γ N) 0 N) ∈ rowStochastic ℝ (Fin (N + 1)))
      (s : Fin (N + 1)), visitation hP hγ0 hγ1 0 s = bestVisits γ N s := by
  refine ⟨corridor_mem_iff.2 (bestMoves_mem hγ0 hγ1), fun hP s => ?_⟩
  have key : ∀ k ≤ N, visitation hP hγ0 hγ1 0 (k : Fin (N + 1)) = bestVisits γ N k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := visit_rec hP hγ0 hγ1 hk
      have h2 := bestVisits_rec hγ0 hγ1 hk
      rw [ite_eq_left_iff.2 (fun h => absurd rfl h)] at h1 h2
      exact mul_right_cancel₀ (best_factor_pos hγ0 hγ1 hk).ne' (h1.trans h2.symm)
    | succ k ih =>
      intro hk
      have h1 := visit_rec hP hγ0 hγ1 hk
      have h2 := bestVisits_rec hγ0 hγ1 hk
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
      rw [ih (by omega)] at h1
      exact mul_right_cancel₀ (best_factor_pos hγ0 hγ1 hk).ne' (h1.trans h2.symm)
  rw [← key s (by omega), Fin.cast_val_eq_self]

-- Gibbs' inequality for one term
private lemma negMulLog_le {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    Real.negMulLog d ≤ d * -Real.log b + b - d := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [hb.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hb hd)
    rw [Real.log_div hb.ne' hd.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hd.le
    rw [Real.negMulLog]
    field_simp at h'
    nlinarith

/-- **For $0 \le \gamma < 1$ and every corridor policy, the entropy of the discounted visits is at
most that of the policy which in room $s$ moves on with probability
$\min(1, (1 - \gamma)(N - s)/\gamma)$.** On the rooms $0, \dots, N$, let an agent start in room $0$
and, in room $i$, move to room $i + 1$ with probability $a(i)$ and stay otherwise, where the
corridor matrix is stochastic ($0 \le a(i) \le 1$ for $i < N$ and $a(N) = 0$), and let
$0 \le \gamma < 1$. With $d$ its discounted visits and $d^*$ the visits of the best policy
($(1 - \gamma)\gamma^s$ for $s < m$ and $\gamma^m/k$ for $s \ge m$,
$k = \min(N + 1, \lfloor 1/(1 - \gamma) \rfloor)$, $m = N + 1 - k$),
$$-\sum_s d(s) \log d(s) \le -\sum_s d^*(s) \log d^*(s),$$
with $0 \log 0 = 0$.

Source: derived here. -/
theorem entropy_le (hP : Matrix.of (BirthDeathChain.prob a 0 N) ∈
    rowStochastic ℝ (Fin (N + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑ s, Real.negMulLog (visitation hP hγ0 hγ1 0 s) ≤
      ∑ s : Fin (N + 1), Real.negMulLog (bestVisits γ N s) := by
  obtain ⟨hPb, hb⟩ := bestMoves_visits (N := N) hγ0 hγ1
  rw [sum_fin_eq_range, sum_fin_eq_range]
  have hc : ∀ i ∈ range (N + 1), ((i : Fin (N + 1)) : ℕ) = i :=
    fun i hi => val_cast (mem_range.1 hi)
  have e2 : ∑ i ∈ range (N + 1), Real.negMulLog (bestVisits γ N ((i : Fin (N + 1)) : ℕ)) =
      ∑ i ∈ range (N + 1), Real.negMulLog (bestVisits γ N i) :=
    Finset.sum_congr rfl fun i hi => by rw [hc i hi]
  rw [e2]
  rcases eq_or_lt_of_le hγ0 with rfl | hγ
  · -- discount `0`: every policy has the visits of the best one
    refine le_of_eq (Finset.sum_congr rfl fun k hk => ?_)
    have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h1 := visit_rec hP hγ0 hγ1 hk'
    have h2 := bestVisits_rec hγ0 hγ1 hk'
    simp only [zero_mul, add_zero, sub_zero, mul_one] at h1 h2
    rw [h1, h2]
  · obtain ⟨hK1, hKN, -, hlt⟩ := evenRooms_facts (N := N) hγ0 hγ1
    have hKpos : (0 : ℝ) < evenRooms γ N := by exact_mod_cast hK1
    have hbpos : ∀ i, 0 < bestVisits γ N i := by
      intro i
      unfold bestVisits
      split_ifs
      · exact mul_pos (by linarith) (pow_pos hγ _)
      · exact div_pos (pow_pos hγ _) hKpos
    have hsum_e : ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) = 1 := by
      rw [← sum_fin_eq_range (fun s => visitation hP hγ0 hγ1 0 s)]
      exact sum_visitation hP hγ0 hγ1 0
    have hsum_b : ∑ i ∈ range (N + 1), bestVisits γ N i = 1 := by
      have := sum_visitation hPb hγ0 hγ1 0
      rw [sum_fin_eq_range] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i hi => by rw [hb hPb, hc i hi]
    -- the visits of the best policy in the first rooms
    have hpre_b : ∀ k, k + evenRooms γ N ≤ N + 1 →
        ∑ i ∈ range k, bestVisits γ N i = 1 - γ ^ k := by
      intro k hk
      rw [← mul_neg_geom_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i < N + 1 - evenRooms γ N := by simp at hi; omega
      simp only [bestVisits, this, ↓reduceIte]
    -- Gibbs' inequality
    have hG : ∑ i ∈ range (N + 1), Real.negMulLog (visitation hP hγ0 hγ1 0 (i : Fin (N + 1))) ≤
        ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
          -Real.log (bestVisits γ N i) := by
      calc _ ≤ ∑ i ∈ range (N + 1), (visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
              -Real.log (bestVisits γ N i) + bestVisits γ N i -
                visitation hP hγ0 hγ1 0 (i : Fin (N + 1))) :=
            Finset.sum_le_sum fun i _ => negMulLog_le (hbpos i) (visitation_nonneg hP hγ0 hγ1 0 _)
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_e, hsum_b]
            ring
    -- summation by parts against the increasing weights `-log d*`
    have hA : ∑ i ∈ range (N + 1), visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) *
          -Real.log (bestVisits γ N i) ≤
        ∑ i ∈ range (N + 1), bestVisits γ N i * -Real.log (bestVisits γ N i) := by
      have habel := Finset.sum_range_by_parts' (fun i => visitation hP hγ0 hγ1 0
        (i : Fin (N + 1)) - bestVisits γ N i) (fun i => -Real.log (bestVisits γ N i)) (N + 1)
      simp only [smul_eq_mul, Nat.add_sub_cancel] at habel
      rw [Finset.sum_sub_distrib, hsum_e, hsum_b, sub_self, zero_mul, zero_sub] at habel
      have hterm : ∀ k ∈ range N, 0 ≤ (∑ i ∈ range (k + 1),
            (visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) - bestVisits γ N i)) *
          (-Real.log (bestVisits γ N (k + 1)) - -Real.log (bestVisits γ N k)) := by
        intro k hk
        rw [mul_comm]
        have hkN : k < N := mem_range.1 hk
        by_cases hkm : k + 1 + evenRooms γ N ≤ N + 1
        · refine mul_nonneg ?_ ?_
          · have hle : bestVisits γ N (k + 1) ≤ bestVisits γ N k := by
              have hk0 : k < N + 1 - evenRooms γ N := by omega
              by_cases hk1 : k + 1 < N + 1 - evenRooms γ N
              · simp only [bestVisits, hk0, hk1, ↓reduceIte, pow_succ]
                have := mul_pos (by linarith : (0 : ℝ) < 1 - γ) (pow_pos hγ k)
                nlinarith
              · have hm : N + 1 - evenRooms γ N = k + 1 := by omega
                simp only [bestVisits, hm, lt_self_iff_false, Nat.lt_add_one, ↓reduceIte]
                rw [div_le_iff₀ hKpos, pow_succ]
                have := hlt (by omega)
                have := pow_pos hγ k
                nlinarith
            have := Real.log_le_log (hbpos _) hle
            linarith
          · rw [Finset.sum_sub_distrib, hpre_b (k + 1) hkm]
            linarith [prefix_visits_ge hP hγ0 hγ1 (k := k + 1) (by omega)]
        · have h1 : ¬ k < N + 1 - evenRooms γ N := by omega
          have h2 : ¬ k + 1 < N + 1 - evenRooms γ N := by omega
          simp only [bestVisits, h1, h2, ↓reduceIte, sub_self, zero_mul, le_refl]
      have hneg : ∑ i ∈ range (N + 1), (visitation hP hγ0 hγ1 0 (i : Fin (N + 1)) -
          bestVisits γ N i) * -Real.log (bestVisits γ N i) ≤ 0 := by
        rw [habel]
        linarith [Finset.sum_nonneg hterm]
      simp only [sub_mul, Finset.sum_sub_distrib] at hneg
      linarith
    refine hG.trans (hA.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
    rw [Real.negMulLog]
    ring

/-- **A corridor policy can make the discounted visits of all $N + 1$ rooms equal exactly when
$(N + 1)(1 - \gamma) \le 1$.** On the rooms $0, \dots, N$, for $0 \le \gamma < 1$, there are
move probabilities $a$ whose corridor matrix is stochastic ($0 \le a(i) \le 1$ for $i < N$ and
$a(N) = 0$) and whose discounted visits from room $0$ are $1/(N + 1)$ in every room, exactly when
$(N + 1)(1 - \gamma) \le 1$.

Source: derived here. -/
theorem exists_uniform_iff {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∃ (a : ℕ → ℝ) (hP : Matrix.of (BirthDeathChain.prob a 0 N) ∈ rowStochastic ℝ (Fin (N + 1))),
      ∀ s, visitation hP hγ0 hγ1 0 s = 1 / (N + 1)) ↔ (N + 1) * (1 - γ) ≤ 1 := by
  constructor
  · rintro ⟨a, hP, hu⟩
    have h := prefix_visits_ge hP hγ0 hγ1 (k := 1) (by omega)
    rw [Finset.sum_range_one, pow_one, hu] at h
    have hN : (0 : ℝ) < N + 1 := by positivity
    rw [le_div_iff₀ hN] at h
    linarith
  · intro h
    obtain ⟨hPb, hb⟩ := bestMoves_visits (N := N) hγ0 hγ1
    have h1γ : 0 < 1 - γ := by linarith
    have hK : evenRooms γ N = N + 1 := by
      refine min_eq_left (Nat.le_floor ?_)
      rw [le_inv_comm₀ (by positivity) h1γ]
      push_cast
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    refine ⟨bestMoves γ N, hPb, fun s => ?_⟩
    rw [hb hPb s, bestVisits, hK]
    simp

end Cslib.Algorithms.Lean.MarkovDecision.CorridorVisits
