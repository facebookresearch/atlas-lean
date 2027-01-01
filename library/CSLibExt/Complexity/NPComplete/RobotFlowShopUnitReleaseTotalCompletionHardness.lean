/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.ProdSigma
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to the unit robot flow shop with release dates and total completion time

The reduction is derived here and starts from binary PARTITION. It proves NP-hardness for numbers
written in binary, not strong NP-hardness.

Let `a₀, …, aₙ₋₁` be the entries, `E` a number larger than twice their sum and `M` a multiple of
`E` larger than `n³ E`. The jobs are

* two jobs on each level `i < n`, released at `0`, with transport times `M + E i` and
  `M + E i + 2 aᵢ`;
* one job with transport time `1`, released at half the total transport time of the levels;
* one job, released at `0`, whose transport takes so long that it has to be the last one.

All transport times are positive, so the machines never delay the robot and only the order of the
transports matters (`feasible_iff`).

Let `S` be a set of entries with half of the sum. The longer jobs of the levels in `S` and the
shorter jobs of the other levels exactly fill the time before the released job. If the other jobs
follow it, both sides in order of level, then the total completion time does not depend on `S`
(`schedule_of_subset`). This is the bound of the instance.

Conversely, two jobs on the same side of the released job delay the total by at least the shorter
of their transport times. This delay is least when every level has one job on each side
(`split_cost`). Hence a schedule within the bound exactly fills the time before the released job
(`balance`): a shorter load leaves the robot idle and delays the last job, a longer one delays the
released job and all jobs after it. The remainder modulo `E` of the time filled gives a set of
entries with half of the sum (`subset_of_schedule`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

open Finset

/-! ### Transports on one robot -/

/-- The transports of distinct jobs, starting at `s` and lasting `t`, do not overlap. -/
private def Apart {J : Type} (t s : J → ℕ) : Prop :=
  ∀ j k, j ≠ k → s j + t j ≤ s k ∨ s k + t k ≤ s j

-- From time `u` on the robot carries the jobs of `A` one after the other. The first of two jobs
-- delays the second by at least the shorter of the two transport times.
private theorem block_cost {J : Type} {t s : J → ℕ} (pos : ∀ j, 0 < t j)
    (apart : Apart t s) {u : ℕ} (A : Finset J) (hA : ∀ j ∈ A, u ≤ s j) :
    (∀ v, u ≤ v → (∀ j ∈ A, s j + t j ≤ v) → u + ∑ j ∈ A, t j ≤ v) ∧
      2 * (#A * u) + ∑ j ∈ A, t j + ∑ j ∈ A, ∑ k ∈ A, min (t j) (t k) ≤
        2 * ∑ j ∈ A, (s j + t j) := by
  classical
  induction A using Finset.induction_on_max_value s with
  | empty => simp
  | insert a A ha hmax ih =>
    obtain ⟨load, cost⟩ := ih fun j hj => hA j (mem_insert_of_mem hj)
    have start := load _ (hA a (mem_insert_self a A)) fun j hj => by
      have := hmax j hj
      have := pos a
      exact (apart j a (ne_of_mem_of_not_mem hj ha)).resolve_right (by omega)
    refine ⟨fun v _ hv => ?_, ?_⟩
    · have := hv a (mem_insert_self a A)
      rw [sum_insert ha]
      omega
    · have row : ∑ k ∈ A, min (t a) (t k) ≤ ∑ k ∈ A, t k := sum_le_sum fun _ _ => min_le_right _ _
      have col : ∑ j ∈ A, min (t j) (t a) ≤ ∑ j ∈ A, t j := sum_le_sum fun _ _ => min_le_left _ _
      simp only [sum_insert ha, card_insert_of_notMem ha, sum_add_distrib, min_self, add_mul,
        one_mul] at cost ⊢
      omega

-- Count the common parts of the transport times one time unit at a time.
private theorem sum_min {J : Type} (A : Finset J) (q : J → ℕ) {N : ℕ} (hN : ∀ j ∈ A, q j ≤ N) :
    ∑ j ∈ A, ∑ k ∈ A, min (q j) (q k) =
      ∑ x ∈ range N, (∑ j ∈ A, if x < q j then 1 else 0) * ∑ j ∈ A, if x < q j then 1 else 0 := by
  simp only [sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have : (range N).filter (fun x => x < q j ∧ x < q k) = range (min (q j) (q k)) := by
    ext x
    have := hN j hj
    simp only [mem_filter, mem_range]
    omega
  simp only [ite_zero_mul_ite_zero, one_mul]
  rw [← card_filter, this, card_range]

-- Two numbers with a given sum have the least sum of squares when they differ by at most one.
private theorem sq_balanced {a d u v : ℕ} (h : a + d = u + v) (h₀ : v ≤ u) (h₁ : u ≤ v + 1) :
    u * u + v * v ≤ a * a + d * d := by
  obtain rfl | rfl : u = v ∨ u = v + 1 := by omega
  · nlinarith [sq_nonneg ((a : ℤ) - d)]
  · rcases Nat.lt_or_ge v a with ha | ha
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain rfl : v = d + x := by omega
      nlinarith
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain rfl : d = a + x + x + 1 := by omega
      nlinarith

-- No division of the jobs into two sides has less delay than one job of each level on each side.
private theorem split_cost {n : ℕ} (q : Fin n × Bool → ℕ) (step : ∀ i, q (i, false) ≤ q (i, true))
    (levels : ∀ i j, i < j → q (i, true) ≤ q (j, false)) (A : Finset (Fin n × Bool)) :
    ∑ b, ∑ i, ∑ j, min (q (i, b)) (q (j, b)) ≤
      ∑ j ∈ A, ∑ k ∈ A, min (q j) (q k) + ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, min (q j) (q k) := by
  have le_sum (w) : q w ≤ ∑ w, q w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
  rw [Fintype.sum_bool, sum_min A q fun w _ => le_sum w, sum_min Aᶜ q fun w _ => le_sum w,
    sum_min univ (fun i => q (i, true)) fun i _ => le_sum (i, true),
    sum_min univ (fun i => q (i, false)) fun i _ => le_sum (i, false),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sq_balanced ?_ ?_ ?_
  · rw [sum_add_sum_compl, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
  · refine sum_le_sum fun i _ => ?_
    have := step i
    split_ifs <;> omega
  · -- At most one level has `x` between its two transport times.
    have one : #{i | q (i, false) ≤ x ∧ x < q (i, true)} ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · have := levels i j h
        omega
      · exact h
      · have := levels j i h
        omega
    rw [card_filter] at one
    refine le_trans ?_ (Nat.add_le_add_left one _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> omega

-- The delays on one side when its transport times increase.
private theorem sum_min_monotone {n : ℕ} (f : Fin n → ℕ) (hf : Monotone f) :
    ∑ i, ∑ j, min (f i) (f j) + ∑ i, f i = 2 * ∑ i : Fin n, (n - i) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i => f i.castSucc) fun i j h => hf (Fin.castSucc_le_castSucc_iff.mpr h)
    have last (i : Fin n) : f i.castSucc ≤ f (Fin.last n) := hf (Fin.le_last _)
    have weight (i : Fin n) : (n + 1 - (i.castSucc : ℕ)) * f i.castSucc =
        (n - i) * f i.castSucc + f i.castSucc := by
      rw [Fin.val_castSucc, show n + 1 - (i : ℕ) = n - i + 1 by omega, add_mul, one_mul]
    simp only [Fin.sum_univ_castSucc, sum_add_distrib, weight, min_eq_left (last _),
      min_eq_right (last _), min_self, Fin.val_last] at hi ⊢
    rw [show n + 1 - n = 1 by omega, one_mul]
    omega

/-! ### The jobs of a list of entries -/

/-- The two jobs on each of `n` levels, of which `(i, true)` has the longer transport, the released
job `inr false` and the last job `inr true`. -/
private abbrev Jobs (n : ℕ) := (Fin n × Bool) ⊕ Bool

variable {n : ℕ} (a : Fin n → ℕ) (M E : ℕ)

/-- The transport times on the levels without their common part `M`. -/
private def extra (w : Fin n × Bool) : ℕ := E * w.1 + if w.2 then 2 * a w.1 else 0

/-- Half the total transport time on the levels. -/
private def half : ℕ := ∑ i : Fin n, (M + (E * i + a i))

/-- The total completion time when the transports before the released job take exactly `half`
and every level has one job on each side, apart from the transport time of the last job. -/
private def ideal : ℕ :=
  2 * ∑ i : Fin n, (n - i) * (M + (E * i + a i)) + (n + 2) * (half a M E + 1) + half a M E

/-- The transport times. -/
private def time : Jobs n → ℕ
  | .inl w => M + extra a E w
  | .inr false => 1
  | .inr true => ideal a M E + 1

/-- The release dates. -/
private def release : Jobs n → ℕ
  | .inr false => half a M E
  | _ => 0

variable {a M E}

private theorem extra_add_extra (i : Fin n) :
    extra a E (i, false) + extra a E (i, true) = 2 * (E * i + a i) := by
  simp only [extra, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem sum_extra : ∑ w, extra a E w = 2 * ∑ i : Fin n, (E * i + a i) := by
  simp only [Fintype.sum_prod_type_right, Fintype.sum_bool, ← sum_add_distrib, mul_sum,
    add_comm (extra a E (_, true)), extra_add_extra]

private theorem extra_cost (hE : 2 * ∑ i, a i < E) (A : Finset (Fin n × Bool)) :
    4 * ∑ i : Fin n, (n - i) * (E * i + a i) ≤
      ∑ j ∈ A, ∑ k ∈ A, min (extra a E j) (extra a E k) +
        ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, min (extra a E j) (extra a E k) + ∑ w, extra a E w := by
  have step (i : Fin n) : extra a E (i, false) ≤ extra a E (i, true) := by simp [extra]
  have levels (i j : Fin n) (h : i < j) : extra a E (i, true) ≤ extra a E (j, false) := by
    have h₁ := Nat.mul_le_mul_left E (show (i : ℕ) + 1 ≤ j from h)
    have h₂ := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [Nat.mul_succ] at h₁
    simp only [extra, ↓reduceIte, Bool.false_eq_true]
    omega
  have mono (b : Bool) : Monotone fun i => extra a E (i, b) := by
    refine monotone_iff_forall_lt.mpr fun i j h => ?_
    have := levels i j h
    have := step i
    have := step j
    cases b <;> omega
  have h := split_cost _ step levels A
  have h₀ := sum_min_monotone _ (mono false)
  have h₁ := sum_min_monotone _ (mono true)
  have h₂ : ∑ i : Fin n, (n - i) * (E * i + a i) * 2 =
      ∑ i : Fin n, (n - i) * extra a E (i, false) + ∑ i : Fin n, (n - i) * extra a E (i, true) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add, extra_add_extra]; ring
  rw [← sum_mul] at h₂
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  rw [Fintype.sum_bool] at h
  omega

private theorem half_eq : half a M E = n * M + ∑ i : Fin n, (E * i + a i) := by
  rw [half, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem two_mul_ideal : 2 * ideal a M E = 2 * (n * (n + 1) * M) +
    4 * ∑ i : Fin n, (n - i) * (E * i + a i) + 2 * ((n + 2) * (half a M E + 1)) +
      2 * half a M E := by
  have h := congrArg (· * M) (sum_min_monotone (fun _ : Fin n => 1) monotone_const)
  simp only [min_self, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  simp only [ideal, mul_add (_ - _) M, sum_add_distrib, ← sum_mul]
  linarith

/-! ### A schedule within the bound gives a set of entries -/

-- Before the released job, which starts at `u ≥ T`, go `α` jobs with transport times `α * M + X`,
-- and after it `β` jobs. Unless they exactly fill the time up to `T`, the cost is too high.
private theorem balance {n α β M X Y Q T u : ℕ} (hn : α + β = 2 * n) (hq : X + Y = 2 * Q)
    (hT : T = n * M + Q) (h₀ : T ≤ u) (h₁ : α * M + X ≤ u) (hM : (n + 1) * Q + 2 ≤ M)
    (cost : (α * α + α + β * β + β) * M + 2 * ((β + 2) * (u + 1)) + 2 * (β * M + Y) ≤
      2 * (n * (n + 1) * M) + 2 * ((n + 2) * (T + 1)) + 2 * T) : α * M + X = T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₀
  subst hT
  rcases le_or_gt n β with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain rfl : n = α + c := by omega
    have h₂ : 0 ≤ c * c * M := Nat.zero_le _
    have h₃ : 0 ≤ c * ((α + c) * M + Q) := Nat.zero_le _
    have h₄ : 0 ≤ (α + c + c) * d := Nat.zero_le _
    apply le_antisymm <;> linarith
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain rfl : α = β + (c + 1) + (c + 1) := by omega
    have h₂ := Nat.mul_le_mul_left (β + 2) h₁
    have h₃ := Nat.mul_le_mul_left (c + 1) hM
    have h₄ : 0 ≤ c * (β + c + 1 + 1) * Q := Nat.zero_le _
    have h₅ : 0 ≤ (β + 1) * X := Nat.zero_le _
    linarith

private theorem subset_of_schedule (hE : 2 * ∑ i, a i < E)
    (hM : (n + 1) * ∑ i : Fin n, (E * i + a i) + 2 ≤ M) (hd : E ∣ M) {s : Jobs n → ℕ}
    (rel : ∀ j, release a M E j ≤ s j) (apart : Apart (time a M E) s)
    (cost : ∑ j, (s j + time a M E j) ≤ 2 * ideal a M E + 1) :
    ∃ S : Finset (Fin n), ∑ i ∈ S, 2 * a i = ∑ i, a i := by
  let f (w : Fin n × Bool) : ℕ := s (.inl w)
  let q : Fin n × Bool → ℕ := extra a E
  let u := s (.inr false)
  let z := s (.inr true)
  have hu : half a M E ≤ u := rel (.inr false)
  have hf : Apart (fun w => M + q w) f := fun v w h => apart (.inl v) (.inl w) (by simpa using h)
  have pos (w) : 0 < M + q w := by omega
  -- The job with the longest transport is the last one.
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at cost
  change ∑ w, (f w + (M + q w)) + (z + (ideal a M E + 1) + (u + 1)) ≤ _ at cost
  have last (w) : f w + (M + q w) ≤ z := by
    have := single_le_sum (f := fun w => f w + (M + q w)) (fun _ _ => Nat.zero_le _) (mem_univ w)
    refine (apart (.inl w) (.inr true) (by simp)).resolve_right fun (h : z + (_ + 1) ≤ f w) => ?_
    omega
  have last' : u + 1 ≤ z := by
    refine (apart (.inr false) (.inr true) (by simp)).resolve_right
      fun (h : z + (_ + 1) ≤ u) => ?_
    omega
  -- Divide the jobs on the levels at the released job.
  let A : Finset (Fin n × Bool) := {w | f w < u}
  have before (w) (hw : w ∈ A) : f w + (M + q w) ≤ u := by
    refine (apart (.inl w) (.inr false) (by simp)).resolve_right fun (h : u + 1 ≤ f w) => ?_
    have := (mem_filter.mp hw).2
    omega
  have after (w) (hw : w ∈ Aᶜ) : u + 1 ≤ f w := by
    refine (apart (.inl w) (.inr false) (by simp)).resolve_left
      fun (h : f w + (M + q w) ≤ u) => ?_
    have := pos w
    exact mem_compl.mp hw (mem_filter.mpr ⟨mem_univ w, by omega⟩)
  obtain ⟨loadA, costA⟩ := block_cost (u := 0) pos hf A fun _ _ => Nat.zero_le _
  obtain ⟨loadB, costB⟩ := block_cost pos hf Aᶜ after
  replace loadA := loadA u (Nat.zero_le _) before
  replace loadB := loadB z last' fun w _ => last w
  simp only [Nat.add_min_add_left, sum_add_distrib, sum_const, smul_eq_mul] at costA costB
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at loadA loadB
  -- Compare the cost with the bound.
  have delay := extra_cost hE A
  have sides := sum_add_sum_compl A q
  have total : ∑ w, q w = 2 * ∑ i : Fin n, (E * i + a i) := sum_extra
  have cards : #A + #Aᶜ = 2 * n := by
    rw [card_add_card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have fill := balance cards (sides.trans total) half_eq hu (by omega) hM (by
    have h₀ := two_mul_ideal (a := a) (M := M) (E := E)
    have h₁ := sum_add_sum_compl A fun w => f w + (M + q w)
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at h₁ cost
    change 4 * _ ≤ ∑ j ∈ A, ∑ k ∈ A, min (q j) (q k) + ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, min (q j) (q k) +
      ∑ w, q w at delay
    linarith)
  -- Modulo `E` only the entries remain.
  obtain ⟨m, rfl⟩ := hd
  let S : Finset (Fin n) := {i | (i, true) ∈ A}
  have chosen : ∑ w ∈ A, (if w.2 then 2 * a w.1 else 0) = ∑ i ∈ S, 2 * a i := by
    have h := sum_ite_mem univ A fun w => if w.2 then 2 * a w.1 else 0
    rw [univ_inter] at h
    rw [← h, Fintype.sum_prod_type, sum_filter]
    simp
  have left : #A * (E * m) + ∑ w ∈ A, q w =
      E * (#A * m + ∑ w ∈ A, (w.1 : ℕ)) + ∑ i ∈ S, 2 * a i := by
    simp only [q, extra, sum_add_distrib, chosen, ← mul_sum]
    ring
  have right : half a (E * m) E = E * (n * m + ∑ i : Fin n, (i : ℕ)) + ∑ i, a i := by
    rw [half_eq, sum_add_distrib, ← mul_sum]
    ring
  have small : ∑ i ∈ S, 2 * a i < E := by
    rw [← mul_sum]
    exact (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (subset_univ S))).trans_lt hE
  have h := congrArg (· % E) (left.symm.trans (fill.trans right))
  simp only [Nat.mul_add_mod] at h
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)] at h
  exact ⟨S, h⟩

/-! ### A set of entries gives a schedule within the bound -/

-- The jobs `(i, true)` with `i ∈ S` and `(i, false)` with `i ∉ S` go before the released job, the
-- others after it, both in order of level.
private theorem schedule_of_subset {S : Finset (Fin n)} (hS : ∑ i ∈ S, 2 * a i = ∑ i, a i) :
    ∃ s : Jobs n → ℕ, (∀ j, release a M E j ≤ s j) ∧ Apart (time a M E) s ∧
      ∑ j, (s j + time a M E j) ≤ 2 * ideal a M E + 1 := by
  -- `side i` is its own inverse, so `(i, side i c)` is the job of level `i` on side `c`.
  let side (i : Fin n) (b : Bool) : Bool := decide (i ∈ S) == b
  let len (c : Bool) (i : Fin n) : ℕ := M + extra a E (i, side i c)
  let origin (c : Bool) : ℕ := if c then 0 else half a M E + 1
  let start (w : Fin n × Bool) : ℕ := origin (side w.1 w.2) + ∑ l ∈ Iio w.1, len (side w.1 w.2) l
  have side_side (i b) : side i (side i b) = b := by
    simp only [side]
    cases decide (i ∈ S) <;> cases b <;> rfl
  have finish (w : Fin n × Bool) : start w + (M + extra a E w) =
      origin (side w.1 w.2) + ∑ l ∈ Iic w.1, len (side w.1 w.2) l := by
    have : M + extra a E w = len (side w.1 w.2) w.1 := by simp only [len, side_side]
    rw [this, ← insert_Iio, sum_insert (by simp)]
    simp only [start]
    ring
  have both (i) : len true i + len false i = 2 * (M + (E * i + a i)) := by
    simp only [len, side]
    by_cases h : i ∈ S <;> simp [h, extra] <;> ring
  have load (c) : ∑ i, len c i = half a M E := by
    have h₁ : ∑ i, len true i = half a M E := by
      have h := sum_ite_mem univ S fun i => 2 * a i
      rw [univ_inter, hS] at h
      simp only [half, sum_add_distrib]
      rw [← h]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [len, side, extra, hi]
    have h₂ : ∑ i, len true i + ∑ i, len false i = 2 * half a M E := by
      rw [← sum_add_distrib, half, mul_sum]
      exact sum_congr rfl fun i _ => both i
    cases c
    · omega
    · exact h₁
  have lower (w) : origin (side w.1 w.2) ≤ start w := Nat.le_add_right _ _
  have upper (w) : start w + (M + extra a E w) ≤ origin (side w.1 w.2) + half a M E := by
    rw [finish, ← load (side w.1 w.2)]
    exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _
  have ordered (v w : Fin n × Bool) (hs : side v.1 v.2 = side w.1 w.2) (h : v.1 < w.1) :
      start v + (M + extra a E v) ≤ start w := by
    rw [finish, hs]
    exact Nat.add_le_add_left (sum_le_sum_of_subset fun l hl =>
      mem_Iio.mpr ((mem_Iic.mp hl).trans_lt h)) _
  let late (c : Bool) : ℕ := if c then 2 * half a M E + 1 else half a M E
  have mixed (w) (c : Bool) : start w + (M + extra a E w) ≤ late c ∨
      late c + time a M E (.inr c) ≤ start w := by
    have h₁ := lower w
    have h₂ := upper w
    cases h : side w.1 w.2 <;> cases c <;> simp only [h, origin, late, time, ↓reduceIte,
      Bool.false_eq_true] at h₁ h₂ ⊢ <;> omega
  refine ⟨Sum.elim start late, ?_, ?_, ?_⟩
  · rintro (w | _ | _) <;> simp [release, late]
  · rintro (v | b) (w | c) hne
    · rcases Bool.eq_or_eq_not (side v.1 v.2) (side w.1 w.2) with hs | hs
      · have : v.1 ≠ w.1 := fun h => hne <| by
          rw [Prod.ext h (by rw [← side_side v.1 v.2, hs, h, side_side])]
        exact (lt_or_gt_of_ne this).imp (ordered v w hs) (ordered w v hs.symm)
      · have h₁ := lower v
        have h₂ := upper v
        have h₃ := lower w
        have h₄ := upper w
        change start v + (M + extra a E v) ≤ start w ∨ start w + (M + extra a E w) ≤ start v
        rw [hs] at h₁ h₂
        cases h : side w.1 w.2 <;> simp only [h, origin, Bool.not_true, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true] at h₁ h₂ h₃ h₄ <;> omega
    · exact mixed v c
    · exact (mixed w b).symm
    · cases b <;> cases c <;> simp [late, time] at hne ⊢
      all_goals omega
  · have level (i : Fin n) : ∑ b, (start (i, b) + (M + extra a E (i, b))) =
        half a M E + 1 + ∑ l ∈ Iic i, 2 * (M + (E * l + a l)) := by
      simp only [finish, Fintype.sum_bool, ← both, sum_add_distrib]
      by_cases h : i ∈ S <;> simp [side, h, origin]
      ring
    have triangle : ∑ i : Fin n, ∑ l ∈ Iic i, 2 * (M + (E * l + a l)) =
        2 * ∑ i : Fin n, (n - i) * (M + (E * i + a i)) := by
      rw [sum_comm' (t' := univ) (s' := fun l => Ici l) (by simp), mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_const, Fin.card_Ici, smul_eq_mul]
      ring
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, time, level, sum_add_distrib, triangle, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, late, ↓reduceIte, Bool.false_eq_true, ideal]
    linarith

/-! ### The instance of a PARTITION list -/

open UnitFlowShopTransportationDelaysReleaseTimes

-- With positive transport times the machines never delay the robot: the operations of a job can
-- directly precede and follow its transport.
private theorem feasible_iff {J : Type} [Fintype J] {r t : J → ℕ} (pos : ∀ j, 0 < t j) {K : ℕ}
    (i : UnitFlowShopTransportationDelaysReleaseTimesInstance) (e : Job i ≃ J)
    (hr : ∀ j, releaseDate i j = r (e j)) (ht : ∀ j, delay i j = t (e j))
    (hK : i.2 = K + Fintype.card J * 2) :
    RobotFlowShopUnitReleaseTotalCompletionFeasible i ↔
      ∃ s : J → ℕ, (∀ j, r j ≤ s j) ∧ Apart t s ∧ ∑ j, (s j + t j) ≤ K := by
  have total (g : J → ℕ) : ∑ j, (g (e j) + 2) = ∑ j, g j + Fintype.card J * 2 := by
    rw [e.sum_comp fun j => g j + 2, sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  constructor
  · rintro ⟨σ, ρ, ⟨-, hρ, sep⟩, rel, cost⟩
    refine ⟨fun j => ρ (e.symm j) - 1, fun j => ?_, fun j k hne => ?_, ?_⟩ <;> dsimp only
    · have h₁ := rel (e.symm j)
      have h₂ := (hρ (e.symm j)).1
      rw [hr, e.apply_symm_apply] at h₁
      omega
    · have h₁ := sep (e.symm j) (e.symm k) (e.symm.injective.ne hne)
      have h₂ := (hρ (e.symm j)).1
      have h₃ := (hρ (e.symm k)).1
      simp only [ht, e.apply_symm_apply] at h₁
      omega
    · have h₁ := total fun j => ρ (e.symm j) - 1 + t j
      have h₂ : ∑ j, (ρ (e.symm (e j)) - 1 + t (e j) + 2) ≤ ∑ j, (σ 1 j + 1) := by
        refine sum_le_sum fun j _ => ?_
        have := hρ j
        rw [ht] at this
        rw [e.symm_apply_apply]
        omega
      omega
  · rintro ⟨s, rel, apart, cost⟩
    have sep (j k) (hne : j ≠ k) := apart (e j) (e k) (e.injective.ne hne)
    refine ⟨fun m j => if m = 0 then s (e j) else s (e j) + 1 + t (e j), fun j => s (e j) + 1,
      ⟨⟨fun m => ⟨fun j k h => ?_, fun _ _ h => h⟩, fun j => ?_⟩, fun j => ?_, fun j k hne => ?_⟩,
      fun j => ?_, ?_⟩
    · by_contra hne
      have := sep j k hne
      have := pos (e j)
      have := pos (e k)
      dsimp only at h
      split_ifs at h <;> omega
    · simp [ht]
    · simp [ht]
    · have := sep j k hne
      simp only [ht]
      omega
    · simpa [hr] using rel (e j)
    · have h₁ := total fun j => s j + t j
      have h₂ (j) : s (e j) + 1 + t (e j) + 1 = s (e j) + t (e j) + 2 := by omega
      simp only [one_ne_zero, ↓reduceIte, h₂]
      omega

/-- The distance `E` of consecutive levels. -/
private def distance (xs : List ℕ) : ℕ := 2 * xs.sum + 1

/-- The common part `M` of the transport times on the levels. -/
private def common (xs : List ℕ) : ℕ :=
  distance xs * ((xs.length + 1) * (xs.length * xs.length) + 2)

/-- The jobs in the order in which the instance lists them. -/
private def jobs (n : ℕ) : List (Jobs n) :=
  (List.finRange n ×ˢ [false, true]).map Sum.inl ++ [Sum.inr false, Sum.inr true]

/-- The instance of a list of entries. The bound allows for the two operations of every job. -/
private def gadget (xs : List ℕ) : UnitFlowShopTransportationDelaysReleaseTimesInstance :=
  ((jobs xs.length).map fun j =>
    (release xs.get (common xs) (distance xs) j, time xs.get (common xs) (distance xs) j),
    2 * ideal xs.get (common xs) (distance xs) + 1 + (xs.length * 2 + 2) * 2)

private theorem gadget_correct (xs : List ℕ) :
    RobotFlowShopUnitReleaseTotalCompletionFeasible (gadget xs) ↔
      Partition.PartitionFeasible xs := by
  have nodup : (jobs xs.length).Nodup := by
    refine List.Nodup.append (((List.nodup_finRange _).product (by simp)).map Sum.inl_injective)
      (by simp) ?_
    simp [List.disjoint_left]
  have mem (j) : j ∈ jobs xs.length := by
    rcases j with ⟨i, _ | _⟩ | _ | _ <;> simp [jobs]
  let e : Job (gadget xs) ≃ Jobs xs.length :=
    (finCongr (List.length_map _)).trans (nodup.getEquivOfForallMemList _ mem)
  have entry (j : Job (gadget xs)) : (gadget xs).1.get j =
      (release xs.get (common xs) (distance xs) (e j),
        time xs.get (common xs) (distance xs) (e j)) := List.getElem_map ..
  have pos (j) : 0 < time xs.get (common xs) (distance xs) j := by
    have : 0 < common xs := by simp [common, distance]
    rcases j with w | _ | _ <;> simp only [time] <;> omega
  rw [feasible_iff (r := release xs.get (common xs) (distance xs)) pos _ e
    (fun j => congrArg Prod.fst (entry j)) (fun j => congrArg Prod.snd (entry j))
    (K := 2 * ideal xs.get (common xs) (distance xs) + 1) (by simp [gadget])]
  have total : ∑ i, xs.get i = xs.sum := Fin.sum_univ_getElem xs
  have hE : 2 * ∑ i, xs.get i < distance xs := by
    rw [total]
    exact Nat.lt_succ_self _
  have hM : (xs.length + 1) * ∑ i : Fin xs.length, (distance xs * i + xs.get i) + 2 ≤
      common xs := by
    have h : ∑ i : Fin xs.length, (distance xs * i + xs.get i) ≤
        ∑ _i : Fin xs.length, distance xs * xs.length := by
      refine sum_le_sum fun i _ => ?_
      have h₁ := Nat.mul_le_mul_left (distance xs) (show (i : ℕ) + 1 ≤ xs.length from i.isLt)
      have h₂ := single_le_sum (f := xs.get) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [Nat.mul_succ] at h₁
      omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    have h' := Nat.mul_le_mul_left (xs.length + 1) h
    have : 1 ≤ distance xs := by simp [distance]
    unfold common
    nlinarith
  have split : Partition.PartitionFeasible xs ↔
      ∃ S : Finset (Fin xs.length), ∑ i ∈ S, 2 * xs.get i = ∑ i, xs.get i := by
    have hx : xs.map (· * 2) = (List.finRange xs.length).map fun i => 2 * xs.get i := by
      apply List.ext_getElem <;> simp [mul_comm]
    rw [Partition.feasible_iff_doubled_sublist, hx,
      List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _), total]
    simp
  rw [split]
  exact ⟨fun ⟨_, rel, apart, cost⟩ => subset_of_schedule hE hM (Dvd.intro _ rfl) rel apart cost,
    fun ⟨_, hS⟩ => schedule_of_subset hS⟩

/-! ### The reduction in polynomial time -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private theorem zipIdx_eq (xs : List ℕ) :
    xs.zipIdx = (List.finRange xs.length).map fun i => (xs.get i, i.val) := by
  apply List.ext_getElem <;> simp

private theorem sum_zipIdx (xs : List ℕ) (f : ℕ × ℕ → ℕ) :
    (xs.zipIdx.map f).sum = ∑ i : Fin xs.length, f (xs.get i, i) := by
  rw [zipIdx_eq, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

-- The map from PARTITION to SUBSET-SUM writes the sum in front of the doubled entries.
private theorem poly_sum : PolyRaw fun xs : List ℕ => xs.sum := by
  have h : PolyRaw fun xs : List ℕ => (xs.sum, xs.map (· * 2)) :=
    ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum, fun xs => by
      rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
      exact (Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS _ _).symm⟩
  exact h.comp .fst

private theorem poly_gadget : PolyRaw gadget := by
  have len : PolyRaw fun xs : List ℕ => xs.length := .length
  have hE : PolyRaw distance := ((PolyRaw.const 2).natMul poly_sum).natAdd (.const 1)
  have hM : PolyRaw common :=
    hE.natMul (((len.natAdd (.const 1)).natMul (len.natMul len)).natAdd (.const 2))
  have pos : PolyRaw fun p : List ℕ × (ℕ × ℕ) => distance p.1 * p.2.2 :=
    (PolyRaw.fst.comp hE).natMul .snd_snd
  have mean : PolyRaw fun p : List ℕ × (ℕ × ℕ) => common p.1 + (distance p.1 * p.2.2 + p.2.1) :=
    (PolyRaw.fst.comp hM).natAdd (pos.natAdd .snd_fst)
  have hT : PolyRaw fun xs => half xs.get (common xs) (distance xs) :=
    ((PolyRaw.listMapIdx (f := fun xs p => common xs + (distance xs * p.2 + p.1)) .id mean).comp
      poly_sum).congr fun xs => sum_zipIdx xs _
  have hK : PolyRaw fun xs => ideal xs.get (common xs) (distance xs) :=
    (((PolyRaw.const 2).natMul (((PolyRaw.listMapIdx
      (f := fun xs p => (xs.length - p.2) * (common xs + (distance xs * p.2 + p.1))) .id
      (((PolyRaw.fst.comp len).natSub .snd_snd).natMul mean)).comp poly_sum).congr
        fun xs => sum_zipIdx xs _)).natAdd
      ((len.natAdd (.const 2)).natMul (hT.natAdd (.const 1)))).natAdd hT
  have levels : PolyRaw fun xs : List ℕ => (List.finRange xs.length ×ˢ [false, true]).map fun w =>
      (0, common xs + extra xs.get (distance xs) w) := by
    refine (PolyRaw.listFlatMapIdx (h := fun xs : List ℕ => xs) (f := fun xs p =>
      [(0, common xs + (distance xs * p.2 + 0)), (0, common xs + (distance xs * p.2 + 2 * p.1))])
      .id (((PolyRaw.const 0).pair ((PolyRaw.fst.comp hM).natAdd (pos.natAdd (.const 0)))).cons
        ((PolyRaw.const 0).pair ((PolyRaw.fst.comp hM).natAdd
          (pos.natAdd ((PolyRaw.const 2).natMul .snd_fst)))).singleton)).congr fun xs => ?_
    simp only [zipIdx_eq, List.flatMap_map, SProd.sprod, List.product, List.map_flatMap]
    exact List.flatMap_congr fun i _ => by simp [extra]
  refine ((levels.append ((hT.pair (.const 1)).cons
    ((PolyRaw.const 0).pair (hK.natAdd (.const 1))).singleton)).pair
      ((((PolyRaw.const 2).natMul hK).natAdd (.const 1)).natAdd
        (((len.natMul (.const 2)).natAdd (.const 2)).natMul (.const 2)))).congr fun xs => ?_
  simp only [gadget, jobs, List.map_append, List.map_map]
  rfl

-- A bit string that encodes no list goes to a single job that has to be completed by time zero.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim ([(0, 0)], 0) gadget)

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = robotFlowShopUnitReleaseTotalCompletionDec (reduce x) := by
  classical
  unfold Partition.partitionDec robotFlowShopUnitReleaseTotalCompletionDec reduce
  rw [bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none =>
    symm
    rw [Option.elim_none, decide_eq_false_iff_not]
    rintro ⟨-, σ, -, -, -, h⟩
    change ∑ j : Fin 1, (σ 1 j + 1) ≤ 0 at h
    simp at h
  | some xs =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (gadget_correct xs).symm.trans (and_iff_right trivial).symm

/-- **SAT reduces to F2;R1|p_ij=1;t_i;r_i|ΣC_i.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, class `f_1ro`, citing
Knust (1999); robot model of Hurink and Knust (2001). -/
public theorem satDec_polyManyOneRed_robotFlowShopUnitReleaseTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopUnitReleaseTotalCompletionDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (polyDecodable_list polyDecodable_nat) poly_gadget _).comp KeyTheorems.PHCollapse.polyEncode,
      reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
