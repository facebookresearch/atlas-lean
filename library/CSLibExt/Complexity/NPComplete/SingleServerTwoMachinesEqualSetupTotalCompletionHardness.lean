/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Data.List.SublistSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# SAT reduces to SINGLE SERVER, equal setups, total completion time (`P2;S1|s_i=s|ΣC_i`)

This module proves that SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups,
total completion time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion

open Finset
open SingleServerTwoMachinesEqualSetupMakespan
  (SingleServerTwoMachinesEqualSetupMakespanInstance WellFormed IsSingleServerSchedule)

-- The reduction starts from PARTITION. With `M = 6 (b + 1)`, entries `y 1, …, y n` of sum `2 b`
-- give the short jobs `M i - y i` and `M i + y i`, and there are four long jobs of the same
-- length. Number the setups of a schedule from `0` in their order, and call the start of the setup
-- number `k` minus `k s` its delay. Delays do not decrease with `k`, and the total completion time
-- is the total delay plus a constant. The bound allows the total delay `slack n b`, which is less
-- than the setup time `s`. So a long job blocks its machine during the next `n + 1` setups; the
-- long jobs then have the numbers `0`, `n + 1`, `2 n + 2` and `2 n + 3`, and `n` short jobs follow
-- each of the first two. The total delay is at least `slack n b`, with equality only if these two
-- groups of short jobs have equal sums and hold one of `M i ± y i` at position `i`, for every `i`.

/-! ### The instance -/

-- Half the sum of the short jobs.
private def half (n b : ℕ) : ℕ := 3 * ((b + 1) * (n * (n + 1)))

-- The least total delay: `2 (b + 1) n (n + 1) (n + 2)` from the order of the short jobs in the two
-- groups, and `(n + 3) * half n b` from the setups that wait for a whole group or for a long job.
private def slack (n b : ℕ) : ℕ := (b + 1) * (n * (n + 1)) * (5 * n + 13)

private def setup (n b : ℕ) : ℕ := slack n b + 1

-- The numbers of the four long jobs, in the list of jobs and in the order of the setups.
private abbrev IsLong (n q : ℕ) : Prop := q = 0 ∨ q = n + 1 ∨ q = 2 * n + 2 ∨ q = 2 * n + 3

-- The length of the job number `q`. The jobs `i` and `n + 1 + i`, for `1 ≤ i ≤ n`, are a pair.
private def len (n b : ℕ) (y : ℕ → ℕ) (q : ℕ) : ℕ :=
  if IsLong n q then (n + 1) * setup n b + half n b
  else if q ≤ n then 6 * (b + 1) * q - y q
  else 6 * (b + 1) * (q - (n + 1)) + y (q - (n + 1))

private theorem len_long {n b : ℕ} {y : ℕ → ℕ} {q : ℕ} (h : IsLong n q) :
    len n b y q = (n + 1) * setup n b + half n b := ite_eq_left h

-- A short job `q` belongs to the pair `level n q` and has length `M * level n q + dev n y q`.
private def level (n q : ℕ) : ℤ := if q ≤ n then q else q - (n + 1)

private def dev (n : ℕ) (y : ℕ → ℕ) (q : ℕ) : ℤ := if q ≤ n then -y q else y (q - (n + 1))

private theorem len_short {n b : ℕ} {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 2 * b) {q : ℕ}
    (h : ¬ IsLong n q) : (len n b y q : ℤ) = 6 * (b + 1) * level n q + dev n y q := by
  simp only [len, level, dev, h, ite_false]
  split_ifs with hq
  · have h₁ := hy q
    have h₂ : 6 * (b + 1) ≤ 6 * (b + 1) * q := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · push_cast [show n + 1 ≤ q by omega]
    ring

private theorem level_pair {n j : ℕ} (hj : j < n) :
    level n (j + 1) = j + 1 ∧ level n (n + 2 + j) = j + 1 := by
  simp only [level, show j + 1 ≤ n by omega, show ¬ n + 2 + j ≤ n by omega, ite_true, ite_false]
  push_cast
  exact ⟨rfl, by ring⟩

private theorem dev_pair {n j : ℕ} (hj : j < n) (y : ℕ → ℕ) :
    dev n y (j + 1) = -y (j + 1) ∧ dev n y (n + 2 + j) = y (j + 1) := by
  simp only [dev, show j + 1 ≤ n by omega, show ¬ n + 2 + j ≤ n by omega, ite_true, ite_false,
    show n + 2 + j - (n + 1) = j + 1 by omega, and_self]

private theorem len_pair {n b j : ℕ} {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 2 * b) (hj : j < n) :
    (len n b y (j + 1) : ℤ) = 6 * (b + 1) * (j + 1) - y (j + 1) ∧
      (len n b y (n + 2 + j) : ℤ) = 6 * (b + 1) * (j + 1) + y (j + 1) := by
  rw [len_short hy (by omega), len_short hy (by omega), (level_pair hj).1, (level_pair hj).2,
    (dev_pair hj y).1, (dev_pair hj y).2]
  exact ⟨rfl, rfl⟩

/-! ### Sums over the setups -/

-- The sum over the setups, split after each long job.
private theorem sum_slots {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ∑ k ∈ range (2 * n + 4), f k = f 0 + ∑ j ∈ range (n + 1), f (j + 1) +
      ∑ j ∈ range (n + 1), f (n + 2 + j) + f (2 * n + 3) := by
  rw [show 2 * n + 4 = n + 2 + (n + 1) + 1 by omega, sum_range_succ, sum_range_add,
    sum_range_succ' f (n + 1), show n + 2 + (n + 1) = 2 * n + 3 by omega, add_comm (f 0)]

-- The same sum for a function that vanishes at the long jobs.
private theorem sum_short {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A)
    (h : ∀ k, IsLong n k → f k = 0) :
    ∑ k ∈ range (2 * n + 4), f k = ∑ j ∈ range n, (f (j + 1) + f (n + 2 + j)) := by
  rw [sum_slots, sum_range_succ, sum_range_succ, h 0 (by omega), h (n + 1) (by omega),
    h (n + 2 + n) (by omega), h (2 * n + 3) (by omega), sum_add_distrib]
  simp

private theorem sum_index (n : ℕ) : ∑ k ∈ range (2 * n + 4), k = (n + 2) * (2 * n + 3) := by
  have h := sum_range_id_mul_two (2 * n + 4)
  rw [show 2 * n + 4 - 1 = 2 * n + 3 by omega, show (2 * n + 4) * (2 * n + 3) =
    (n + 2) * (2 * n + 3) * 2 by ring] at h
  omega

private theorem sum_prefix (n : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (n + 1), ∑ i ∈ range j, f i = ∑ i ∈ range n, ((n : ℤ) - i) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, ← add_assoc, ← sum_add_distrib]
    push_cast
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring

private theorem two_sum_succ (n : ℕ) : 2 * ∑ i ∈ range n, ((i : ℤ) + 1) = n * (n + 1) := by
  induction n with | zero => rfl | succ n h => rw [sum_range_succ, mul_add, h]; push_cast; ring

private theorem six_sum_mul (n : ℕ) :
    6 * ∑ i ∈ range n, ((n : ℤ) - i) * (i + 1) = n * (n + 1) * (n + 2) := by
  rw [← sum_prefix n fun i => (i : ℤ) + 1]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := two_sum_succ (n + 1)
    rw [sum_range_succ, mul_add, ih]
    push_cast at h ⊢
    linear_combination 3 * h

-- The short jobs have total length `2 * half n b`.
private theorem sum_pairs {n b : ℕ} {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 2 * b) :
    ∑ j ∈ range n, ((len n b y (j + 1) : ℤ) + len n b y (n + 2 + j)) =
      6 * ((b + 1) * (n * (n + 1))) := by
  rw [sum_congr rfl fun j hj =>
    show (len n b y (j + 1) : ℤ) + len n b y (n + 2 + j) = 12 * (b + 1) * (j + 1) by
      obtain ⟨h₁, h₂⟩ := len_pair hy (mem_range.1 hj)
      rw [h₁, h₂]
      ring, ← mul_sum]
  linear_combination 6 * ((b : ℤ) + 1) * two_sum_succ n

/-! ### The order of the setups -/

private theorem end_le {a b c d : ℕ} (h : Disjoint (Ico a (a + b)) (Ico c (c + d))) (hd : 0 < d)
    (hac : a ≤ c) : a + b ≤ c := by
  by_contra hlt
  exact disjoint_left.1 h (mem_Ico.2 ⟨hac, by omega⟩) (mem_Ico.2 ⟨le_rfl, by omega⟩)

-- The jobs of a schedule in the order of their setups. The setup number `k` starts at
-- `k * s + u k`: its delay `u k` does not decrease with `k`.
private theorem ordered {m s : ℕ} (hs : 0 < s) {f : Fin (m + 1) → ℕ} {μ : Fin (m + 1) → Fin 2}
    {t : Fin (m + 1) → ℕ} (h : IsSingleServerSchedule (fun _ => s) f μ t) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (u : ℕ → ℕ), (∀ k : Fin (m + 1), t (σ k) = k * s + u k) ∧
      (∀ k, k + 1 < m + 1 → u k ≤ u (k + 1)) ∧
      ∀ k l : Fin (m + 1), k < l → μ (σ k) = μ (σ l) →
        k * s + u k + s + f (σ k) ≤ l * s + u l := by
  have server : ∀ j k, j ≠ k → Disjoint (Ico (t j) (t j + s)) (Ico (t k) (t k + s)) := h.1
  have machine : ∀ j k, j ≠ k → μ j = μ k →
      Disjoint (Ico (t j) (t j + (s + f j))) (Ico (t k) (t k + (s + f k))) := fun j k hjk hμ => by
    simpa only [Nat.add_assoc] using h.2 j k hjk hμ
  let σ := Tuple.sort t
  let T : ℕ → ℕ := fun k => t (σ (Fin.ofNat (m + 1) k))
  have hT : ∀ k : Fin (m + 1), T k = t (σ k) := fun k => by simp [T]
  have le : ∀ k l : Fin (m + 1), k < l → t (σ k) ≤ t (σ l) := fun k l hkl =>
    Tuple.monotone_sort t hkl.le
  have ne : ∀ k l : Fin (m + 1), k < l → σ k ≠ σ l := fun k l hkl => σ.injective.ne hkl.ne
  have step : ∀ k, k + 1 < m + 1 → T k + s ≤ T (k + 1) := by
    intro k hk
    have hlt : (⟨k, by omega⟩ : Fin (m + 1)) < ⟨k + 1, hk⟩ := by simp
    have := end_le (server _ _ (ne _ _ hlt)) hs (le _ _ hlt)
    rwa [← hT, ← hT] at this
  have lower : ∀ k, k < m + 1 → k * s ≤ T k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have := step k hk
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have split : ∀ k : Fin (m + 1), t (σ k) = k * s + (T k - k * s) := fun k => by
    have := lower k k.isLt
    rw [← hT]
    omega
  refine ⟨σ, fun k => T k - k * s, split, fun k hk => ?_, fun k l hkl hμ => ?_⟩
  · have h₁ := step k hk
    have h₂ := lower k (by omega)
    change T k - k * s ≤ T (k + 1) - (k + 1) * s
    rw [Nat.succ_mul]
    omega
  · rw [← split, ← split, Nat.add_assoc]
    exact end_le (machine _ _ (ne _ _ hkl) hμ) (by omega) (le _ _ hkl)

private theorem sum_perm {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) {A : Type*} [AddCommMonoid A]
    (F : ℕ → A) : ∑ k ∈ range N, F (σ (Fin.ofNat N k)) = ∑ j ∈ range N, F j := by
  rw [sum_range, sum_range]
  simpa using Equiv.sum_comp σ fun j => F j

/-! ### The long jobs and the cost -/

private theorem fin_two_eq {a b c : Fin 2} (h₁ : a ≠ c) (h₂ : b ≠ c) : a = b := by
  revert a b c; decide

-- `u k`, `p k` and `μ k` are the delay, the job length and the machine of the setup number `k`.
-- A total delay below `s` fixes the numbers of the long jobs, and the total delay is bounded below
-- by the prefix sums of the two groups of short jobs, in two ways: the setup number `n + 2` waits
-- for the first group and for the first long job, the last one for the second long job and for the
-- second group.
private theorem slots {n s B R : ℕ} {u p : ℕ → ℕ} {μ : ℕ → Fin 2} {long : ℕ → Prop}
    [DecidablePred long] (hR : R < s) (mono : ∀ k, k + 1 < 2 * n + 4 → u k ≤ u (k + 1))
    (busy : ∀ k l, k < l → l < 2 * n + 4 → μ k = μ l → k * s + u k + s + p k ≤ l * s + u l)
    (cost : ∑ k ∈ range (2 * n + 4), u k ≤ R)
    (hlong : ∀ k < 2 * n + 4, long k → p k = (n + 1) * s + B)
    (card : ((range (2 * n + 4)).filter long).card = 4) :
    (∀ k < 2 * n + 4, long k ↔ IsLong n k) ∧
    ∑ j ∈ range (n + 1), (∑ i ∈ range j, p (i + 1) + ∑ i ∈ range j, p (n + 2 + i)) +
      (n + 2) * ∑ i ∈ range n, p (i + 1) + B ≤ R ∧
    ∑ j ∈ range (n + 1), (∑ i ∈ range j, p (i + 1) + ∑ i ∈ range j, p (n + 2 + i)) +
      (n + 2) * B + ∑ i ∈ range n, p (n + 2 + i) ≤ R := by
  have small : ∀ k < 2 * n + 4, u k ≤ R := fun k hk =>
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hk)).trans cost
  -- A long job blocks its machine during the next `n + 1` setups.
  have apart : ∀ k j, long k → 1 ≤ j → j ≤ n + 1 → k + j < 2 * n + 4 → μ (k + j) ≠ μ k := by
    intro k j hk h₁ h₂ h₃ he
    have h := busy k (k + j) (by omega) h₃ he.symm
    rw [hlong k (by omega) hk] at h
    have h₄ := small (k + j) h₃
    have h₅ : (k + j) * s ≤ k * s + (n + 1) * s :=
      (Nat.mul_le_mul_right _ (by omega)).trans_eq (Nat.add_mul k (n + 1) s)
    omega
  -- The first `n` of these setups are followed by another one on the same machine.
  have gap : ∀ k l, long k → long l → k < l → l < 2 * n + 4 → k + n + 1 ≤ l ∨ l = 2 * n + 3 := by
    intro k l hk hl hkl hlN
    by_contra! hcon
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hkl
    have h := busy (k + j + 1) (k + j + 2) (by omega) (by omega)
      (fin_two_eq (apart k (j + 1) hk (by omega) (by omega) (by omega))
        (apart k (j + 2) hk (by omega) (by omega) (by omega)))
    rw [hlong _ (by omega) hl] at h
    have h₁ := small (k + j + 2) (by omega)
    have h₂ : (k + j + 2) * s = (k + j + 1) * s + s := by ring
    have h₃ : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have pos : ∀ k < 2 * n + 4, long k ↔ IsLong n k := by
    let f := ((range (2 * n + 4)).filter long).orderEmbOfFin card
    have hf : ∀ i, f i < 2 * n + 4 ∧ long (f i) := fun i => by
      have h := mem_filter.1 (orderEmbOfFin_mem _ card i)
      exact ⟨mem_range.1 h.1, h.2⟩
    have lt : ∀ i j : Fin 4, i < j → f i < f j := fun i j h => f.strictMono h
    have h₀ := gap _ _ (hf 0).2 (hf 1).2 (lt 0 1 (by decide)) (hf 1).1
    have h₁ := gap _ _ (hf 1).2 (hf 2).2 (lt 1 2 (by decide)) (hf 2).1
    have h₂ := lt 0 1 (by decide)
    have h₃ := lt 1 2 (by decide)
    have h₄ := lt 2 3 (by decide)
    have h₅ := (hf 3).1
    intro k hk
    constructor
    · intro h
      have hr : k ∈ Set.range f := by
        rw [range_orderEmbOfFin]
        simpa using ⟨hk, h⟩
      obtain ⟨i, rfl⟩ := hr
      fin_cases i <;> simp only [IsLong, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact (show f 0 = 0 by omega) ▸ (hf 0).2
      · exact (show f 1 = n + 1 by omega) ▸ (hf 1).2
      · exact (show f 2 = 2 * n + 2 by omega) ▸ (hf 2).2
      · exact (show f 3 = 2 * n + 3 by omega) ▸ (hf 3).2
  refine ⟨pos, ?_⟩
  have l₀ : long 0 := (pos 0 (by omega)).2 (by omega)
  have l₁ : long (n + 1) := (pos _ (by omega)).2 (by omega)
  have l₂ : long (2 * n + 2) := (pos _ (by omega)).2 (by omega)
  -- The `n` setups after a long job and the next one use one machine.
  have run : ∀ a, long a → a + n + 1 < 2 * n + 4 → ∀ j ≤ n,
      u (a + 1) + ∑ i ∈ range j, p (a + 1 + i) ≤ u (a + 1 + j) := by
    intro a ha han j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h := busy (a + 1 + j) (a + 1 + (j + 1)) (by omega) (by omega)
        (fin_two_eq (c := μ a)
          (by simpa only [Nat.add_assoc] using apart a (1 + j) ha (by omega) (by omega) (by omega))
          (by simpa only [Nat.add_assoc] using
            apart a (1 + (j + 1)) ha (by omega) (by omega) (by omega)))
      have h₁ := ih (by omega)
      have h₂ : (a + 1 + (j + 1)) * s = (a + 1 + j) * s + s := by ring
      rw [sum_range_succ]
      omega
  have run₁ : ∀ j ≤ n, ∑ i ∈ range j, p (i + 1) ≤ u (j + 1) := fun j hj => by
    have h := run 0 l₀ (by omega) j hj
    simp only [Nat.zero_add, Nat.add_comm 1] at h
    omega
  have run₂ : ∀ j ≤ n, u (n + 2) + ∑ i ∈ range j, p (n + 2 + i) ≤ u (n + 2 + j) :=
    run (n + 1) l₁ (by omega)
  -- The setup number `n + 2` after a long job uses the machine of that job.
  have wait : ∀ a, long a → long (a + (n + 1)) → a + n + 2 < 2 * n + 4 →
      u a + B ≤ u (a + n + 2) := by
    intro a ha hb hN
    have h := busy a (a + n + 2) (by omega) hN
      (fin_two_eq (c := μ (a + (n + 1))) (apart a (n + 1) ha (by omega) (by omega) (by omega)).symm
        (apart (a + (n + 1)) 1 hb (by omega) (by omega) (by omega)))
    rw [hlong a (by omega) ha] at h
    have h₁ : (a + n + 2) * s = a * s + s + (n + 1) * s := by ring
    omega
  have w₁ := wait 0 l₀ (by simpa using l₁) (by omega)
  have w₂ := wait (n + 1) l₁ (by rwa [show n + 1 + (n + 1) = 2 * n + 2 by omega]) (by omega)
  rw [Nat.zero_add] at w₁
  rw [show n + 1 + n + 2 = 2 * n + 3 by omega] at w₂
  have x₁ := run₁ n le_rfl
  have x₂ := run₂ n le_rfl
  rw [show n + 2 + n = 2 * n + 2 by omega] at x₂
  have m₁ : u (n + 1) ≤ u (n + 2) := mono (n + 1) (by omega)
  have m₂ : u (2 * n + 2) ≤ u (2 * n + 3) := mono (2 * n + 2) (by omega)
  have c₁ := sum_le_sum fun j (hj : j ∈ range (n + 1)) => run₁ j (by rw [mem_range] at hj; omega)
  have c₂ := sum_le_sum fun j (hj : j ∈ range (n + 1)) => run₂ j (by rw [mem_range] at hj; omega)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at c₂
  have c₃ : (n + 1) * ∑ i ∈ range n, p (i + 1) ≤ (n + 1) * u (n + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have c₄ : (n + 1) * B ≤ (n + 1) * u (n + 2) := Nat.mul_le_mul_left _ (by omega)
  rw [sum_slots] at cost
  rw [sum_add_distrib, Nat.succ_mul (n + 1), Nat.succ_mul (n + 1)]
  constructor <;> omega

/-! ### The levels of the short jobs -/

-- Let the jobs `q₀ j` and `q₁ j` have the position `j + 1` in their groups. The sum of the prefix
-- sums of the groups exceeds its value for levels equal to the positions by at least half the sum
-- of the squared differences between levels and positions.
private theorem levels {n b : ℕ} {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 2 * b) {q₀ q₁ : ℕ → ℕ}
    (short : ∀ j < n, ¬ IsLong n (q₀ j) ∧ ¬ IsLong n (q₁ j))
    (hsum : ∀ F : ℕ → ℤ, ∑ j ∈ range n, (F (q₀ j) + F (q₁ j)) =
      ∑ j ∈ range n, (F (j + 1) + F (n + 2 + j))) :
    4 * ((b + 1) * (n * (n + 1))) * (n + 2) + ∑ j ∈ range n,
        ((level n (q₀ j) - (j + 1)) ^ 2 + (level n (q₁ j) - (j + 1)) ^ 2) ≤
      2 * ∑ j ∈ range (n + 1), (∑ i ∈ range j, (len n b y (q₀ i) : ℤ) +
        ∑ i ∈ range j, (len n b y (q₁ i) : ℤ)) := by
  let M : ℤ := 6 * (b + 1)
  let F : ℕ → ℤ := fun q =>
    M * (2 * (n + 1) * level n q - level n q ^ 2) + 2 * (n + 1 - level n q) * dev n y q
  have term : ∀ (j : ℕ) {q}, ¬ IsLong n q → F q + (level n q - (j + 1)) ^ 2 ≤
      2 * (((n : ℤ) - j) * len n b y q) + M * (j + 1) ^ 2 := by
    intro j q hq
    have h₁ : -(2 * b) ≤ dev n y q ∧ dev n y q ≤ 2 * b := by
      have h₁ := hy q
      have h₂ := hy (q - (n + 1))
      unfold dev
      split_ifs <;> omega
    have h₂ := Int.le_self_sq (level n q - (j + 1))
    have h₃ := Int.le_self_sq (-(level n q - (j + 1)))
    rw [neg_sq] at h₃
    have h₄ : 0 ≤ (M - 1) * (level n q - (j + 1)) ^ 2 +
        2 * (level n q - (j + 1)) * dev n y q := by
      have hb : (0 : ℤ) ≤ b := Int.natCast_nonneg b
      rcases le_total 0 (level n q - (j + 1)) with h | h <;>
        nlinarith [sq_nonneg (level n q - (j + 1))]
    rw [len_short hy hq]
    simp only [F]
    linarith
  have jobs : ∑ j ∈ range n, (F (j + 1) + F (n + 2 + j)) =
      4 * ((b + 1) * (n * (n + 1))) * (n + 2) + 2 * ∑ j ∈ range n, M * ((j : ℤ) + 1) ^ 2 := by
    rw [show 4 * (((b : ℤ) + 1) * (n * (n + 1))) * (n + 2) =
      4 * M * ∑ j ∈ range n, ((n : ℤ) - j) * (j + 1) by
        linear_combination -4 * ((b : ℤ) + 1) * six_sum_mul n, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h₁, h₂⟩ := level_pair (mem_range.1 hj)
    obtain ⟨h₃, h₄⟩ := dev_pair (mem_range.1 hj) y
    simp only [F, h₁, h₂, h₃, h₄]
    ring
  clear_value F
  have h := sum_le_sum fun j (hj : j ∈ range n) =>
    show F (q₀ j) + F (q₁ j) +
        ((level n (q₀ j) - (j + 1)) ^ 2 + (level n (q₁ j) - (j + 1)) ^ 2) ≤
      2 * (((n : ℤ) - j) * ((len n b y (q₀ j) : ℤ) + len n b y (q₁ j))) +
        2 * (M * ((j : ℤ) + 1) ^ 2) by
      linarith [term j (short j (mem_range.1 hj)).1, term j (short j (mem_range.1 hj)).2]
  have h₁ := (hsum F).trans jobs
  simp only [← sum_add_distrib]
  rw [sum_prefix n fun i => (len n b y (q₀ i) : ℤ) + len n b y (q₁ i)]
  simp only [sum_add_distrib, ← mul_sum] at h h₁ ⊢
  linarith

/-! ### From a schedule to a partition -/

private theorem extract {n b : ℕ} {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 2 * b)
    (total : ∑ j ∈ range n, y (j + 1) = 2 * b) {μ : Fin (2 * n + 4) → Fin 2}
    {t : Fin (2 * n + 4) → ℕ}
    (h : IsSingleServerSchedule (fun _ => setup n b) (fun j => len n b y j) μ t)
    (cost : ∑ j, t j ≤ setup n b * ((n + 2) * (2 * n + 3)) + slack n b) :
    ∃ S ⊆ range n, ∑ j ∈ S, y (j + 1) = b := by
  obtain ⟨σ, u, hu, mono, busy⟩ := ordered (Nat.succ_pos _) h
  let q : ℕ → ℕ := fun k => σ (Fin.ofNat (2 * n + 4) k)
  have hq : ∀ k (hk : k < 2 * n + 4), Fin.ofNat (2 * n + 4) k = ⟨k, hk⟩ := fun k hk =>
    Fin.ext (Nat.mod_eq_of_lt hk)
  have cost' : ∑ k ∈ range (2 * n + 4), u k ≤ slack n b := by
    have h₁ : ∑ j, t j = ∑ k ∈ range (2 * n + 4), (k * setup n b + u k) := by
      rw [sum_range]
      exact (Equiv.sum_comp σ t).symm.trans (sum_congr rfl fun k _ => hu k)
    rw [sum_add_distrib, ← sum_mul, sum_index, Nat.mul_comm _ (setup n b)] at h₁
    omega
  have card : ((range (2 * n + 4)).filter fun k => IsLong n (q k)).card = 4 := by
    rw [card_filter]
    refine (sum_perm σ fun j => if IsLong n j then 1 else 0).trans ?_
    rw [sum_slots, sum_range_succ, sum_range_succ,
      sum_eq_zero fun j hj => ite_eq_right (by rw [mem_range] at hj; omega),
      sum_eq_zero fun j hj => ite_eq_right (by rw [mem_range] at hj; omega)]
    simp [IsLong, show n + 2 + n = 2 * n + 2 by omega]
  obtain ⟨pos, hX, hY⟩ := slots (s := setup n b) (B := half n b) (p := fun k => len n b y (q k))
    (μ := fun k => μ (σ (Fin.ofNat _ k))) (long := fun k => IsLong n (q k)) (Nat.lt_succ_self _)
    mono (fun k l hkl hl hμ => by
      have hk : k < 2 * n + 4 := hkl.trans hl
      simp only [hq k hk, hq l hl, q] at hμ ⊢
      exact busy ⟨k, hk⟩ ⟨l, hl⟩ hkl hμ)
    cost' (fun _ _ hk => len_long hk) card
  -- Both groups together hold every short job once.
  have hsum : ∀ F : ℕ → ℤ, ∑ j ∈ range n, (F (q (j + 1)) + F (q (n + 2 + j))) =
      ∑ j ∈ range n, (F (j + 1) + F (n + 2 + j)) := by
    intro F
    let G : ℕ → ℤ := fun k => if IsLong n k then 0 else F k
    have h₁ := sum_perm σ G
    rw [sum_congr rfl fun k hk =>
      show G (σ (Fin.ofNat _ k)) = if IsLong n k then 0 else F (q k) from
        ite_congr (propext (pos k (mem_range.1 hk))) (fun _ => rfl) fun _ => rfl,
      sum_short n _ fun k hk => ite_eq_left hk, sum_short n _ fun k hk => ite_eq_left hk] at h₁
    convert h₁ using 2 with j hj j hj <;> rw [mem_range] at hj <;>
      simp only [show ¬ IsLong n (j + 1) by omega, show ¬ IsLong n (n + 2 + j) by omega, ite_false]
  have short : ∀ j < n, ¬ IsLong n (q (j + 1)) ∧ ¬ IsLong n (q (n + 2 + j)) := fun j hj =>
    ⟨fun h => by have := (pos _ (by omega)).1 h; omega,
      fun h => by have := (pos _ (by omega)).1 h; omega⟩
  have low := levels hy short hsum
  have hXY : ∑ j ∈ range n, (len n b y (q (j + 1)) : ℤ) + ∑ j ∈ range n,
      (len n b y (q (n + 2 + j)) : ℤ) = 6 * ((b + 1) * (n * (n + 1))) := by
    rw [← sum_add_distrib, hsum fun k => (len n b y k : ℤ), sum_pairs hy]
  zify [half, slack] at hX hY
  set W := ∑ j ∈ range (n + 1), (∑ i ∈ range j, (len n b y (q (i + 1)) : ℤ) +
    ∑ i ∈ range j, (len n b y (q (n + 2 + i)) : ℤ))
  set X := ∑ j ∈ range n, (len n b y (q (j + 1)) : ℤ) with hXdef
  set Y := ∑ j ∈ range n, (len n b y (q (n + 2 + j)) : ℤ)
  set D := ∑ j ∈ range n, ((level n (q (j + 1)) - (j + 1)) ^ 2 +
    (level n (q (n + 2 + j)) - (j + 1)) ^ 2)
  set c : ℤ := (b + 1) * (n * (n + 1))
  have hD : 0 ≤ D := sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hX₀ : 3 * c ≤ X := by linarith
  have hX₁ : D + 2 * (n + 2) * (X - 3 * c) ≤ 0 := by linarith
  have hX₂ : 0 ≤ (n + 2) * (X - 3 * c) := mul_nonneg (by positivity) (by linarith)
  have hX₃ : X = 3 * c := by nlinarith
  -- Every job of the first group has the level of its position.
  have hlev : ∀ j < n, level n (q (j + 1)) = j + 1 := by
    intro j hj
    have h₁ := (sum_eq_zero_iff_of_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)).1
      (show D = 0 by linarith) j (mem_range.2 hj)
    have h₂ := pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h₁).1
    linarith
  refine ⟨(range n).filter fun j => n < q (j + 1), filter_subset _ _, ?_⟩
  have h₁ : X = ∑ j ∈ range n, 6 * ((b : ℤ) + 1) * (j + 1) +
      ∑ j ∈ range n, ((if n < q (j + 1) then 2 * (y (j + 1) : ℤ) else 0) - y (j + 1)) := by
    rw [hXdef, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have h₂ := hlev j hj'
    rw [len_short hy (short j hj').1, h₂]
    unfold level at h₂
    unfold dev
    split_ifs at h₂ ⊢ with h₃ h₄ h₄
    · omega
    · rw [show q (j + 1) = j + 1 by omega]; ring
    · rw [show q (j + 1) - (n + 1) = j + 1 by omega]; ring
    · omega
  rw [← mul_sum, sum_sub_distrib, ← sum_filter, ← mul_sum] at h₁
  have h₂ := two_sum_succ n
  have h₃ : ∑ j ∈ range n, (y (j + 1) : ℤ) = 2 * b := by exact_mod_cast total
  have h₄ : 2 * ∑ j ∈ range n with n < q (j + 1), (y (j + 1) : ℤ) = 2 * b := by
    linear_combination hX₃ - h₁ + h₃ - 3 * ((b : ℤ) + 1) * h₂
  have h₅ : ∑ j ∈ range n with n < q (j + 1), (y (j + 1) : ℤ) = b := by linarith
  exact_mod_cast h₅

/-! ### From a partition to a schedule -/

private theorem disjoint_of_end_le {a b c d : ℕ} (h : a + b ≤ c) :
    Disjoint (Ico a (a + b)) (Ico c (c + d)) :=
  disjoint_left.2 fun v hv hv' => by
    rw [mem_Ico] at hv hv'
    omega

private theorem arrange {n b : ℕ} {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 2 * b)
    (total : ∑ j ∈ range n, y (j + 1) = 2 * b) {S : Finset ℕ} (hS : S ⊆ range n)
    (hb : ∑ j ∈ S, y (j + 1) = b) :
    ∃ (μ : Fin (2 * n + 4) → Fin 2) (t : Fin (2 * n + 4) → ℕ),
      IsSingleServerSchedule (fun _ => setup n b) (fun j => len n b y j) μ t ∧
        ∑ j, t j ≤ setup n b * ((n + 2) * (2 * n + 3)) + slack n b := by
  classical
  have lt_of_mem : ∀ {j}, j ∈ S → j < n := fun hj => mem_range.1 (hS hj)
  -- The setups follow the list of jobs, with the two jobs of the pairs in `S` exchanged.
  let e : ℕ → ℕ := fun k => if 0 < k ∧ k - 1 ∈ S then k + (n + 1)
    else if n + 2 ≤ k ∧ k - (n + 2) ∈ S then k - (n + 1) else k
  have e_lo : ∀ j ∈ S, e (j + 1) = n + 2 + j := fun j hj => by
    simp only [e, Nat.succ_pos, Nat.add_sub_cancel, hj, and_self, ite_true]
    omega
  have e_hi : ∀ j ∈ S, e (n + 2 + j) = j + 1 := fun j hj => by
    have h : n + 2 + j - 1 ∉ S := fun h => absurd (lt_of_mem h) (by omega)
    simp only [e, h, and_false, ite_false, Nat.add_sub_cancel_left, hj, and_true, Nat.le_add_right,
      ite_true]
    omega
  have e_id : ∀ k, (∀ j ∈ S, k ≠ j + 1 ∧ k ≠ n + 2 + j) → e k = k := by
    intro k hk
    simp only [e]
    split_ifs with h₁ h₂
    · exact absurd (by omega) (hk _ h₁.2).1
    · exact absurd (by omega) (hk _ h₂.2).2
    · rfl
  have cases : ∀ k, (∃ j ∈ S, k = j + 1 ∨ k = n + 2 + j) ∨ e k = k := fun k =>
    or_iff_not_imp_left.2 fun h => e_id k (by simpa only [not_exists, not_and, not_or] using h)
  have inv : ∀ k, e (e k) = k := by
    intro k
    obtain ⟨j, hj, rfl | rfl⟩ | h := cases k
    · rw [e_lo j hj, e_hi j hj]
    · rw [e_hi j hj, e_lo j hj]
    · rw [h, h]
  have lt : ∀ k, k < 2 * n + 4 → e k < 2 * n + 4 := by
    intro k hk
    obtain ⟨j, hj, rfl | rfl⟩ | h := cases k
    · rw [e_lo j hj]
      have := lt_of_mem hj
      omega
    · rw [e_hi j hj]
      omega
    · rwa [h]
  let p : ℕ → ℕ := fun k => len n b y (e k)
  have long : ∀ k, IsLong n k → p k = (n + 1) * setup n b + half n b := fun k hk => by
    simp only [p, e_id k fun j hj => by have := lt_of_mem hj; omega, len_long hk]
  have hp : ∀ j ∈ range n, (p (j + 1) : ℤ) + p (n + 2 + j) = 12 * (b + 1) * (j + 1) ∧
      (p (j + 1) : ℤ) = 6 * (b + 1) * (j + 1) +
        ((if j ∈ S then 2 * (y (j + 1) : ℤ) else 0) - y (j + 1)) := by
    intro j hj
    have hj' := mem_range.1 hj
    obtain ⟨h₁, h₂⟩ := len_pair hy hj'
    by_cases h : j ∈ S
    · simp only [p, e_lo j h, e_hi j h, h, ite_true, h₁, h₂]
      constructor <;> ring
    · have h₃ : ∀ i ∈ S, i ≠ j := fun i hi hij => h (hij ▸ hi)
      simp only [p, e_id (j + 1) fun i hi => ⟨by have := h₃ i hi; omega, by omega⟩,
        e_id (n + 2 + j) fun i hi => ⟨by have := lt_of_mem hi; omega, by have := h₃ i hi; omega⟩,
        h, ite_false, h₁, h₂]
      constructor <;> ring
  -- The two groups have equal sums.
  have hx : ∑ j ∈ range n, p (j + 1) = half n b := by
    zify [half]
    rw [sum_congr rfl fun j hj => (hp j hj).2, sum_add_distrib, ← mul_sum, sum_sub_distrib,
      ← sum_filter, ← mul_sum, filter_mem_eq_inter, inter_eq_right.2 hS]
    have h₁ : ∑ j ∈ range n, (y (j + 1) : ℤ) = 2 * b := by exact_mod_cast total
    have h₂ : ∑ j ∈ S, (y (j + 1) : ℤ) = b := by exact_mod_cast hb
    rw [h₁, h₂]
    linear_combination 3 * ((b : ℤ) + 1) * two_sum_succ n
  have hz : ∑ j ∈ range n, p (n + 2 + j) = half n b := by
    have h₁ : ∑ j ∈ range n, ((p (j + 1) : ℤ) + p (n + 2 + j)) = 2 * half n b := by
      rw [sum_congr rfl fun j hj => (hp j hj).1, ← mul_sum]
      push_cast [half]
      linear_combination 6 * ((b : ℤ) + 1) * two_sum_succ n
    rw [sum_add_distrib] at h₁
    zify at hx ⊢
    linarith
  -- The delay of a setup is the sum of the short jobs before it.
  let w : ℕ → ℕ := fun k => if IsLong n k then 0 else p k
  let u : ℕ → ℕ := fun k => ∑ i ∈ range k, w i
  have mono : ∀ {k l}, k ≤ l → u k ≤ u l := fun h => sum_le_sum_of_subset (range_subset_range.2 h)
  have u₁ : ∀ j ≤ n, u (j + 1) = ∑ i ∈ range j, p (i + 1) := fun j hj => by
    simp only [u]
    rw [sum_range_succ', show w 0 = 0 from ite_eq_left (by omega), add_zero]
    exact sum_congr rfl fun i hi => ite_eq_right (by rw [mem_range] at hi; omega)
  have u₂ : ∀ j ≤ n, u (n + 2 + j) = half n b + ∑ i ∈ range j, p (n + 2 + i) := fun j hj => by
    simp only [u]
    rw [sum_range_add, sum_range_succ, show w (n + 1) = 0 from ite_eq_left (by omega), add_zero]
    exact congrArg₂ _ ((u₁ n le_rfl).trans hx)
      (sum_congr rfl fun i hi => ite_eq_right (by rw [mem_range] at hi; omega))
  have u₃ : u (2 * n + 3) = 2 * half n b := by
    simp only [u]
    rw [show 2 * n + 3 = n + 2 + n + 1 by omega, sum_range_succ,
      show w (n + 2 + n) = 0 from ite_eq_left (by omega), add_zero, Nat.two_mul]
    exact (u₂ n le_rfl).trans (by rw [hz])
  let T : ℕ → ℕ := fun k => k * setup n b + u k
  let m : ℕ → Fin 2 := fun k => if k = 0 ∨ n + 2 ≤ k ∧ k ≤ 2 * n + 2 then 0 else 1
  have before : ∀ {k l}, k < l → T k + (setup n b + w k) ≤ T l := by
    intro k l hkl
    have h₁ : (k + 1) * setup n b ≤ l * setup n b := Nat.mul_le_mul_right _ hkl
    have h₂ : u (k + 1) ≤ u l := mono hkl
    simp only [u, sum_range_succ] at h₂
    simp only [T, u]
    rw [Nat.succ_mul] at h₁
    omega
  have ends : ∀ {k l}, k < l → l < 2 * n + 4 → m k = m l → T k + (setup n b + p k) ≤ T l := by
    intro k l hkl hl hm
    by_cases h : IsLong n k
    · rw [long k h]
      obtain rfl | rfl | rfl | rfl := h
      · have hl₁ : n + 2 ≤ l := by
          by_contra hcon
          simp [m, show l ≠ 0 by omega, hcon] at hm
        have h₁ : (n + 2) * setup n b ≤ l * setup n b := Nat.mul_le_mul_right _ hl₁
        have h₂ : u (n + 2) ≤ u l := mono hl₁
        have h₃ : u (n + 2) = half n b := u₂ 0 (Nat.zero_le _)
        have h₄ : u 0 = 0 := rfl
        have h₅ : (n + 2) * setup n b = (n + 1) * setup n b + setup n b := Nat.succ_mul _ _
        simp only [T]
        omega
      · obtain rfl : l = 2 * n + 3 := by
          by_contra hcon
          simp [m, show l ≠ 0 by omega, show n + 2 ≤ l by omega, show l ≤ 2 * n + 2 by omega] at hm
        have h₁ : (2 * n + 3) * setup n b =
          (n + 1) * setup n b + setup n b + (n + 1) * setup n b := by ring
        have h₂ := (u₁ n le_rfl).trans hx
        simp only [T]
        omega
      · obtain rfl : l = 2 * n + 3 := by omega
        simp [m] at hm
        omega
      · omega
    · have h₁ : w k = p k := ite_eq_right h
      exact h₁ ▸ before hkl
  let σ : Equiv.Perm (Fin (2 * n + 4)) :=
    Function.Involutive.toPerm (fun j => ⟨e j, lt j j.isLt⟩) fun j => Fin.ext (inv j)
  have ne : ∀ {j k}, j ≠ k → (σ j : ℕ) ≠ σ k := fun hjk h => hjk (σ.injective (Fin.ext h))
  have hlen : ∀ j : Fin (2 * n + 4), len n b y j = p (σ j) := fun j =>
    congrArg (len n b y) (inv j).symm
  refine ⟨fun j => m (σ j), fun j => T (σ j), ⟨fun j k hjk => ?_, fun j k hjk hm => ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne (ne hjk) with h | h
    · exact disjoint_of_end_le ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (before h))
    · exact (disjoint_of_end_le
        ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (before h))).symm
  · simp only [hlen, Nat.add_assoc]
    rcases lt_or_gt_of_ne (ne hjk) with h | h
    · exact disjoint_of_end_le (ends h (σ k).isLt hm)
    · exact (disjoint_of_end_le (ends h (σ j).isLt hm.symm)).symm
  · have h₁ : ∑ k ∈ range (2 * n + 4), u k = slack n b := by
      rw [sum_slots, u₃, show u 0 = 0 from rfl,
        sum_congr rfl fun j hj => u₁ j (Nat.lt_succ_iff.1 (mem_range.1 hj)),
        sum_congr rfl fun j hj => u₂ j (Nat.lt_succ_iff.1 (mem_range.1 hj)), sum_add_distrib,
        sum_const, card_range, smul_eq_mul]
      zify [half, slack]
      have h₂ := sum_prefix n fun j => (p (j + 1) : ℤ) + p (n + 2 + j)
      rw [sum_congr rfl fun j hj => show ((n : ℤ) - j) * ((p (j + 1) : ℤ) + p (n + 2 + j)) =
        12 * (b + 1) * (((n : ℤ) - j) * (j + 1)) by rw [(hp j hj).1]; ring, ← mul_sum] at h₂
      simp only [sum_add_distrib] at h₂
      linear_combination h₂ + 2 * ((b : ℤ) + 1) * six_sum_mul n
    refine ((Equiv.sum_comp σ fun j => T j).trans (sum_range T).symm).trans_le ?_
    simp only [T]
    rw [sum_add_distrib, ← sum_mul, sum_index, h₁, Nat.mul_comm]

/-! ### The reduction -/

-- The instance for a list `ys` of sum `2 b`. The bound adds the starts of the setups without delay,
-- the total delay `slack n b`, the setup times and the lengths of the jobs.
private def target (b : ℕ) (ys : List ℕ) : SingleServerTwoMachinesEqualSetupMakespanInstance :=
  let n := ys.length
  let s := setup n b
  let long := (n + 1) * s + half n b
  (s, long :: ys.zipIdx.map (fun p => 6 * (b + 1) * (p.2 + 1) - p.1) ++
      long :: ys.zipIdx.map (fun p => 6 * (b + 1) * (p.2 + 1) + p.1) ++ [long, long],
    s * ((n + 2) * (2 * n + 3)) + slack n b + ((2 * n + 4) * s + (4 * long + 2 * half n b)))

private theorem target_get (b : ℕ) (ys : List ℕ) {q : ℕ} (hq : q < (target b ys).2.1.length) :
    (target b ys).2.1[q] = len ys.length b (fun i => (0 :: ys).getD i 0) q := by
  have hq' : q < 2 * ys.length + 4 := by
    simp [target] at hq
    omega
  simp only [target, len, List.getElem_append, List.length_append, List.length_cons,
    List.length_map, List.length_zipIdx]
  split_ifs with h₁ h₂ h₃ h₄ h₃ h₄ h₃ h₄ <;> try omega
  · obtain rfl : q = 0 := by omega
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    simp [show j < ys.length by omega]
  · obtain rfl : q = ys.length + 1 := by omega
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, q = ys.length + 1 + (j + 1) := ⟨q - (ys.length + 2), by omega⟩
    simp [show j < ys.length by omega]
  · obtain rfl | rfl : q = 2 * ys.length + 2 ∨ q = 2 * ys.length + 3 := by omega
    · simp [show 2 * ys.length + 2 - (ys.length + 1 + (ys.length + 1)) = 0 by omega]
    · simp [show 2 * ys.length + 3 - (ys.length + 1 + (ys.length + 1)) = 1 by omega]

private theorem feasible_get_iff {s K N : ℕ} {L : List ℕ} {f : ℕ → ℕ} (hN : L.length = N)
    (hf : ∀ q (h : q < L.length), L[q] = f q) :
    SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (s, L, K) ↔
      ∃ (μ : Fin N → Fin 2) (t : Fin N → ℕ),
        IsSingleServerSchedule (fun _ => s) (fun j => f j) μ t ∧ ∑ j, (t j + s + f j) ≤ K := by
  subst hN
  have h : L.get = fun j : Fin L.length => f j := funext fun j => hf j j.isLt
  simp only [SingleServerTwoMachinesEqualSetupTotalCompletionFeasible, h]

private theorem target_iff {b : ℕ} {ys : List ℕ} (total : ys.sum = 2 * b) :
    SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (target b ys) ↔
      ∃ s : List ℕ, s.Sublist ys ∧ s.sum = b := by
  set n := ys.length with hn
  let y : ℕ → ℕ := fun i => (0 :: ys).getD i 0
  have entries : (List.range n).map (fun j => y (j + 1)) = ys :=
    List.ext_getElem (by simp [hn]) fun j _ h => by simp [y, h]
  have total' : ∑ j ∈ range n, y (j + 1) = 2 * b := by
    rw [← total, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range, entries]
  have hy : ∀ i, y i ≤ 2 * b := by
    intro i
    simp only [y, List.getD_eq_getElem?_getD, ← total]
    cases h : (0 :: ys)[i]? with
    | none => exact Nat.zero_le _
    | some a => simpa using List.le_sum_of_mem (List.mem_of_getElem? h)
  have size : (target b ys).2.1.length = 2 * n + 4 := by
    simp [target]
    omega
  have work : ∑ j : Fin (2 * n + 4), len n b y j =
      4 * ((n + 1) * setup n b + half n b) + 2 * half n b := by
    have h := sum_pairs hy (n := n)
    rw [sum_add_distrib] at h
    rw [← sum_range fun j => len n b y j, sum_slots, sum_range_succ, sum_range_succ,
      len_long (by omega), len_long (by omega), len_long (by omega), len_long (by omega)]
    zify [half]
    linear_combination h
  -- The bound of the instance is a bound on the total delay.
  have delay : SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (target b ys) ↔
      ∃ (μ : Fin (2 * n + 4) → Fin 2) (t : Fin (2 * n + 4) → ℕ),
        IsSingleServerSchedule (fun _ => setup n b) (fun j => len n b y j) μ t ∧
          ∑ j, t j ≤ setup n b * ((n + 2) * (2 * n + 3)) + slack n b := by
    refine (feasible_get_iff size fun q hq => target_get b ys hq).trans (exists₂_congr fun μ t =>
      and_congr_right fun _ => ?_)
    rw [sum_add_distrib, sum_add_distrib, work, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    simp only [← hn]
    omega
  rw [delay]
  conv_rhs => rw [← entries]
  rw [List.exists_sublist_map_sum_eq_iff _ List.nodup_range]
  constructor
  · rintro ⟨μ, t, h, cost⟩
    obtain ⟨S, hS, hb⟩ := extract hy total' h cost
    exact ⟨S, fun j hj => List.mem_range.2 (mem_range.1 (hS hj)), hb⟩
  · rintro ⟨S, hS, hb⟩
    exact arrange hy total' (fun j hj => mem_range.2 (List.mem_range.1 (hS j hj))) hb

open BitstringEncoding Partition Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyDecodable_list polyDecodable_nat polyIte)

private theorem polyTarget : PolyRaw fun p : ℕ × List ℕ => target p.1 p.2 := by
  have b : PolyRaw fun p : ℕ × List ℕ => p.1 := PolyRaw.fst
  have ys : PolyRaw fun p : ℕ × List ℕ => p.2 := PolyRaw.snd
  have n : PolyRaw fun p : ℕ × List ℕ => p.2.length := ys.comp PolyRaw.length
  have num (k : ℕ) : PolyRaw fun _ : ℕ × List ℕ => k := PolyRaw.const k
  have base : PolyRaw fun p : ℕ × List ℕ => (p.1 + 1) * (p.2.length * (p.2.length + 1)) :=
    (b.natAdd (num 1)).natMul (n.natMul (n.natAdd (num 1)))
  have h : PolyRaw fun p : ℕ × List ℕ => half p.2.length p.1 := (num 3).natMul base
  have r : PolyRaw fun p : ℕ × List ℕ => slack p.2.length p.1 :=
    base.natMul (((num 5).natMul n).natAdd (num 13))
  have s : PolyRaw fun p : ℕ × List ℕ => setup p.2.length p.1 := r.natAdd (num 1)
  have long : PolyRaw fun p : ℕ × List ℕ =>
      (p.2.length + 1) * setup p.2.length p.1 + half p.2.length p.1 :=
    ((n.natAdd (num 1)).natMul s).natAdd h
  have index : PolyRaw fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have entry : PolyRaw fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have num' (k : ℕ) : PolyRaw fun _ : (ℕ × List ℕ) × (ℕ × ℕ) => k := PolyRaw.const k
  have mid : PolyRaw fun p : (ℕ × List ℕ) × (ℕ × ℕ) => 6 * (p.1.1 + 1) * (p.2.2 + 1) :=
    ((num' 6).natMul ((PolyRaw.fst.comp PolyRaw.fst).natAdd (num' 1))).natMul
      (index.natAdd (num' 1))
  have lows : PolyRaw fun p : ℕ × List ℕ =>
      p.2.zipIdx.map fun d => 6 * (p.1 + 1) * (d.2 + 1) - d.1 := ys.listMapIdx (mid.natSub entry)
  have highs : PolyRaw fun p : ℕ × List ℕ =>
      p.2.zipIdx.map fun d => 6 * (p.1 + 1) * (d.2 + 1) + d.1 := ys.listMapIdx (mid.natAdd entry)
  exact s.pair ((((long.cons lows).append (long.cons highs)).append (long.cons long.singleton)).pair
    (((s.natMul ((n.natAdd (num 2)).natMul (((num 2).natMul n).natAdd (num 3)))).natAdd r).natAdd
      (((((num 2).natMul n).natAdd (num 4)).natMul s).natAdd
        (((num 4).natMul long).natAdd ((num 2).natMul h)))))

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, total completion
time (`P2;S1|s_i=s|ΣC_i`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Hall, Potts and Sriskandarajah (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_singleServerTwoMachinesEqualSetupTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleServerTwoMachinesEqualSetupTotalCompletionDec := by
  classical
  -- Doubling the entries of a PARTITION instance makes their sum even.
  obtain ⟨f, hf, he⟩ := polyTarget
  have reject := (PolyRaw.const (α := List Bool) ([] : List Bool)).isPolyTime
  have valid := polyDecodable_list polyDecodable_nat _ polyId
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf) reject, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some as =>
    have total : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    simp only [hx, Option.isSome_some, ite_true, Function.comp_apply, reduceToSubsetSum,
      ← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS]
    rw [show bitEncode (as.sum :: as.map (· * 2)) = bitEncode (as.sum, as.map (· * 2)) from rfl, he,
      Bool.eq_iff_iff]
    simp only [partitionDec, hx, singleServerTwoMachinesEqualSetupTotalCompletionDec,
      bitDecode_bitEncode, decide_eq_true_eq, WellFormed, true_and, target_iff total,
      feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion
