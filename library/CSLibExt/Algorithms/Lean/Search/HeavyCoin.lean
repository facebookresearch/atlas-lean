/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finding the heavier coin with a balance

Among $n \ge 1$ coins of which exactly one is heavier, by some $\delta > 0$, a balance finds the
heavier coin with $\lceil \log_3 n \rceil$ weighings: ternary search weighs the first third of the
candidate coins against the second third and goes on with the third that holds the heavier coin. No
program that chooses each weighing from the earlier results does better: every one that finds the
heavier coin for every position makes at least $\lceil \log_3 n \rceil$ weighings for some position.
This is the puzzle of the false coin in the case where the false coin is given to be heavier.

* `Weigh`, `oracle`: weighings of two sets of coins, and the answers of the balance.
* `go`, `find`: ternary search among the candidate coins.
* `eval_find`, `countQueries_find`: it finds the heavier coin with at most $\lceil \log_3 n \rceil$
  weighings.
* `exists_le_countQueries`: every correct adaptive program needs $\lceil \log_3 n \rceil$ weighings
  for some position.

Programs are trees of queries in the free monad of Cslib (`Cslib.FreeM`), run by `FreeM.eval` and
charged by `FreeM.countQueries`; $\lceil \log_3 n \rceil$ is `Nat.clog 3 n`.

**Reading.** For $12$ coins, $3$ weighings suffice and are needed, as for $27$ coins; $28$ coins
need $4$ (tests).

## References

* F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946), 231–234.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.HeavyCoin

open Cslib

/-- **Weighings of two sets of coins.** For a natural number $n$, the query with two sets $L$ and
$R$ of the coins $0, \dots, n - 1$ puts $L$ on the left pan and $R$ on the right pan, and receives
the comparison of their weights: smaller, equal or larger.

Source: in substance, the balance of F. J. Dyson, *The problem of the pennies*, The Mathematical
Gazette 30 (1946), 231–234. -/
inductive Weigh (n : ℕ) : Type → Type
  /-- Weigh the coins of $L$ against the coins of $R$. -/
  | weigh (L R : Finset (Fin n)) : Weigh n Ordering

/-- **The answers of a balance when one coin is heavier.** For a natural number $n$, a real number
$\delta$ and a coin $c$ among $n$, every coin weighs $1$ except $c$, which weighs $1 + \delta$, and
a weighing of $L$ against $R$ receives the comparison of the weight of $L$ with that of $R$.

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946),
231–234. -/
noncomputable def oracle {n : ℕ} (δ : ℝ) (c : Fin n) : {ι : Type} → Weigh n ι → ι
  | _, .weigh L R => compare ((L.card : ℝ) + if c ∈ L then δ else 0)
      ((R.card : ℝ) + if c ∈ R then δ else 0)

/-- **The coins with indices in $[a, b)$.** For natural numbers $n$, $a$ and $b$, the coins among
$0, \dots, n - 1$ whose index $i$ satisfies $a \le i < b$.

Source: derived here. -/
def coins (n a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => a ≤ i.val ∧ i.val < b

/-- **Ternary search among the coins $a, \dots, a + m - 1$.** For natural numbers $n$, $a$ and $m$:
when at most one candidate is left, answer $a$. Otherwise weigh the first third of the candidate
coins, $\lceil m/3 \rceil$ of them, against the second third, and go on with the third that holds
the heavier coin: the first when the left pan is heavier, the second when the right pan is heavier,
and the rest when the pans balance.

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946),
231–234. -/
def go (n : ℕ) (a m : ℕ) : FreeM (Weigh n) ℕ :=
  if m ≤ 1 then pure a
  else
    FreeM.lift (Weigh.weigh (coins n a (a + (m + 2) / 3))
        (coins n (a + (m + 2) / 3) (a + 2 * ((m + 2) / 3)))) >>= fun o =>
      match o with
      | .gt => go n a ((m + 2) / 3)
      | .lt => go n (a + (m + 2) / 3) ((m + 2) / 3)
      | .eq => go n (a + 2 * ((m + 2) / 3)) (m - 2 * ((m + 2) / 3))
termination_by m
decreasing_by all_goals omega

/-- **Ternary search among $n$ coins.** For a natural number $n$, ternary search among the coins
$0, \dots, n - 1$.

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946),
231–234. -/
def find (n : ℕ) : FreeM (Weigh n) ℕ := go n 0 n

-- A set of coins with indices in `[a, b)`, `b ≤ n`, has `b - a` coins.
private theorem card_coins {n a b : ℕ} (hb : b ≤ n) : (coins n a b).card = b - a := by
  have : (coins n a b).map Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [coins, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

-- Membership in the set of coins with indices in `[a, b)`.
private theorem mem_coins {n a b : ℕ} (c : Fin n) : c ∈ coins n a b ↔ a ≤ c ∧ (c : ℕ) < b := by
  simp [coins]

-- The search among the coins `a, …, a + m - 1` returns the heavier coin when it is one of them.
private theorem eval_go {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (c : Fin n) (a m : ℕ)
    (hc : a ≤ c ∧ (c : ℕ) < a + m) (hm : a + m ≤ n) :
    (go n a m).eval (oracle δ c) = c := by
  rw [go]
  split_ifs with h1
  · simp only [FreeM.eval_pure]; omega
  · simp only [FreeM.eval_liftBind, oracle]
    have hk : 2 * ((m + 2) / 3) ≤ m := by omega
    rw [card_coins (by omega), card_coins (by omega),
      show a + (m + 2) / 3 - a = (m + 2) / 3 by omega,
      show a + 2 * ((m + 2) / 3) - (a + (m + 2) / 3) = (m + 2) / 3 by omega]
    by_cases hL : (c : ℕ) < a + (m + 2) / 3
    · have h1' : c ∈ coins n a (a + (m + 2) / 3) := (mem_coins c).2 ⟨hc.1, hL⟩
      have h2' : c ∉ coins n (a + (m + 2) / 3) (a + 2 * ((m + 2) / 3)) := fun h =>
        by have := ((mem_coins c).1 h).1; omega
      simp only [h1', h2', ↓reduceIte]
      rw [compare_gt_iff_gt.2 (by linarith)]
      exact eval_go hδ c a _ ⟨hc.1, hL⟩ (by omega)
    · by_cases hR : (c : ℕ) < a + 2 * ((m + 2) / 3)
      · have h1' : c ∉ coins n a (a + (m + 2) / 3) := fun h =>
          by have := ((mem_coins c).1 h).2; omega
        have h2' : c ∈ coins n (a + (m + 2) / 3) (a + 2 * ((m + 2) / 3)) :=
          (mem_coins c).2 ⟨by omega, hR⟩
        simp only [h1', h2', ↓reduceIte]
        rw [compare_lt_iff_lt.2 (by linarith)]
        exact eval_go hδ c (a + (m + 2) / 3) _ ⟨by omega, by omega⟩ (by omega)
      · have h1' : c ∉ coins n a (a + (m + 2) / 3) := fun h =>
          by have := ((mem_coins c).1 h).2; omega
        have h2' : c ∉ coins n (a + (m + 2) / 3) (a + 2 * ((m + 2) / 3)) := fun h =>
          by have := ((mem_coins c).1 h).2; omega
        simp only [h1', h2', ↓reduceIte]
        rw [compare_eq_iff_eq.2 rfl]
        exact eval_go hδ c (a + 2 * ((m + 2) / 3)) _ ⟨by omega, by omega⟩ (by omega)
termination_by m
decreasing_by all_goals omega

-- The search among `m` coins makes at most `⌈log₃ m⌉` weighings, whatever the answers.
private theorem countQueries_go {n : ℕ} (δ : ℝ) (c : Fin n) (a m : ℕ) :
    (go n a m).countQueries (oracle δ c) ≤ Nat.clog 3 m := by
  rw [go]
  split_ifs with h1
  · simp
  · have hlog : Nat.clog 3 m = Nat.clog 3 ((m + 2) / 3) + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) (by omega), show m + 3 - 1 = m + 2 by omega]
    simp only [FreeM.countQueries_liftBind]
    rw [hlog, add_comm]
    refine Nat.add_le_add_right ?_ 1
    generalize oracle δ c (Weigh.weigh _ _) = o
    rcases o with _ | _ | _
    · exact countQueries_go δ c (a + (m + 2) / 3) _
    · exact (countQueries_go δ c _ _).trans (Nat.clog_mono_right 3 (by omega))
    · exact countQueries_go δ c a _
termination_by m
decreasing_by all_goals omega

/-- **Ternary search finds the heavier coin.** For every natural number $n$, every real $\delta > 0$
and every coin $c$ among $n$, ternary search with the answers of the balance on which $c$ is heavier
by $\delta$ returns $c$.

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946),
231–234, in the case where the false coin is given to be heavier. -/
theorem eval_find {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (c : Fin n) :
    (find n).eval (oracle δ c) = c :=
  eval_go hδ c 0 n ⟨Nat.zero_le _, by simp⟩ (by simp)

/-- **Ternary search makes at most $\lceil \log_3 n \rceil$ weighings for every position of the
heavier coin.** For every natural number $n$, every real $\delta$ and every coin $c$ among $n$,
ternary search with the answers of the balance on which $c$ is heavier by $\delta$ makes at most
$\lceil \log_3 n \rceil$ weighings, the integer logarithm rounded up, which is $0$ for $n = 0$.

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946),
231–234, in the case where the false coin is given to be heavier. -/
theorem countQueries_find {n : ℕ} (δ : ℝ) (c : Fin n) :
    (find n).countQueries (oracle δ c) ≤ Nat.clog 3 n :=
  countQueries_go δ c 0 n

/-- **Every adaptive program that finds the heavier coin for every position makes at least
$\lceil \log_3 n \rceil$ weighings for some position.** For every natural number $n \ge 1$, every
real $\delta$ and every program of weighings, which chooses the next weighing from the earlier
results and returns $c$ whenever $c$ is the heavier coin, some position of the heavier coin makes it
weigh at least $\lceil \log_3 n \rceil$ times. For $n \ge 2$ a correct program needs $\delta \ne 0$.

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946),
231–234, in the case where the false coin is given to be heavier. -/
theorem exists_le_countQueries {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (p : FreeM (Weigh n) ℕ)
    (hp : ∀ c : Fin n, p.eval (oracle δ c) = c) :
    ∃ c : Fin n, Nat.clog 3 n ≤ p.countQueries (oracle δ c) := by
  refine FreeM.exists_countQueries_ge_clog 3 (fun q => ?_) p (fun c => oracle δ c) hn
    (fun c c' h => Fin.ext (by simpa [hp] using h))
  cases q
  simp only [Cardinal.mk_fintype, Nat.cast_le]
  decide

end Cslib.Algorithms.Lean.HeavyCoin
