/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Minimum reserve for a periodic stream of stage payoffs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PeriodicPayoffCredit

open Finset

/-- **Largest forward shortfall from a phase.** In a period of positive length $n$ let
$P_i$ denote cumulative realized payoff minus cumulative promised payments. Its increments
are the known net payoffs after each round of a fixed play schedule. Starting at phase $i$,
the shortfall over the next $k$ rounds is $P_i-P_{i+k}$. The maximum over lengths from zero
through one full period includes zero, so it is a nonnegative reserve requirement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, relates stage
payoffs to their possible averages. This phase-dependent reserve requirement is defined here. -/
def reserve (P : ℕ → ℝ) (n i : ℕ) :=
  univ.sup' univ_nonempty (fun k : Fin (n + 1) => P i - P (i + k))

private theorem window (P : ℕ → ℝ) (n i k : ℕ) (hk : k ≤ n) :
    P i - P (i + k) ≤ reserve P n i :=
  le_sup' (fun j : Fin (n + 1) => P i - P (i + j)) (mem_univ (⟨k, by omega⟩ : Fin (n + 1)))

private theorem minimal (P s : ℕ → ℝ) (step : ∀ i, s (i + 1) ≤ s i + P (i + 1) - P i)
    (nn : ∀ i, 0 ≤ s i) (n i : ℕ) : reserve P n i ≤ s i := by
  have path (k) : s (i + k) ≤ s i + P (i + k) - P i := by
    induction k with
    | zero => simp
    | succ k ih => have add := step (i + k); rw [Nat.add_succ]; linarith
  apply sup'_le; intro k _; linarith [path k.val, nn (i + k.val)]

/-- **Periodic solvency and its exact capacity.** Fix a nonempty $n$-round play cycle
with cumulative net payoff $P$ satisfying $P_{i+n}=P_i+d$. A reserve balance must repeat
every period and remain nonnegative. In every round $i$, after receiving $P_{i+1}-P_i$, it may
discard cash but cannot add any from outside. Such a reserve exists precisely when the
full-period net payoff $d$ is nonnegative. In that case the maximum forward shortfall over
lengths $0$ through $n$ at each phase gives the pointwise least feasible reserve, and the maximum
of these values over phases is the least common storage capacity. Both optima are attained,
including when the full-period net payoff is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, describes feasible
stage-payoff averages. The solvency test and minimum storage capacity are proved here. -/
theorem capacity (P : ℕ → ℝ) (n : ℕ) (pos : 0 < n) (d : ℝ)
    (drift : ∀ i, P (i + n) = P i + d) :
    let ok := fun s : ℕ → ℝ => (∀ i, 0 ≤ s i) ∧ (∀ i, s (i + n)=s i) ∧
      ∀ i, s (i + 1) ≤ s i + P (i + 1) - P i
    let r := reserve P n
    ( (∃ s, ok s) ↔ 0 ≤ d) ∧
      (0 ≤ d → IsLeast {s : ℕ → ℝ | ok s} r ∧
        ∃ C, IsGreatest {v : ℝ | ∃ i<n, v=r i} C ∧
          IsLeast {u : ℝ | ∃ s, ok s ∧ ∀ i, s i ≤ u} C) := by
  classical
  intro ok r
  have nt (i) : 0 ≤ r i := by simpa using window P n i 0 (Nat.zero_le _)
  have periodic (i) : r (i + n)=r i := by
    dsimp [r, reserve]; congr 1; funext k
    rw [show i + n + k.val=i + k.val + n by omega, drift, drift]; ring
  have closed (hd : 0 ≤ d) : ok r := by
    refine ⟨nt, periodic, ?_⟩; intro i; apply sup'_le; intro k _
    have one := window P n i 1 pos
    by_cases e : k.val=n
    · rw [e, drift]; linarith
    · have h := window P n i (k.val + 1) (by omega)
      rw [show i + 1 + k.val=i + (k.val + 1) by omega]; linarith
  have needed (s) (f : ok s) (i) : r i ≤ s i := minimal P s f.2.2 f.1 n i
  constructor
  · constructor
    · rintro ⟨s, nn, per, step⟩
      have sum (k) : s k ≤ s 0 + P k - P 0 := by
        induction k with
        | zero => simp
        | succ k ih => linarith [step k]
      have h := sum n; have pc := per 0; have dc := drift 0
      simp only [Nat.zero_add] at pc dc; linarith
    · intro hd; exact ⟨r, closed hd⟩
  · intro hd; refine ⟨⟨closed hd, fun s f i => needed s f i⟩, ?_⟩
    let _ : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
    let C := univ.sup' univ_nonempty (fun i : Fin n => r i)
    have bounded (i) : r i ≤ C := by
      have rep k (j) : r (j + k * n)=r j := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc, periodic, ih]
      have eq : r i=r (i % n) := by
        conv_lhs => rw [← Nat.mod_add_div i n, mul_comm n (i / n)]
        exact rep _ _
      rw [eq]; exact le_sup' (fun j : Fin n => r j) (mem_univ (⟨i % n, Nat.mod_lt _ pos⟩ : Fin n))
    obtain ⟨j, _, hit⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (fun i : Fin n => r i)
    refine ⟨C,⟨⟨j, j.isLt, hit⟩, ?_⟩,⟨⟨r, closed hd, bounded⟩, ?_⟩⟩
    · rintro _ ⟨i, _, rfl⟩; exact bounded i
    · rintro u ⟨s, f, b⟩; exact hit.le.trans ((needed s f j).trans (b j))

end MathlibExt.GameTheory.PeriodicPayoffCredit
