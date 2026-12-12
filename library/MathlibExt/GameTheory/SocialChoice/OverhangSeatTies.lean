/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Assigning a tied-seat gap inventory under two caucus guarantees -/

@[expose] public section
namespace MathlibExt.GameTheory.OverhangSeatTies
open Finset

/-- **First-caucus rotation counts by expanding house size.** A circle of tied seat
claims has one gap after each compulsory claim. Index the lengths from longest to
shortest, with length $N-1-i$ in class $i<N$ and class $N-1$ empty. If $h_i$ of the
class-$i$ gaps follow first-caucus mandates, the number of successful omission starts in
those gaps grows by the count in classes $0$ through $t$ when the omitted block shrinks
from length $N-t$ to $N-t-1$. Use this established clipped-gap readout only for positive
omitted lengths; its recurrence also defines a formal terminal step. The aggregate gap
inventory is supplied, not inferred or optimized here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns voting
units. The clipped-gap rotation count and its caucus split are defined here. -/
def curve (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => curve h t+∑ i ∈ range (t + 1), h i

/-- **One caucus assignment maximizes protection at every intermediate house size.** The
inventory $g_i$ is given separately for each gap length. Each caucus has an irrevocable
minimum in each class, $a_i,b_i$, with $a_i+b_i≤g_i$; the first caucus has exactly $P$
mandates. Assume its minima total at most $P$ and the second caucus leaves room for $P$.
After reserving all minima, assign the first caucus its remaining quota from longest
gaps first. This meets both guarantees. At every prefix of length classes it attains
the first-caucus minima in the prefix plus the smaller of its residual quota and the
prefix's unreserved inventory. For every other legal split, its lost rotation count at
any depth is exactly the sum of its prefix shortfalls up to that depth. Thus tying the
maximum at that depth requires all those prefixes to be optimal, not just the last one.
Every natural difference is a nonnegative truncated difference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes counted
voting units. The two-caucus reservation and simultaneous protection bounds are derived here. -/
theorem assign (N P : ℕ) (g a b : ℕ → ℕ) (room : ∀ i < N, a i + b i ≤ g i)
    (floors : (∑ i ∈ range N, a i) ≤ P) (seats : P ≤ ∑ i ∈ range N, (g i - b i)) :
    let pref := fun (x : ℕ → ℕ) t => ∑ i ∈ range t, x i
    let E := P - pref a N; let rest := fun i => g i - (a i + b i)
    let top := fun t => pref a t + min E (pref rest t)
    let legal := fun x => pref x N=P ∧ ∀ i < N, a i ≤ x i ∧ x i + b i ≤ g i
    ∃ x, legal x ∧ (∀ t ≤ N, pref x t=top t) ∧
      ∀ y, legal y → ∀ t ≤ N, curve y t ≤ curve x t ∧
        curve x t - curve y t=(∑ j ∈ range t, (top (j + 1) - pref y (j + 1))) ∧
        (curve y t=curve x t ↔ ∀ j < t, pref y (j + 1)=top (j + 1)) := by
  intro pref E rest top legal
  have succ f k : pref f (k + 1)=pref f k + f k := sum_range_succ ..
  have add f h k : pref (fun i => f i + h i) k=pref f k + pref h k := sum_add_distrib
  have mono f t k (tk : t ≤ k) : pref f t ≤ pref f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono tk) (fun _ _ _ => Nat.zero_le _)
  have supply : E ≤ pref rest N := by
    have e : pref a N + pref rest N=∑ i ∈ range N, (g i - b i) := by
      rw [← add]; apply sum_congr rfl; intro i hi; dsimp [rest]
      have := room i (mem_range.mp hi); omega
    dsimp [E]
    change pref a N ≤ P at floors; omega
  let X := fun i => a i + (min E (pref rest (i + 1)) - min E (pref rest i))
  have fill t : pref X t=top t := by
    induction t with
    | zero => simp [pref, top]
    | succ k ih => rw [succ, ih]; dsimp [X, top]; rw [succ a]; have e := succ rest k; omega
  have ok : legal X := by
    refine ⟨?_, ?_⟩
    · rw [fill]; dsimp [top]; rw [min_eq_left supply]; dsimp [E]
      change pref a N ≤ P at floors; omega
    · intro i hi; have e := succ rest i; have r := room i hi; dsimp [X, rest] at e ⊢; omega
  refine ⟨X, ok, fun t _ => fill t, ?_⟩
  intro y good
  let z := fun i => y i - a i
  have split t (tn : t ≤ N) : pref y t=pref a t + pref z t := by
    rw [← add]; apply sum_congr rfl; intro i hi; dsimp [z]
    have l := (good.2 i ((mem_range.mp hi).trans_le tn)).1; omega
  have cap : pref z N=E := by have l := split N le_rfl; have q := good.1; dsimp [E]; omega
  have bound t (tn : t ≤ N) : pref y t ≤ top t := by
    change pref y t ≤ pref a t + min E (pref rest t)
    rw [split t tn]; apply Nat.add_le_add_left; apply le_min
    · exact (mono z t N tn).trans cap.le
    · apply sum_le_sum; intro i hi; have l := good.2 i ((mem_range.mp hi).trans_le tn)
      have r := room i ((mem_range.mp hi).trans_le tn); dsimp [z, rest]; omega
  intro t tn
  have diff k (kn : k ≤ N) :
      curve y k + (∑ j ∈ range k, (top (j + 1) - pref y (j + 1)))=curve X k := by
    induction k with
    | zero => simp [curve]
    | succ j ih =>
      have prev := ih (by omega); have l := bound (j + 1) kn; have q := fill (j + 1)
      rw [curve, curve, sum_range_succ (fun k => top (k + 1) - pref y (k + 1))]
      change pref X (j + 1)=top (j + 1) at q
      change curve y j + pref y (j + 1) + (_ + _)=curve X j + pref X (j + 1); omega
  have eq := diff t tn
  refine ⟨by omega, by omega,⟨?_, ?_⟩⟩
  · intro tie j jt; have sum0 : (∑ i ∈ range t, (top (i + 1) - pref y (i + 1)))=0 := by omega
    have nn i (_ : i ∈ range t) := Nat.zero_le (top (i + 1) - pref y (i + 1))
    have only := (sum_eq_zero_iff_of_nonneg nn).1 sum0 j (mem_range.mpr jt)
    have l := bound (j + 1) (by omega); omega
  · intro tight; have sum0 : (∑ i ∈ range t, (top (i + 1) - pref y (i + 1)))=0 := by
      apply sum_eq_zero; intro i hi; rw [tight i (mem_range.mp hi), Nat.sub_self]
    omega

end MathlibExt.GameTheory.OverhangSeatTies
