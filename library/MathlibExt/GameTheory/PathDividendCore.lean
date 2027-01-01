/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Reconstructing core splits on a path of two-member dividends -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PathDividendCore

open Finset

/-- **Allocation total in a coalition on a path.** Vertices are $0,\ldots,n$, with edge $i$
joining $i$ and $i+1$. The coalition is represented by its Boolean membership test. A formal
split $t_i$ sends $t_i$ left and $w_i-t_i$ right; this definition allows either formal share
to be negative until the core test enforces its sign. The total paid to the coalition counts
$t_i$ when the left endpoint $i$ is a member and, independently, $w_i-t_i$ when the right
endpoint $i+1$ is a member. (The coalition's worth, by contrast, gets $w_i$ from edge $i$
only when both endpoints are members.)

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, defines coalition stability and
Example 12.3.1, p. 206, gives veto games. The total for adjacent pair games is defined here. -/
def paid (n : ℕ) (w t : ℕ → ℝ) (m : ℕ → Bool) := ∑ i ∈ range n,
  ((if m i then t i else 0) + (if m (i + 1) then w i - t i else 0))

/-- **All path coalitions are stable exactly for nonnegative endpoint shares.** Suppose edge
$i<n$ adds $w_i$ to a coalition's worth when both its endpoints are members and zero
otherwise. For any formal split the grand coalition is paid all edge dividends. Every
coalition is paid at least its worth exactly when $0≤t_i≤w_i$ for every edge. Necessity
already follows from testing the prefix ending at each $i$ and its complement: their slacks
are $t_i$ and $w_i-t_i$. This includes zero dividends and the path without any edges.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, and Example 12.3.1, p. 206,
define the core and the veto characteristic function. This path core test is proved here. -/
theorem test (n : ℕ) (w t : ℕ → ℝ) :
    let worth (m : ℕ → Bool) := ∑ i ∈ range n, if m i && m (i + 1) then w i else 0
    paid n w t (fun _ => true) = (∑ i ∈ range n, w i) ∧
      ((∀ m, worth m ≤ paid n w t m) ↔ ∀ i < n, t i ∈ Set.Icc 0 (w i)) := by
  intro worth; refine ⟨by simp [paid], ?_⟩
  have gap (m : ℕ → Bool) : paid n w t m - worth m = ∑ i ∈ range n,
      ((if m i && !m (i + 1) then t i else 0)+
        (if !m i && m (i + 1) then w i - t i else 0)) := by
    dsimp [paid, worth]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    cases m i <;> cases m (i + 1) <;> simp
  constructor
  · intro core k hk
    have cut (m : ℕ → Bool) : 0 ≤ ∑ i ∈ range n,
        ((if m i && !m (i + 1) then t i else 0)+
        (if !m i && m (i + 1) then w i - t i else 0)) := by
      rw [← gap]; exact sub_nonneg.mpr (core m)
    have l := cut (fun i => decide (i ≤ k)); have r := cut (fun i => decide (k < i))
    have eq₁ (i : ℕ) : (i ≤ k ∧ k ≤ i) ↔ i=k := by omega
    have eq₂ (i : ℕ) : ¬(k < i ∧ i < k) := by omega
    constructor
    · simpa [eq₁, eq₂, hk] using l
    · apply sub_nonneg.mp; simpa [eq₁, eq₂, hk] using r
  · intro shares m; apply sub_nonneg.mp; rw [gap]; apply sum_nonneg; intro i hi
    obtain ⟨a, b⟩ := shares i (mem_range.mp hi)
    cases m i <;> cases m (i + 1) <;> simp <;> linarith

/-- **Prefix inversion of an efficient allocation.** In a path with real payouts $x_j$ at
vertices and dividends $w_i$ at edges, suppose the grand totals agree. The left share of
edge $i$ is uniquely the total payout to its prefix minus the total dividends on earlier
edges. The resulting split reproduces the payout on every vertex: the left end has only
one receipt, an internal vertex gets the right share of its preceding edge and the left
share of its following edge, and the last vertex gets the last right share. The statement
below uses $n+1$ edges to keep both endpoints explicit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, requires efficient stable allocations.
The unique reconstruction on paths of pair dividends is proved here. -/
theorem invert (n : ℕ) (w x : ℕ → ℝ)
    (eff : (∑ j ∈ range (n + 2), x j) = ∑ i ∈ range (n + 1), w i) :
    let t := fun i => (∑ j ∈ range (i + 1), x j) - (∑ j ∈ range i, w j)
    t 0=x 0 ∧ (∀ i < n, x (i + 1) = w i - t i + t (i + 1)) ∧ x (n + 1)=w n - t n ∧
      ∀ u : ℕ → ℝ, u 0=x 0 → (∀ i < n, x (i + 1)=w i - u i + u (i + 1)) → ∀ i ≤ n, u i=t i := by
  intro t; have first : t 0=x 0 := by simp [t]
  have next (i : ℕ) : x (i + 1) = w i - t i + t (i + 1) := by
    dsimp [t]; rw [sum_range_succ (n := i + 1), sum_range_succ w i]; ring
  have last : x (n + 1)=w n - t n := by
    rw [sum_range_succ (n := n + 1), sum_range_succ w n] at eff; dsimp [t]; linarith
  refine ⟨first, fun i _ => next i, last, ?_⟩; intro u u₀ step i hi
  induction i with
  | zero => exact u₀.trans first.symm
  | succ i ih => linarith [ih (by omega), step i (by omega), next i]

end MathlibExt.GameTheory.PathDividendCore
