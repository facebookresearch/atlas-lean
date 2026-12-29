/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Financing one service run when groups may dispatch separately -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SharedRouteBreakawaySubsidy
open Finset

/-- **Cumulative route charges from the left end of the client list.** The first
client pays the dispatch charge $c$; each following client pays the smaller of $c$
and the distance from the preceding stop. The argument is how many clients, starting
at index zero, have already been charged. A nonempty group can serve itself for the
dispatch charge plus the distance between its extreme stops.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
alternatives. The service cost and charge schedule are specified here. -/
def invoice (c : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => c
  | n + 2 => invoice c x (n + 1) + min c (x (n + 1) - x n)

/-- **Long gaps price exactly the subsidy needed to keep a single shared route.**
Serve clients $0$ through $n$ in nondecreasing location order. Their nonnegative
charges must let no consecutive group pay more than dispatching on its own. This
also protects a group omitting intermediate clients, since its bill only falls.
The left-to-right charges are feasible and collect at least as much on every
initial segment as any feasible scheme. The uncovered part of the full route
cost equals the sum, over adjacent gaps, of their excess above the dispatch cost.
Thus the route can finance itself with no profitable exit precisely when no gap
exceeds the dispatch cost, including when clients coincide or there is only one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the choice
comparison. The charge construction and breakaway test are derived here. -/
theorem route (c : ℝ) (charge : 0 ≤ c) (x : ℕ → ℝ) (order : Monotone x) (n : ℕ) :
    let P := invoice c x
    let feasible := fun b : ℕ → ℝ => b 0=0 ∧ (∀ i≤n, b i≤b (i + 1)) ∧
      ∀ i j : ℕ, i≤j → j≤n → b (j + 1) - b i≤c + x j - x i
    feasible P ∧ (∀ b, feasible b → ∀ j≤n, b (j + 1)≤P (j + 1)) ∧
      IsLeast {z | ∃ b, feasible b ∧ z=c + x n - x 0 - b (n + 1)}
        (∑ i ∈ range n, max 0 (x (i + 1) - x i - c)) ∧
      ((∃ b, feasible b ∧ b (n + 1)=c + x n - x 0) ↔ ∀ i<n, x (i + 1) - x i≤c) := by
  intro P feasible
  let gap := fun i => x (i + 1) - x i
  have nn i : 0≤gap i := sub_nonneg.mpr (order (Nat.le_succ i))
  have inc i : P i≤P (i + 1) ∧ P (i + 1)≤P i + c := by
    cases i with
    | zero => simpa [P, invoice] using charge
    | succ i =>
      change P (i + 1)≤P (i + 1) + min c (gap i) ∧ P (i + 1) + min c (gap i)≤P (i + 1) + c
      exact ⟨le_add_of_nonneg_right (le_min charge (nn i)), add_le_add_right (min_le_left ..) _⟩
  have block i j (ij : i≤j) : P (j + 1) - P i≤c + x j - x i := by
    induction j with
    | zero => have e : i=0 := by omega
              subst i; simp [P, invoice]
    | succ j ih =>
      by_cases e : i=j + 1
      · rw [e]; linarith only [(inc (j + 1)).2]
      · have h := ih (by omega); change P (j + 1) + min c (gap j) - P i≤_
        have le := min_le_right c (gap j); dsimp [gap] at le; linarith only [le, h]
  have fit : feasible P := ⟨rfl, fun i _ => (inc i).1, fun i j ij _ => block _ _ ij⟩
  have top b (f : feasible b) j (jn : j≤n) : b (j + 1)≤P (j + 1) := by
    have split m (bound : m≤n) : ∃ i≤m, b i + c + x m - x i≤P (m + 1) := by
      induction m with
      | zero => exact ⟨0, le_rfl, by rw [f.1]; simp [P, invoice]⟩
      | succ m ih =>
        obtain ⟨i, im, old⟩ := ih (by omega)
        change ∃ i≤m + 1, b i + c + x (m + 1) - x i≤P (m + 1) + min c (gap m)
        rcases le_total c (gap m) with far|near
        · rw [min_eq_left far]; refine ⟨m + 1, le_rfl, ?_⟩
          linarith only [old, f.2.2 i m im (by omega)]
        · rw [min_eq_right near]; refine ⟨i, by omega, ?_⟩; dsimp [gap]; linarith only [old]
    obtain ⟨i, ij, bound⟩ := split j jn; linarith only [bound, f.2.2 i j ij jn]
  have balance k : c + x k - x 0 - P (k + 1)=∑ i ∈ range k, max 0 (gap i - c) := by
    induction k with
    | zero => simp [P, invoice]
    | succ k ih =>
      rw [sum_range_succ,← ih]; change c + x (k + 1) - x 0 - (P (k + 1) + min c (gap k))=_
      rcases le_total c (gap k) with l|r
      · rw [min_eq_left l, max_eq_right (sub_nonneg.mpr l)]; dsimp [gap]; ring
      · rw [min_eq_right r, max_eq_left (sub_nonpos.mpr r)]; dsimp [gap]; ring
  refine ⟨fit, top,⟨⟨P, fit, (balance n).symm⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨b, f, rfl⟩; rw [← balance]; linarith only [top b f n le_rfl]
  · rintro ⟨b, f, full⟩ i hi; have bound := top b f n le_rfl; rw [full] at bound
    have v := single_le_sum (f := fun j => max 0 (gap j - c))
      (fun j _ => le_max_left ..) (mem_range.mpr hi)
    have h := le_max_right 0 (gap i - c); linarith only [h, v, balance n, bound]
  · intro closed; refine ⟨P, fit, ?_⟩
    have zero : (∑ i ∈ range n, max 0 (gap i - c))=0 := sum_eq_zero (fun i hi =>
      max_eq_left (sub_nonpos.mpr (closed i (mem_range.mp hi))))
    linarith only [balance n, zero]

end MathlibExt.GameTheory.SharedRouteBreakawaySubsidy
