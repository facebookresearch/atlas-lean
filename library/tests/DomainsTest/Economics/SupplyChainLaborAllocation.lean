/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SupplyChainLaborAllocation

/-!
# Tests for efficient labor allocation along a supply chain

For $0 < \alpha < 1$ and total labor $l > 0$, with all productivities equal to $1$ (so that
$\sum_n \alpha^n \lvert \log z_n \rvert = 0$), the maximal consumption is $l$, no allocation with a
convergent series of logarithms exceeds the bound, and a divergent series of logarithms has partial
sums tending to $-\infty$.
-/

open Filter Finset Real Domains.Economics.SupplyChainLaborAllocation

namespace DomainsTest.Economics.SupplyChainLaborAllocation

/-- For $0 < \alpha < 1$ and $l > 0$, with all productivities equal to $1$, some allocation of
total labor at most $l$ attains consumption $l$. -/
example {α l : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hl : 0 < l) :
    ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧ Summable L ∧ ∑' n, L n ≤ l ∧
      Summable (fun n => α ^ n * log (1 * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) ∧
      exp (∑' n, α ^ n * log (1 * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) = l := by
  obtain ⟨-, L, hL, hLs, hLl, hs, he⟩ :=
    efficient_labor_allocation (z := fun _ => 1) hα₀ hα₁ (fun _ => one_pos) (by simp) hl
  exact ⟨L, hL, hLs, hLl, hs, by simpa using he⟩

/-- For $0 < \alpha < 1$ and $l > 0$, with all productivities equal to $1$, no allocation of total
labor at most $l$ with a convergent series of logarithms has consumption above $l$. -/
example {α l : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hLs : Summable L) (hLl : ∑' n, L n ≤ l)
    (hs : Summable fun n => α ^ n * log (1 * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) :
    exp (∑' n, α ^ n * log (1 * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) ≤ l := by
  have h := ((efficient_labor_allocation (z := fun _ => 1) hα₀ hα₁ (fun _ => one_pos) (by simp)
    hl).1 L hL hLs hLl).2 hs
  simpa using h

/-- For $0 < \alpha < 1$, $l > 0$ and productivities $z_n > 0$ with
$\sum_n \alpha^n \lvert \log z_n \rvert < \infty$, an allocation of total labor at most $l$ whose
series of logarithms diverges has partial sums tending to $-\infty$. -/
example {α l : ℝ} {z : ℕ → ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hz : ∀ n, 0 < z n)
    (hzs : Summable fun n => α ^ n * |log (z n)|) (hl : 0 < l) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hLs : Summable L) (hLl : ∑' n, L n ≤ l)
    (hns : ¬ Summable fun n => α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) :
    Tendsto (fun N => ∑ n ∈ range N,
      α ^ n * log (z n * L n ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α)))) atTop atBot :=
  ((efficient_labor_allocation hα₀ hα₁ hz hzs hl).1 L hL hLs hLl).1 hns

end DomainsTest.Economics.SupplyChainLaborAllocation
