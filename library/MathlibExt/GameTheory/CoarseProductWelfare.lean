/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # The welfare term when coarse play is replaced by independent marginals -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoarseProductWelfare

open Finset Matching.ConstrainedPseudoMarket

/-- **Payoff under a joint action law.** For finite row and column menus, `pay μ u` sums
`μ i j * u i j` over all outcomes. No sign or normalization is assumed on `μ`; when `μ` is a
probability law it is the expected payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, pp. 143–144,
use joint action probabilities. The double sum is the pairing `ConstrainedPseudoMarket.pairing`. -/
abbrev pay {I J : Type*} [Fintype I] [Fintype J] (μ u : I → J → ℝ) : ℝ := pairing μ u

/-- **Exact coarse-to-product deviation transfer.** Compare a joint action law with its
independent marginals. The sum of the two fixed-deviation gains under independent play equals
the sum under joint play plus joint expected welfare minus independent expected welfare.
Hence any terms of welfare depending only on one player's action can be removed from this
correction. Neither independence of the original recommendations nor obedience is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, the footnote discussing (8.17), p. 163, distinguishes
fixed deviations from conditional ones. This exact payoff transfer is proved here. -/
theorem transfer {I J : Type*} [Fintype I] [Fintype J] (μ A B : I → J → ℝ)
    (unit : (∑ i, ∑ j, μ i j) = 1) (r : I) (c : J) (f : I → ℝ) (g : J → ℝ) :
    let p := fun i => ∑ j, μ i j; let q := fun j => ∑ i, μ i j; let π := fun i j => p i * q j
    let dev := fun law => pay law (fun _ j => A r j) - pay law A +
      (pay law (fun i _ => B i c) - pay law B)
    let W := fun i j => A i j + B i j - f i - g j
    dev π - dev μ = pay μ W - pay π W := by
  intro p q π dev W
  have p1 : (∑ i, p i) = 1 := unit
  have q1 : (∑ j, q j) = 1 := by dsimp [q]; rw [sum_comm]; exact unit
  have left (l : I → ℝ) : pay π (fun i _ => l i) = pay μ (fun i _ => l i) := by
    dsimp [pay, pairing, π]; simp_rw [← sum_mul,← mul_sum, q1, mul_one]; rfl
  have right (l : J → ℝ) : pay π (fun _ j => l j) = pay μ (fun _ j => l j) := by
    unfold pay pairing
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i j => μ i j * l j)]
    dsimp [π]; simp_rw [← sum_mul, p1, one_mul]; rfl
  dsimp only [dev, W]; rw [left, right]
  have expand (ν : I → J → ℝ) : pay ν W =
      pay ν A + pay ν B - pay ν (fun i _ => f i) - pay ν (fun _ j => g j) := by
    dsimp [pay, pairing, W]
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  change _ = pay μ W - pay π W; rw [expand, expand, left, right]; ring

/-- **Oscillation bound for a change of weights.** For two real weight functions `μ` and `π` of
equal total mass on finite outcomes, and a function `w` with values in $[l,h]$,
$|\mathrm{pay}\,\mu\,w-\mathrm{pay}\,\pi\,w|\le(h-l)\cdot\frac12\sum_{i,j}|\mu_{ij}-\pi_{ij}|$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, pp. 143–144, uses linear expected
gains. This general bound for two weight functions of equal total mass is proved here. -/
theorem allowance {I J : Type*} [Fintype I] [Fintype J] (μ π w : I → J → ℝ) (l h : ℝ)
    (mass : (∑ i, ∑ j, μ i j) = ∑ i, ∑ j, π i j) (box : ∀ i j, w i j ∈ Set.Icc l h) :
    |pay μ w - pay π w| ≤ (h - l) * ((∑ i, ∑ j,|μ i j - π i j|) / 2) := by
  let m := (h + l) / 2
  have adj (ν : I → J → ℝ) : (∑ i, ∑ j, ν i j * (w i j - m)) = pay ν w - (∑ i, ∑ j, ν i j) * m := by
    dsimp [pay, pairing]; simp_rw [mul_sub, sum_sub_distrib,← sum_mul]
  have id : pay μ w - pay π w = ∑ i, ∑ j, (μ i j - π i j) * (w i j - m) := by
    simp_rw [sub_mul, sum_sub_distrib]; rw [adj, adj, mass]; ring
  rw [id]; calc
    _ ≤ ∑ i, ∑ j,|(μ i j - π i j) * (w i j - m)| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ i, ∑ j,|μ i j - π i j| * ((h - l) / 2) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); apply abs_le.mpr
      dsimp [m]; constructor <;> linarith [(box i j).1, (box i j).2]
    _ = _ := by simp_rw [← sum_mul]; ring

/-- **A binary coordination example for the transfer bound.** Put equal probability $\mu$ on
the two agreements of a binary coordination game. One player's sole rewarding outcome is
first-first and the other's is second-second, each worth one. Under $\mu$, no fixed deviation
gains for either player. Under the uniform law $\pi$, switching permanently to the respective
favorite gains one quarter for each player. Half the $\ell^1$ distance between $\mu$ and $\pi$
(their total variation distance) is one half.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 7.2.1, p. 142, motivates coordination with
different favorite agreements. This binary equality construction is proved here. -/
theorem coordination_example : let μ := fun i j : Bool => if i=j then (1 / 2 : ℝ) else 0
    let π := fun _ _ : Bool => (1 / 4 : ℝ); let A := fun i j : Bool => if i && j then (1 : ℝ) else 0
    let B := fun i j : Bool => if !i && !j then (1 : ℝ) else 0
    (∀ i, pay μ (fun _ j => A i j) ≤ pay μ A) ∧ (∀ j, pay μ (fun i _ => B i j) ≤ pay μ B) ∧
      pay π (fun _ j => A true j) - pay π A = 1 / 4 ∧
      pay π (fun i _ => B i false) - pay π B = 1 / 4 ∧
      (∑ i, ∑ j,|μ i j - π i j|) / 2 = 1 / 2 := by
  intro μ π A B; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num [pay, pairing, μ, A]
  · intro j; cases j <;> norm_num [pay, pairing, μ, B]
  all_goals norm_num [pay, pairing, μ, π, A, B]

end MathlibExt.GameTheory.CoarseProductWelfare
