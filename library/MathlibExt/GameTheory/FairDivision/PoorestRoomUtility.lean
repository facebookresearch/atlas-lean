/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Maximin rent for a fixed two-room assignment -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PoorestRoomUtility

/-- **Feasible first-room price.** Two tenants receive rooms one and two respectively. Their
room values are $(a,b)$ and $(c,d)$ in that order. At total rent $R$, charging $x$ for room
one leaves price $R-x$ for room two. Prices and assigned net utilities must be nonnegative,
and neither tenant may prefer the other room at its price. Indifference is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, and §17.3, pp. 304–305,
use demand at posted prices and fixed total rent. This two-room notation is defined here. -/
def Fair (a b c d R x : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ R - x ∧ 0 ≤ a - x ∧ 0 ≤ d - (R - x) ∧ b - (R - x) ≤ a - x ∧ c - x ≤ d - (R - x)

/-- **Exact feasibility interval.** For a fixed two-room assignment with real values and total
rent, the admissible first-room prices form a closed interval. Its lower endpoint is the
largest of zero, $R-d$, and $(c-d+R)/2$; the upper is the smallest of $R$, $a$, and
$(a-b+R)/2$. In particular there is no feasible split when the endpoints are reversed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, discusses possible rent totals.
The explicit price interval at a given total for this assignment is derived here. -/
theorem interval (a b c d R x : ℝ) : Fair a b c d R x ↔
    x ∈ Set.Icc (max 0 (max (R - d) ((c - d + R) / 2))) (min R (min a ((a - b + R) / 2))) := by
  change _ ↔ _ ≤ x ∧ x ≤ _
  simp only [Fair, max_le_iff, le_min_iff]; constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨h1, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Unique split maximizing the poorer tenant's utility.** For a nonempty interval of fair
prices $[L,U]$, the unconstrained equal-utility price is $s=(a-d+R)/2$. Clipping $s$ to
$[L,U]$ gives the unique price maximizing the lower assigned utility. The maximum is half
the available net surplus minus the distance from $s$ to the interval. This also covers a
singleton feasible interval and cases in which the tenants cannot have equal utility.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, asks for envy-free rent division.
The maximin choice at a fixed assignment and its exact value are proved here. -/
theorem best_split (a b c d R : ℝ) : let L := max 0 (max (R - d) ((c - d + R) / 2))
    let U := min R (min a ((a - b + R) / 2)); let s := (a - d + R) / 2; let p := max L (min s U)
    let f := fun x : ℝ => min (a - x) (d - R + x)
    L ≤ U → Fair a b c d R p ∧ f p = (a + d - R) / 2-|p - s| ∧
      ∀ x, Fair a b c d R x → f x ≤ f p ∧ (f x=f p ↔ x=p) := by
  intro L U s p f ok
  have eq (x : ℝ) : f x = (a + d - R) / 2-|x - s| := by
    dsimp [f, s]; simp only [abs, max_def, min_def]; split_ifs <;> linarith
  have pr : p ∈ Set.Icc L U := ⟨le_max_left .., max_le ok (min_le_right ..)⟩
  refine ⟨(interval ..).2 pr, eq p, ?_⟩; intro x hx; obtain ⟨xl, xu⟩ := (interval ..).1 hx
  change L ≤ x at xl; change x ≤ U at xu
  have dist : |p - s| ≤ |x - s| ∧ (|x - s|=|p - s| ↔ x=p) := by
    dsimp only [p]; simp only [abs, max_def, min_def]; split_ifs <;> grind
  rw [eq x, eq p]; constructor
  · linarith [dist.1]
  · constructor
    · intro tie; apply dist.2.1; linarith
    · rintro rfl; rfl

end MathlibExt.GameTheory.PoorestRoomUtility
