/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Specialist incentives when package-auction prices are moved into the core -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NearestCoreLocalBids

/-- **Specialist utility at nearest-core prices.** One fixed package offer $g$, equal to
the package bidder's value, competes
with specialists bidding $x,y$ for different items. The specialists win together if
$x+y≥g$, including ties. Otherwise they pay nothing and get no items. On a joint win,
specialist one pays $(g+x-y)/2$. Its realized utility is its value $a$ less that price;
the other specialist uses the same function with the bids reversed. Assume no bids above
values and neither specialist values its item above $g$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, pp. 292–293, describes a
package bidder and specialists. The two-specialist nearest-core price is taken as given. -/
def payoff (g a x y : ℝ) := if g ≤ x + y then a - (g + x - y) / 2 else 0

/-- **Nearest-core prices admit both efficient and losing specialist equilibria.** Let
$g$ equal the package bidder's value, with $0≤a,b≤g$ and $g<a+b$. Take the price formula
as given. A specialist with value
strictly above the remaining package threshold has the single best report $g-y$;
otherwise every legal report is optimal. The winning pure equilibria are exactly the
bids summing to $g$. The losing equilibria satisfy $a+y≤g$ and $b+x≤g$; in particular
zero bids can lose despite efficient specialist supply. At truthful bids each specialist
can gain exactly $(a+b-g)/2$ by unilateral optimal shading. The package bidder is fixed,
not a third strategic player in the equilibrium claim.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, pp. 292–293, studies package
and local bids under VCG. The price formula is assumed; bidding incentives are derived here. -/
theorem bidding (g a b : ℝ) (va : a ∈ Set.Icc 0 g) (vb : b ∈ Set.Icc 0 g) (sur : g < a + b) :
    let best := fun A x y : ℝ => ∀ z ∈ Set.Icc 0 A, payoff g A z y ≤ payoff g A x y
    let nash := fun x y => best a x y ∧ best b y x
    (∀ x ∈ Set.Icc 0 a,∀ y ∈ Set.Icc 0 b, nash x y ↔ x + y=g ∨ (a + y ≤ g ∧ b + x ≤ g)) ∧
      nash 0 0 ∧ (∃ x ∈ Set.Icc 0 a,∃ y ∈ Set.Icc 0 b, nash x y ∧ x + y=g) ∧
      (∀ A ∈ Set.Icc 0 g,∀ y ∈ Set.Icc 0 g,∀ x ∈ Set.Icc 0 A,
        best A x y ↔ A + y ≤ g ∨ x=g - y) ∧
      payoff g a (g - b) b - payoff g a a b=(a + b - g) / 2 ∧
      payoff g b (g - a) a - payoff g b b a=(a + b - g) / 2 := by
  intro best nash
  have response A (hA : A ∈ Set.Icc 0 g) y (hy : y ∈ Set.Icc 0 g) x (hx : x ∈ Set.Icc 0 A) :
      best A x y ↔ A + y ≤ g ∨ x=g - y := by
    rcases le_or_gt (A + y) g with low|high
    · have all z (hz : z ∈ Set.Icc 0 A) : payoff g A z y=0 := by
        dsimp [payoff]; split_ifs <;> linarith [hz.2]
      exact ⟨fun _ => Or.inl low, fun _ z hz => by rw [all z hz, all x hx]⟩
    · have legal : g - y ∈ Set.Icc 0 A := ⟨sub_nonneg.mpr hy.2, by linarith⟩
      have p : payoff g A (g - y) y=A + y - g := by simp [payoff]; ring
      constructor
      · intro h; have t := h _ legal; rw [p] at t; dsimp [payoff] at t
        split_ifs at t with hit <;> exact Or.inr (by linarith)
      · rintro (low|rfl)
        · exact (high.not_ge low).elim
        · intro z hz; rw [p]; dsimp [payoff]; split_ifs <;> linarith
  have eqv x (hx : x ∈ Set.Icc 0 a) y (hy : y ∈ Set.Icc 0 b) :
      nash x y ↔ x + y=g ∨ (a + y ≤ g ∧ b + x ≤ g) := by
    dsimp only [nash]; rw [response _ va _ ⟨hy.1, hy.2.trans vb.2⟩ _ hx,
      response _ vb _ ⟨hx.1, hx.2.trans va.2⟩ _ hy]; grind
  have gain A Y (hi : g < A + Y) : payoff g A (g - Y) Y - payoff g A A Y=(A + Y - g) / 2 := by
    dsimp [payoff]; rw [ite_eq_left (by linarith), ite_eq_left hi.le]; ring
  refine ⟨eqv, (eqv 0 ⟨le_rfl, va.1⟩ 0 ⟨le_rfl, vb.1⟩).2 (Or.inr
    ⟨by linarith [va.2], by linarith [vb.2]⟩),
    ?_, response, gain _ _ sur, by rw [gain _ _ (by linarith : g < b + a)]; ring⟩
  · have y : g - a ∈ Set.Icc 0 b := ⟨sub_nonneg.mpr va.2, by linarith⟩
    exact ⟨a,⟨va.1, le_rfl⟩, g - a, y, (eqv _ ⟨va.1, le_rfl⟩ _ y).2 (Or.inl (by ring)), by ring⟩

end MathlibExt.GameTheory.NearestCoreLocalBids
