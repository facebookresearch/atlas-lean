/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Hindsight regret in the distance game with uncertain locations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IntervalDistanceRegret

open Finset

/-- **Weighted absolute-distance cost.** A fixed location $x$ faces opponent locations $z_i$
with nonnegative weights $w_i$ on a finite index set. Its cost is the sum of $w_i|x-z_i|$;
weights need not have unit total. Regret subtracts the cost of a location chosen in hindsight
on the same profile, not on another realization of the locations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.24, p. 54, specifies the unit-interval
distance payoff. This finite weighted cost is defined here. -/
def cost {I : Type*} [Fintype I] (w z : I → ℝ) (x : ℝ) := ∑ i, w i*|x - z i|

private theorem increase (x y z t : ℝ) (ord : x ≤ y) (step : z ≤ t) :
    |x - z|-|y - z| ≤ |x - t|-|y - t| := by simp only [abs, max_def]; split_ifs <;> linarith

/-- **With nonnegative weights, only two location profiles are needed for worst regret.** Fix a
proposed location $x$ and any comparator location $y$, and let all weights be nonnegative. Each
opponent location is chosen in its own interval $[l_i,h_i]$, independently of the others. If $x≤y$,
the regret against $y$ is greatest when all opponents occupy their upper endpoints; if $y≤x$, it is
greatest when all occupy their lower endpoints. These are attained bounds under independent interval
uncertainty; they do not assume independent random observations. The unit interval is the basic game
domain, but the comparison applies on the entire line.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.24, p. 54, poses the distance game.
The two extremal profile comparisons are proved here. -/
theorem directional {I : Type*} [Fintype I] (w l h z : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (box : ∀ i, z i ∈ Set.Icc (l i) (h i)) (x y : ℝ) :
    (x ≤ y → cost w z x - cost w z y ≤ cost w h x - cost w h y) ∧
      (y ≤ x → cost w z x - cost w z y ≤ cost w l x - cost w l y) := by
  dsimp [cost]; simp only [← sum_sub_distrib,← mul_sub]; constructor
  · intro xy; apply sum_le_sum; intro i _; exact mul_le_mul_of_nonneg_left
      (increase x y (z i) (h i) xy (box i).2) (nn i)
  · intro yx; apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (nn i)
    linarith [increase y x (l i) (z i) yx (box i).1]

/-- **Exact regret relative to an optimized hindsight response.** Suppose all location
intervals are nonempty, with nonnegative weights. Let $m_l,m_h$ be best locations in an
allowed set $G$ for the all-lower and all-upper profiles respectively. The greatest possible
regret at $x$ against any candidate in $G$ is the larger of the regrets against $m_l$ on
the lower profile and $m_h$ on the upper profile. This holds for nonconvex $G$, any ties
between optimizers, and even $x$ outside $G$. The extremal joint choice of true locations
and comparator is attained.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.24, p. 54, asks for the value under
absolute distance. The interval-uncertainty hindsight regret identity is proved here. -/
theorem robust {I : Type*} [Fintype I] (w l h : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (ord : ∀ i, l i ≤ h i) (G : Set ℝ) (x a b : ℝ) (amin : IsMinOn (cost w l) G a)
    (bmin : IsMinOn (cost w h) G b) (am : a ∈ G) (bm : b ∈ G) :
    IsGreatest {r : ℝ | ∃ z : I → ℝ, (∀ i, z i ∈ Set.Icc (l i) (h i)) ∧
      ∃ y ∈ G, r=cost w z x - cost w z y}
      (max (cost w l x - cost w l a) (cost w h x - cost w h b)) := by
  constructor
  · rcases le_total (cost w l x - cost w l a) (cost w h x - cost w h b) with e|e
    · exact ⟨h, fun i => ⟨ord i, le_rfl⟩, b, bm, max_eq_right e⟩
    · exact ⟨l, fun i => ⟨le_rfl, ord i⟩, a, am, max_eq_left e⟩
  · rintro _ ⟨z, good, y, hy, rfl⟩; have D := directional w l h z nn good x y
    rcases le_total x y with e|e
    · exact ((D.1 e).trans (sub_le_sub_left (bmin hy) _)).trans (le_max_right ..)
    · exact ((D.2 e).trans (sub_le_sub_left (amin hy) _)).trans (le_max_left ..)

/-- **Single uncertain location.** If the sole unit-weight opponent location lies anywhere between
$l$ and $h$, the best unrestricted hindsight response has zero cost. The minimax decision on the
real line is uniquely the midpoint; its worst regret is half the interval width. The worst-case
regret of a proposed location $x$ is exactly that price plus its distance from the midpoint; its
regret at a realized opponent location can be smaller.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.24, p. 54, specifies the distance
payoff. This robust location formula is proved here. -/
theorem single (l h x : ℝ) (ord : l ≤ h) : let m := (l + h) / 2
    max |x - l| |x - h| = (h - l) / 2+|x - m| ∧ (max |x - l| |x - h| = (h - l) / 2 ↔ x=m) := by
  intro m; dsimp [m]; simp only [abs, max_def]; split_ifs <;> constructor <;>
    first | constructor <;> intro z <;> linarith | linarith

end MathlibExt.GameTheory.IntervalDistanceRegret
