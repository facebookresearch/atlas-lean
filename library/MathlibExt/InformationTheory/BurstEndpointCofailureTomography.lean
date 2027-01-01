/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Endpoint inventories for a single corruption interval

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures the fraction of disagreeing coordinates. The
single-interval model and identification from joint failures are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BurstEndpointCofailureTomography
open Finset

/-- **Joint failure count for two cuts through a single corrupted interval.** Index
an interval by its numbers of intact positions at the left and right ends of the word.
A corrupt site $i$ positions from the left boundary (one-based) and a second site $j$
from the right boundary both lie in the interval exactly when the left and right intact
lengths are less than $i,j$, respectively, provided the two sites are in order. Zero
cuts give zero. Entries may be signed for comparing two inventories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance by coordinate disagreements. This
paired reading for one interval is defined here. -/
def joint (w : ℕ → ℕ → ℤ) (i j : ℕ) := ∑ a ∈ range i, ∑ b ∈ range j, w a b

/-- **A triangular cofailure table identifies an exact triangle of burst endpoints.**
Together, all readings at left and right cutoffs $i,j$ with $i+j\le D+1$ identify
exactly the inventory entries whose intact lengths sum to less than $D$. Each such entry has an
explicit formula from four readings; the result holds for any two integer inventories.
For a word of length $D$, the full table includes equal-site readings. At length $D+1$
the same cutoffs correspond to distinct sites and leave precisely the singleton bursts
unseen among nonempty intervals. No stationarity of either endpoint is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures disagreement of two words coordinatewise. The
endpoint recovery and the ambiguity when equal-site observations are omitted are proved here. -/
theorem recover (D : ℕ) (u v : ℕ → ℕ → ℤ) :
    (∀ a b, u a b=joint u (a+1) (b+1)-joint u a (b+1)-joint u (a+1) b+joint u a b) ∧
    ((∀ i j, i+j≤D+1 → joint u i j=joint v i j) ↔ ∀ a b, a+b<D → u a b=v a b) := by
  have diff (w : ℕ → ℕ → ℤ) a b :
      w a b=joint w (a+1) (b+1)-joint w a (b+1)-joint w (a+1) b+joint w a b := by
    simp only [joint,sum_range_succ]; abel
  refine ⟨diff u,?_⟩; constructor
  · intro fit a b h; rw [diff u a b,diff v a b,fit (a+1) (b+1) (by omega),
      fit a (b+1) (by omega),fit (a+1) b (by omega),fit a b (by omega)]
  · intro eq i j h; apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
    exact eq a b (by have := mem_range.mp ha; have := mem_range.mp hb; omega)

end MathlibExt.InformationTheory.BurstEndpointCofailureTomography
