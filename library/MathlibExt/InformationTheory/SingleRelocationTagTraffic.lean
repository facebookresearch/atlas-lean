/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Tagged movement under a single relocation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate-indexed words, pp. 132–134. Vadhan defines words and coordinate disagreement. The
relocation model and identification of its measurable move weights are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleRelocationTagTraffic
open Finset

/-- **Destination of one tag after removing a symbol and reinserting it.**
The moved symbol goes from $a$ to $b$. Intervening symbols shift by one site toward the
vacated position. All indices are zero-based; for finite words use indices below the length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate-indexed words, pp. 132–134. Vadhan works with words at indexed positions. The
single-relocation channel is defined here. -/
def site (a b i : ℕ) := if i=a then b else if a < i ∧ i ≤ b then i-1 else
  if b ≤ i ∧ i < a then i+1 else i

/-- **Single-tag traffic identifies all long relocations, but not adjacent direction.**
In a length-$n$ word use distinct tags. The long-move table gives masses at ordered pairs
separated by at least two. Keep the rightward and leftward descriptions of each adjacent
swap separate. For two such laws, agreement of off-diagonal tag motions is equivalent to
agreement of all long masses and of the sum of the two descriptions at each link. A known
total leaves the remaining probability for doing nothing. No joint tag readings are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate-indexed words, pp. 132–134. Vadhan uses indexed codewords. The relocation
observation and its exact direction ambiguity are proved here. -/
theorem identify (n : ℕ) (u v : ℕ → ℕ → ℝ) (r l R L : ℕ → ℝ) :
    let far := fun i j : ℕ ↦ i+1 < j ∨ j+1 < i
    let long := fun (w : ℕ → ℕ → ℝ) i j ↦ ∑ a ∈ range n,∑ b ∈ range n,
      if far a b ∧ site a b i=j then w a b else 0
    let obs := fun w (s t : ℕ → ℝ) i j ↦ long w i j+
      (if j=i+1 then s i+t i else if i=j+1 then s j+t j else 0)
    (∀ a i,site a (a+1) i=site (a+1) a i) ∧
      (∀ w s t i j,i < n → j < n → far i j → obs w s t i j=w i j) ∧
      ((∀ i j,i < n → j < n → i≠j → obs u r l i j=obs v R L i j) ↔
        (∀ i j,i < n → j < n → far i j → u i j=v i j) ∧ ∀ i,i+1 < n → r i+l i=R i+L i) := by
  classical
  intro far long obs
  have one w s t i j (hi : i < n) (hj : j < n) (f : far i j) : obs w s t i j=w i j := by
    have single a b : (far a b ∧ site a b i=j) ↔ a=i ∧ b=j := by
      dsimp [site,far] at *; split_ifs <;> omega
    dsimp [obs,long]; simp only [single]; simp [ite_and,hi,hj,show j≠i+1 by dsimp [far] at f; omega,
      show i≠j+1 by dsimp [far] at f; omega]
  have eqLong (same : ∀ a b,a < n → b < n → far a b → u a b=v a b) i j : long u i j=long v i j := by
    apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
    by_cases f : far a b
    · rw [same a b (mem_range.mp ha) (mem_range.mp hb) f]
    · simp [f]
  refine ⟨?_,one,⟨?_,?_⟩⟩
  · intro a i; dsimp [site]; split_ifs <;> omega
  · intro eq; have h i j (hi : i < n) (hj : j < n) (f : far i j) : u i j=v i j := by
      have d := eq i j hi hj (by dsimp [far] at f; omega)
      simpa only [one _ _ _ i j hi hj f] using d
    refine ⟨h,?_⟩; intro i cap; have d := eq i (i+1) (by omega) cap (by omega)
    dsimp only [obs] at d; rw [eqLong h] at d; simpa using d
  · rintro ⟨same,link⟩ i j hi hj _; dsimp only [obs]; rw [eqLong same]; split_ifs <;> grind

end MathlibExt.InformationTheory.SingleRelocationTagTraffic
