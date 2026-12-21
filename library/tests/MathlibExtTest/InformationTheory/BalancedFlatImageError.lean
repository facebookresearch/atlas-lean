/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BalancedFlatImageError
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Endpoints and a strict without-replacement correction

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.12, p. 175, samples independent labels. The balanced
permutation tests here are not examples of that iid ensemble. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section
namespace BalancedFlatImageErrorTest
open MathlibExt.InformationTheory.BalancedFlatImageError MathlibExt.Probability.MarkovMixing Finset

/-- **Endpoint laws.** For a balanced coloring of a finite nonempty population, using the
entire population gives a uniform output for every permutation. One source point has expected
TV $1-1/M$, where $M$ is the nonzero output alphabet size.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.12, p. 175, fixes a flat support but does not fix bucket
sizes. The full-population endpoint here relies on fixed equal buckets. -/
theorem endpoints {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (color : X → Y) (x : X) (D : ℕ) (bal : ∀ y, #{w | color w = y} = D)
    (size : Fintype.card X = Fintype.card Y * D) :
    (∀ π, mass color univ π = fun _ ↦ (Fintype.card Y : ℝ)⁻¹) ∧
      avg (fun π ↦ tvDist (mass color {x} π) (fun _ ↦ (Fintype.card Y : ℝ)⁻¹)) =
        1 - (Fintype.card Y : ℝ)⁻¹ := by
  have : Nonempty X := ⟨x⟩
  have hd : D ≠ 0 := by rintro rfl; simp at size
  have hm : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro π; funext y; simp [mass, bal, size]; field_simp [hd]
  · rw [sparse color {x} (singleton_nonempty _) D bal
      (by rw [card_singleton]; exact Fintype.card_pos)]
    have hle := card_le_univ (univ.filter (color · = Classical.choice ‹Nonempty Y›))
    rw [bal] at hle; simp only [card_singleton, Nat.choose_one_right, Nat.cast_sub hle]
    rw [size, Nat.cast_mul]; field_simp [hd]

-- On four points in two buckets, a two-point flat source has mean TV 1/6, not the iid 1/4.
example : let f := fun z : Bool × Bool ↦ z.1
    let U : Finset (Bool × Bool) := {(false,false),(true,true)}
    avg (fun π ↦ tvDist (mass f U π) (fun _ ↦ 1/2)) = 1/6 ∧
      avg (fun π ↦ ∑ y, (mass f U π y - 1/2)^2) = 1/6 := by
  intro f U; have h y : #{z | f z = y} = 2 := by dsimp [f]; cases y <;> decide
  have hu : U.Nonempty := by dsimp [U]; decide
  have hh : U.card = 2 := by dsimp [U]; decide
  have a := sparse f U hu 2 h (by rw [hh]; decide)
  have b := squared f U hu 2 h (by decide)
  norm_num [hh, Nat.choose] at a b; exact ⟨a, by simpa using b⟩

end BalancedFlatImageErrorTest
