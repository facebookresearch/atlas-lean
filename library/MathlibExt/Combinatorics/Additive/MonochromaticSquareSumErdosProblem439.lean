/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Nat.Defs
import MathlibExt.Combinatorics.Additive.PowerSums.MonochromaticPowerSum

/-!
# Monochromatic pairs with square sum (Erdős Problem 439)

The square case of `monochromaticPowerSum_holds`.
-/

namespace MathlibExt.Combinatorics.MonochromaticSquareSumErdosProblem439Wanted

@[expose] public section

/-- **Erdős Problem 439 for squares.** The statement that for every colouring of the positive
integers with finitely many colours there are distinct positive integers $x$ and $y$ of the same
colour such that $x + y$ is a perfect square. -/
def monochromaticSquareSum : Prop :=
  ∀ r : ℕ, ∀ c : ℕ → Fin r, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ IsSquare (x + y)

/--
**Erdős Problem 439 for squares is true.** For every colouring of the positive integers with
finitely many colours there are distinct positive integers $x$ and $y$ of the same colour such
that $x + y$ is a perfect square.

This is the case $f(z) = z^2$ of a theorem of Khalfalah and Szemerédi on monochromatic
solutions of $x + y = f(z)$; Erdős, Sárközy and Sós had proved the cases of $2$ and $3$ colours.

Source: T. F. Bloom, Erdős Problems, Problem #439,
https://www.erdosproblems.com/439 (status PROVED); resolution: A. Khalfalah and E. Szemerédi, On the
number of monochromatic solutions of x + y = z², Combin. Probab. Comput. (2006), 213-227, main
theorem (a conjecture of Erdős, Roth, Sárközy and Sós): for every nonconstant f ∈ ℤ[z] with 2 ∣ f(z)
for some z ∈ ℤ, every finite colouring of the integers has x ≠ y of the same colour with x + y =
f(z) (abstract; erdosproblems.com/439), https://doi.org/10.1017/S0963548305007169.
-/
public theorem monochromaticSquareSum_holds : monochromaticSquareSum := by
  intro r c
  obtain ⟨x, y, hx, hy, hne, hc, z, hz⟩ := monochromaticPowerSum_holds 2 (Nat.le_refl 2) r c
  exact ⟨x, y, hx, hy, hne, hc, z, hz.trans (Nat.pow_two z)⟩

end

end MathlibExt.Combinatorics.MonochromaticSquareSumErdosProblem439Wanted
