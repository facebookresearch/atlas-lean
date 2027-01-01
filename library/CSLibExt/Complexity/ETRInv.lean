/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# The problem ETR-INV

An instance of ETR-INV has real variables `x₀, …, xₙ₋₁` and finitely many equations. Each
equation sets a variable equal to one, sets a variable equal to the sum of two variables, or
makes the product of two variables equal to one; the variables in an equation need not be
distinct. The solutions of an instance are the points of `[1/2, 2]ⁿ` satisfying every equation,
and ETR-INV is the decision problem whose yes-instances are the instances with a solution.
Variables are indexed by `Fin n` and the equations are given as a list.

## Main definitions

* `Cslib.Complexity.ETRInv.Equation`: an equation of one of the three forms.
* `Cslib.Complexity.ETRInv.Instance`: an instance of ETR-INV.
* `Cslib.Complexity.ETRInv.Instance.solutions`: the solution set `S_Φ ⊆ [1/2, 2]ⁿ`.
* `Cslib.Complexity.ETRInv.etrInv`: the set of yes-instances of ETR-INV.

## References

* [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
  (Definition 5, §3, p. 11)][abrahamsen2018artgallery]; the refereed versions in STOC 2018 and
  Journal of the ACM 69(1) (2022) (not read; unverified).
-/

public section

namespace Cslib.Complexity.ETRInv

/-- **Equations of ETR-INV.** An equation over the variables `x₀, …, xₙ₋₁`: a variable equals one
(`eqOne`), a variable is the sum of two variables (`add`), or two variables have product one
(`inv`). The variables in an equation need not be distinct.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(Definition 5, §3, p. 11)][abrahamsen2018artgallery]. -/
inductive Equation (n : ℕ) where
  /-- The equation `x = 1`. -/
  | eqOne (x : Fin n)
  /-- The equation `x + y = z`. -/
  | add (x y z : Fin n)
  /-- The equation `x · y = 1`. -/
  | inv (x y : Fin n)
  deriving DecidableEq

namespace Equation

/-- **Satisfaction of an equation.** A point `v : Fin n → ℝ` satisfies `x = 1` when `v x = 1`,
`x + y = z` when `v x + v y = v z`, and `x · y = 1` when `v x * v y = 1`. -/
def Holds {n : ℕ} (v : Fin n → ℝ) : Equation n → Prop
  | eqOne x => v x = 1
  | add x y z => v x + v y = v z
  | inv x y => v x * v y = 1

/-- **Satisfying `x = 1`.** A point `v` satisfies the equation `x = 1` exactly when `v x = 1`. -/
@[simp]
theorem holds_eqOne {n : ℕ} (v : Fin n → ℝ) (x : Fin n) : (eqOne x).Holds v ↔ v x = 1 := by
  simp [Holds]

/-- **Satisfying `x + y = z`.** A point `v` satisfies the equation `x + y = z` exactly when
`v x + v y = v z`. -/
@[simp]
theorem holds_add {n : ℕ} (v : Fin n → ℝ) (x y z : Fin n) :
    (add x y z).Holds v ↔ v x + v y = v z := by
  simp [Holds]

/-- **Satisfying `x · y = 1`.** A point `v` satisfies the equation `x · y = 1` exactly when
`v x * v y = 1`. -/
@[simp]
theorem holds_inv {n : ℕ} (v : Fin n → ℝ) (x y : Fin n) : (inv x y).Holds v ↔ v x * v y = 1 := by
  simp [Holds]

end Equation

/-- **Instances of ETR-INV.** An instance has `n` real variables, indexed by `Fin n`, and a finite
list of equations over them.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(Definition 5, §3, p. 11)][abrahamsen2018artgallery]. -/
structure Instance where
  /-- The number of variables. -/
  n : ℕ
  /-- The equations. -/
  equations : List (Equation n)

namespace Instance

/-- **Solutions of an instance.** The set `S_Φ` of points of `[1/2, 2]ⁿ`, each coordinate in the
closed interval from `1/2` to `2`, that satisfy every equation of `Φ`.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(Definition 5, §3, p. 11)][abrahamsen2018artgallery]. -/
def solutions (Φ : Instance) : Set (Fin Φ.n → ℝ) :=
  {v | (∀ i, v i ∈ Set.Icc (1 / 2 : ℝ) 2) ∧ ∀ e ∈ Φ.equations, e.Holds v}

/-- **Membership in the solution set.** A point solves `Φ` exactly when its coordinates lie in
`[1/2, 2]` and it satisfies every equation of `Φ`. -/
theorem mem_solutions_iff (Φ : Instance) (v : Fin Φ.n → ℝ) :
    v ∈ Φ.solutions ↔ (∀ i, v i ∈ Set.Icc (1 / 2 : ℝ) 2) ∧ ∀ e ∈ Φ.equations, e.Holds v :=
  Iff.rfl

end Instance

/-- **ETR-INV.** The decision problem ETR-INV, as its set of yes-instances: the instances with at
least one solution.

Source: [M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*
(Definition 5, §3, p. 11)][abrahamsen2018artgallery]. -/
def etrInv : Set Instance :=
  {Φ | Φ.solutions.Nonempty}

/-- **Yes-instances of ETR-INV.** An instance is a yes-instance exactly when it has a solution. -/
theorem mem_etrInv_iff (Φ : Instance) : Φ ∈ etrInv ↔ Φ.solutions.Nonempty :=
  Iff.rfl

end Cslib.Complexity.ETRInv
