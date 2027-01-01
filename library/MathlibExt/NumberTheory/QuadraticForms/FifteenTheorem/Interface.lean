/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Defs

/-!
# The fifteen theorem: interfaces between the parts of the proof

`TernaryFacts` bundles the representation theorems for the eleven ternary forms that the
certificates of the four-dimensional escalators use, and `Univ4Statement` states what the
escalation argument needs from those escalators: each represents every positive integer, except
the one integer recorded for it in `exceptional4`.

## Main definitions

* `TernaryFacts`: the representation theorems for eleven ternary forms, proved in
  `ElementaryTernary` (`reps_111`, `reps_112`, `reps_122`, `reps_124`) and `OddTernary`.
* `Univ4Statement`: the universality of the four-dimensional escalators, up to `exceptional4`.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
* L. E. Dickson, *Modern Elementary Theory of Numbers*, University of Chicago Press, 1939.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Representation theorems for eleven ternary forms: each represents every positive integer
outside its exceptional set `InExc p k bad`. -/
structure TernaryFacts : Prop where
  /-- `x² + y² + z²` represents every positive `n ≠ 4 ^ a * (8 b + 7)`. -/
  reps_111 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [7, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) n
  /-- `x² + y² + 2 z²` represents every positive `n ≠ 4 ^ a * (16 b + 14)`. -/
  reps_112 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [14] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 2]]) n
  /-- `x² + 2 y² + 2 z²` represents every positive `n ≠ 4 ^ a * (8 b + 7)`. -/
  reps_122 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [7, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 2]]) n
  /-- `x² + 2 y² + 4 z²` represents every positive `n ≠ 4 ^ a * (16 b + 14)`. -/
  reps_124 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [14] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 4]]) n
  /-- `x² + y² + 3 z²` represents every positive `n ≠ 9 ^ a * (9 b + 6)`. -/
  reps_113 : ∀ n : ℕ, 0 < n → ¬ InExc 3 2 [6] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 3]]) n
  /-- `x² + 2 y² + 3 z²` represents every positive `n ≠ 4 ^ a * (16 b + 10)`. -/
  reps_123 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [10] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 3]]) n
  /-- `x² + 2 y² + 5 z²` represents every positive `n ≠ 25 ^ a * (25 b ± 10)`. -/
  reps_125 : ∀ n : ℕ, 0 < n → ¬ InExc 5 2 [10, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 5]]) n
  /-- `x² + 2 y² + 6 z²` represents every positive `n ≠ 4 ^ a * (8 b + 5)`. -/
  reps_126 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [5, 13] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 6]]) n
  /-- `x² + 2 y² - 2 y z + 3 z²` represents every positive `n ≠ 25 ^ a * (25 b + 5)` and
  `n ≠ 25 ^ a * (25 b + 20)`. -/
  reps_1_23 : ∀ n : ℕ, 0 < n → ¬ InExc 5 2 [5, 20] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 3]]) n
  /-- `x² + 2 y² - 2 y z + 5 z²` represents every positive `n ≠ 4 ^ a * (8 b + 7)`. -/
  reps_1_25 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [7, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 5]]) n
  /-- `x² + 2 y² - 2 y z + 6 z²` represents every positive `n ≠ 4 ^ a * (8 b + 5)`. -/
  reps_1_26 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [5, 13] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 6]]) n

/-- Each four-dimensional escalator represents every positive integer other than the integer
`exceptional4` records for it, if any. -/
def Univ4Statement : Prop :=
  ∀ j < escalators4.length, ∀ m : ℕ, 0 < m → (∀ e ∈ exceptional4, e.1 = j → m ≠ e.2) →
    Represents (ofList 4 (escalators4.getD j [])) m

end MathlibExt.NumberTheory.FifteenTheorem
