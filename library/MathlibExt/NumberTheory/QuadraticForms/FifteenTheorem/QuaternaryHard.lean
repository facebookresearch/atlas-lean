/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator052
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator065
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator066
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator071
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator072
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator074
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator075
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Escalator119

/-!
# The fifteen theorem: universality of the eight hard quaternary escalators

The eight four-dimensional escalators listed in `hard4` are universal, but none of them is covered
by a single regular ternary sublattice and its orthogonal complement. Each is treated in its own
file:

* escalators 52 and 119 by a regular ternary sublattice, the vectors with last coordinate `w = 0`.
  With the line orthogonal to it, it spans a sublattice of index `2`; the vectors with `w = 1` lie
  in the other coset, and on them a sum of three squares, resp. `x² + y² + 2 z²`, with a parity
  condition appears;
* escalators 65, 66, 71, 72 and 74 by the index-seven coset of `x² + 2 y² + 2 y z + 4 z²`
  (`QuaternaryHard.reps_of_sevenCoset`), with Kaplansky's theorem `QuaternaryHard.reps_formF`
  on that form, and with a regular ternary sublattice for the residue classes `7` and `10` modulo
  `12` of escalator 65 and for the class `10` modulo `12` of escalator 72;
* escalator 75, which is `x² + 2 y² + 2 y z + 4 z²` orthogonally summed with `⟨7⟩`, by Kaplansky's
  theorem directly.

Beyond `TernaryFacts`, the proof uses `HardFacts`: the two genus theorems for the genera
`{x² + 2 y² + 2 y z + 4 z², x² + y² + 7 z²}` and `{x² + y² + 14 z², x² + 2 y² + 7 z²}`.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
* I. Kaplansky, *The first nontrivial genus of positive definite ternary forms*, Math. Comp. 64
  (1995), 341–345.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open QuaternaryHard

/-- The eight hard four-dimensional escalators represent every positive integer. -/
theorem univ4_hard (T : TernaryFacts) (X : HardFacts) : ∀ j < escalators4.length, j ∈ hard4 →
    ∀ m : ℕ, 0 < m → Represents (ofList 4 (escalators4.getD j [])) m := by
  intro j _ hj m hm
  simp only [hard4, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reps_escalator4_052 T hm
  · exact reps_escalator4_065 T X hm
  · exact reps_escalator4_066 X hm
  · exact reps_escalator4_071 X hm
  · exact reps_escalator4_072 T X hm
  · exact reps_escalator4_074 X hm
  · exact reps_escalator4_075 X hm
  · exact reps_escalator4_119 T hm

end MathlibExt.NumberTheory.FifteenTheorem
