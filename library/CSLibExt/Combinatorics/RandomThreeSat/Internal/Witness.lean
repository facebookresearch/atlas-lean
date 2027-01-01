/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Sound

/-!
# A piecewise polynomial path satisfying the three interval tests
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

/-- The clocks are admissible and the three projective inequalities hold for all `z ≥ 0`. -/
def Good (s : Slab) : Prop :=
  s.b < s.a ∧ s.a ≤ clock ∧ s.y < s.w ∧ s.w < s.b ∧ clock ≤ 4 * s.b ∧
  ∀ z : ℝ, 0 ≤ z →
    let c := conditions s 1 z
    c.reserve.lhs ≤ c.reserve.rhs ∧ c.positive.lhs ≤ c.positive.rhs ∧
      c.negative.lhs ≤ c.negative.rhs

/-- The endpoint satisfies the terminal inequality. -/
def Final (s : Slab) : Prop :=
  let c := conditions s (0 : ℝ) 1
  c.terminal.lhs ≤ c.terminal.rhs

/-- A finite sequence of compatible good slabs ending at a verified endpoint. -/
inductive Path : Slab → Prop where
  /-- Finish the chain at a good slab with a subcritical endpoint. -/
  | last {s : Slab} : Good s → Final s → Path s
  /-- Prepend a good slab with a compatible right endpoint. -/
  | step {s : Slab} (t : Slab) : Good s → checkJoin s t = true → Path t → Path s

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
