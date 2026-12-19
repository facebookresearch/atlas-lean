/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.LambekCalculusWithBuszkowskiRules

namespace MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesTest

open MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted

-- An identity sequent is derivable in the full calculus, for any set of rules.
example (Rs : Finset BuszkowskiRule) :
    (lambekCalculusWithBuszkowskiRules Rs).val.1 [.prim 0] (.prim 0) :=
  ((lambekCalculusWithBuszkowskiRules Rs).property.1 _ _).mpr (.ax _)

-- A `B₁` rule `(p₀, p₁ ⇒ p₂)` combines two identity sequents, inside the right-division
-- fragment.
example :
    (lambekCalculusWithBuszkowskiRules {BuszkowskiRule.b1 0 1 2}).val.2
      [.prim 0, .prim 1] (.prim 2) :=
  ((lambekCalculusWithBuszkowskiRules {BuszkowskiRule.b1 0 1 2}).property.2 _ _).mpr
    ⟨trivial, by simp [OverOnly],
      Derivation.b1 (Γ₁ := [.prim 0]) (Γ₂ := [.prim 1]) (Finset.mem_singleton_self _)
        (.ax _) (.ax _)⟩

end MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesTest
