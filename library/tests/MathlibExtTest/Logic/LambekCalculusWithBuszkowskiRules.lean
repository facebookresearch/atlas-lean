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

-- A B₂ rule can give an empty antecedent, even when the cut feeds the first premise of B₁.
example (Rs : Finset BuszkowskiRule) (h₁ : .b1 0 2 3 ∈ Rs) (h₂ : .b2 1 1 0 ∈ Rs) :
    (lambekCalculusWithBuszkowskiRules Rs).val.1 [.prim 2] (.prim 3) :=
  Derivation.cut (Ξ := []) (Δ₁ := []) (Δ₂ := [.prim 2])
    (.b2 h₂ (.ax _)) (.b1 (Γ₁ := [.prim 0]) (Γ₂ := [.prim 2]) h₁ (.ax _) (.ax _))

-- A principal cut with a nonempty argument context on the left of the division.
example (Rs : Finset BuszkowskiRule) (A : Formula) : Derivation Rs true [A] A :=
  Derivation.cut (Ξ := []) (Δ₁ := [A]) (Δ₂ := []) (A := .under A A)
    (.rightUnder rfl (.ax _)) (.leftUnder (Δ₁ := []) (Δ₂ := []) (Γ := [A]) rfl (.ax _) (.ax _))

-- Both neighbouring divisions stay in place around the substituted list.
example {Rs : Finset BuszkowskiRule} {Ξ : List Formula} {A B C : Formula}
    (d : Derivation Rs true Ξ A) :
    Derivation Rs true ([.over B A] ++ Ξ ++ [.under B C]) C :=
  d.cut (Δ₁ := [.over B A]) (Δ₂ := [.under B C])
    (.leftOver (Δ₁ := []) (Γ := [A]) (Δ₂ := [.under B C]) (.ax _)
      (.leftUnder (Δ₁ := []) (Γ := [B]) (Δ₂ := []) rfl (.ax _) (.ax _)))

end MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesTest
