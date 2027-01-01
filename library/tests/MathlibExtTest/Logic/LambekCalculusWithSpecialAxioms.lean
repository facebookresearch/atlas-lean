/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.LambekCalculusWithSpecialAxioms

namespace MathlibExt.Logic.LambekCalculusWithSpecialAxiomsTest

open MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted
open MathlibExt.Logic.LambekCalculusWithSpecialAxioms

-- Every sequent derivable in the full calculus or in the fragment has a nonempty antecedent.
private theorem antecedent_ne_nil {𝒜 : Set BuszkowskiRule} {b : Bool} {Γ : List Formula}
    {A : Formula} (d : Derivable 𝒜 b Γ A) : Γ ≠ [] := by
  induction d with
  | ax => simp
  | overL => simp
  | overR h => exact h
  | underL => simp
  | underR _ h => exact h
  | red₁ _ _ _ ih₁ => simp [ih₁]
  | red₂ _ h => exact h

-- In the fragment, every type of a derivable sequent is built by right division alone.
private theorem overOnly_of_derivable_false {𝒜 : Set BuszkowskiRule} {Γ : List Formula} {A : Formula}
    (d : Derivable 𝒜 false Γ A) : OverOnly A ∧ ∀ B ∈ Γ, OverOnly B := by
  induction d with
  | ax A h => exact ⟨h rfl, by simpa using h rfl⟩
  | overL _ _ ih₁ ih₂ =>
    refine ⟨ih₂.1, fun B hB => ?_⟩
    simp only [List.mem_append, List.mem_cons] at hB
    rcases hB with (hB | rfl | hB) | hB
    · exact ih₂.2 _ (by simp [hB])
    · exact ⟨ih₂.2 _ (by simp), ih₁.1⟩
    · exact ih₁.2 _ hB
    · exact ih₂.2 _ (by simp [hB])
  | overR _ _ ih =>
    exact ⟨⟨ih.1, ih.2 _ (by simp)⟩, fun B hB => ih.2 _ (by simp [hB])⟩
  | underL h => exact absurd h (by decide)
  | underR h => exact absurd h (by decide)
  | red₁ _ _ _ ih₁ ih₂ =>
    refine ⟨trivial, fun B hB => ?_⟩
    rcases List.mem_append.mp hB with hB | hB
    · exact ih₁.2 _ hB
    · exact ih₂.2 _ hB
  | red₂ _ _ _ ih => exact ⟨trivial, fun B hB => ih.2 _ (by simp [hB])⟩

-- Lambek's restriction: unlike the calculus with empty antecedents, no sequent with an empty
-- antecedent is derivable, here `→ p₀ / p₀`.
example (𝒜 : Set BuszkowskiRule) : ¬ Derivable 𝒜 true [] (.over (.prim 0) (.prim 0)) :=
  fun d => antecedent_ne_nil d rfl

-- The axiom `p₀, p₁ → p₂` becomes derivable through `(red₁)`, inside the fragment.
example : Derivable {BuszkowskiRule.b1 0 1 2} false [.prim 0, .prim 1] (.prim 2) :=
  .red₁ (Γ₁ := [.prim 0]) (Γ₂ := [.prim 1]) rfl (.ax _ fun _ => trivial)
    (.ax _ fun _ => trivial)

-- The axiom `p₀ / p₁ → p₂` becomes derivable through `(red₂)`, inside the fragment.
example :
    Derivable {BuszkowskiRule.b2 0 1 2} false [.over (.prim 0) (.prim 1)] (.prim 2) :=
  .red₂ rfl (by simp)
    (.overL (Γ := [.prim 1]) (Δ₁ := []) (Δ₂ := []) (.ax _ fun _ => trivial)
      (.ax _ fun _ => trivial))

-- An axiom of the full calculus whose type uses left division is not an axiom of the fragment:
-- every sequent derivable in the fragment uses right division alone.
example (𝒜 : Set BuszkowskiRule) :
    Derivable 𝒜 true [.under (.prim 0) (.prim 0)] (.under (.prim 0) (.prim 0)) ∧
      ¬ Derivable 𝒜 false [.under (.prim 0) (.prim 0)] (.under (.prim 0) (.prim 0)) :=
  ⟨.ax _ fun h => absurd h (by decide), fun d => (overOnly_of_derivable_false d).1⟩

end MathlibExt.Logic.LambekCalculusWithSpecialAxiomsTest
