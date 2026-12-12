/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple

@[expose] public section

/-! # Ex-post Nash equilibrium

A private-value game has action spaces `X i`, type spaces `Θ i`, and utilities that depend on
an agent's own type and the action profile. As in `RevelationPrinciple`, write the utility as
`u i (θ i) (g x)`, where `g` maps action profiles to outcomes. For a game specified directly by
utilities on action profiles, take `g` to be the identity. An indirect mechanism may take
`O = A × (ι → ℝ)`, so the outcome records both an alternative and the payments. The strategy
of each agent maps its type to its action, not necessarily in the same space.

Ex-post Nash equilibrium requires a Nash equilibrium at every type profile. Dominant
strategies require best responses even to action profiles that cannot arise from the other
agents' strategies. No probability distribution on types is assumed.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", *Algorithmic Game
  Theory*, Cambridge University Press, 2007, §9.4, Definitions 9.21, 9.22 and 9.24, pp. 222–224.
-/

namespace MathlibExt.GameTheory.MechanismDesign

variable {ι : Type*} [DecidableEq ι] {Θ X : ι → Type*} {O : Type*}

/-- A strategy profile is an ex-post Nash equilibrium when its play is a pure Nash equilibrium
at every type profile. The cost is the negative of the agent's utility for its actual type. -/
def IsExPostNash (u : ∀ i, Θ i → O → ℝ) (g : (∀ i, X i) → O) (s : ∀ i, Θ i → X i) : Prop :=
  ∀ θ : ∀ i, Θ i,
    PotentialGame.IsPureNash (fun i x ↦ -u i (θ i) (g x)) (fun i ↦ s i (θ i))

/-- A strategy profile is an ex-post Nash equilibrium if and only if, at every type profile,
no agent gains by changing its action while the others play their strategies. The deviating
agent's utility is evaluated at its actual type before and after the deviation. -/
theorem isExPostNash_iff {u : ∀ i, Θ i → O → ℝ} {g : (∀ i, X i) → O} {s : ∀ i, Θ i → X i} :
    IsExPostNash u g s ↔ ∀ (θ : ∀ i, Θ i) (i : ι) (a : X i),
      u i (θ i) (g (Function.update (fun j ↦ s j (θ j)) i a)) ≤
        u i (θ i) (g (fun j ↦ s j (θ j))) := by
  simp only [IsExPostNash, PotentialGame.IsPureNash, neg_le_neg_iff]

/-- A dominant-strategy profile is an ex-post Nash equilibrium. -/
theorem IsDominantStrategyProfile.isExPostNash {u : ∀ i, Θ i → O → ℝ} {g : (∀ i, X i) → O}
    {s : ∀ i, Θ i → X i} (hs : IsDominantStrategyProfile u g s) : IsExPostNash u g s :=
  fun θ ↦ isPureNash_of_isDominantStrategyProfile hs θ

/-- In a direct mechanism, the truthful strategy profile is ex-post Nash exactly when the
mechanism is dominant-strategy incentive compatible. -/
theorem isExPostNash_truthful_iff {u : ∀ i, Θ i → O → ℝ} {g : (∀ i, Θ i) → O} :
    IsExPostNash u g (fun _ t ↦ t) ↔ IsDominantStrategyIncentiveCompatible u g := by
  rw [isExPostNash_iff, IsDominantStrategyIncentiveCompatible]
  constructor
  · intro h i θ a
    exact h θ i a
  · intro h θ i a
    exact h i θ a

end MathlibExt.GameTheory.MechanismDesign
