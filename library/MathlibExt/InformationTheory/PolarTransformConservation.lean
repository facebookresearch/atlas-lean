/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolarTransform

public section

namespace InformationTheory.PolarTransformWanted

open InformationTheory.PolarTransform

/-- For a binary-input discrete memoryless channel with a finite output alphabet, combining
two independent copies using independent uniform bits and `(u₁, u₂) ↦ (u₁ XOR u₂, u₂)`
gives synthetic channels satisfying `I(W⁻) + I(W⁺) = 2 I(W)` and `I(W⁻) ≤ I(W) ≤ I(W⁺)`.
The minus channel observes `(y₁, y₂)`; the plus channel also observes `u₁`. All capacities
are mutual information in bits under uniform input. Each `W b` is a normalized probability
law; the channel laws therefore already ensure that the output alphabet is nonempty.

Source: E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes
for symmetric binary-input memoryless channels*, IEEE Trans. Inform. Theory 55(7) (2009),
Section I-B and Proposition 5, equations (25) and (26), https://arxiv.org/abs/0807.3917v3. -/
public theorem polarTransformConservation {Y : Type*} [Fintype Y] (W : Bool → PMF Y) :
    (finiteMutualInformation (polarMinusJoint W) +
        finiteMutualInformation (polarPlusJoint W) = 2 * symmetricCapacity W) ∧
      finiteMutualInformation (polarMinusJoint W) ≤ symmetricCapacity W ∧
      symmetricCapacity W ≤ finiteMutualInformation (polarPlusJoint W) :=
  ⟨polar_capacity_conservation W, polarMinus_le_symmetricCapacity W,
    symmetricCapacity_le_polarPlus W⟩

end InformationTheory.PolarTransformWanted
