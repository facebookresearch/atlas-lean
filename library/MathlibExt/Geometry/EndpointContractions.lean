/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Endpoint contractions of labeled centers

`endpointContraction N d` is the relation between two configurations of `N` labeled points in
`d`-dimensional real Euclidean space under which every distance between two labeled points of the
second configuration is at most the corresponding distance in the first.
-/

@[expose] public section

namespace MathlibExt.Geometry.EndpointContractionsWanted

/-- **Endpoint contraction of labeled centers.** For `N` labels in `d`-dimensional real
Euclidean space, supply a relation `r` such that `r p q` holds exactly when every distance
between matching labels in `q` is at most the corresponding distance in `p`. Thus `q` is a
contraction of `p`, or equivalently `p` is an expansion of `q`. Labels `1, …, N` are represented
by `Fin N`. Only the two endpoints are compared; no continuous path is required.

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
plane*, §1, https://doi.org/10.1515/crll.2002.101. -/
def endpointContraction (N d : ℕ) :
    { r : (Fin N → EuclideanSpace ℝ (Fin d)) →
        (Fin N → EuclideanSpace ℝ (Fin d)) → Prop //
      ∀ (p q : Fin N → EuclideanSpace ℝ (Fin d)),
        r p q ↔ ∀ (i j : Fin N), i < j → ‖q i - q j‖ ≤ ‖p i - p j‖ } :=
  ⟨fun p q => ∀ (i j : Fin N), i < j → ‖q i - q j‖ ≤ ‖p i - p j‖, fun _ _ => Iff.rfl⟩

end MathlibExt.Geometry.EndpointContractionsWanted
