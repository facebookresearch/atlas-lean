/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matroid.SeparatePackingCovering

/-! # Matroid union on finite subsets -/

namespace Matroid

/-- **Matroid union on finite subsets.** Given a finite family `M` of matroids with common
ground set `E`, there is a matroid `N` on `E` such that a finite set `I` is independent in `N`
exactly when it is union-independent: one can choose an independent set in each `M i` so that
their union is `I`. The chosen sets may overlap. The ground set need not be finite.

Source: References listed under *Matroid union* in ATLAS (`af_36b9c6f068810dac3fb46dce`,
Sources) (not read; unverified). -/
public theorem_wanted exists_union_on_finite_sets {α ι : Type*} [Finite ι]
    (M : ι → Matroid α) {E : Set α} (hE : ∀ i, (M i).E = E) :
    ∃ N : Matroid α, N.E = E ∧ ∀ I : Set α, I.Finite →
      (N.Indep I ↔ SeparatePackingCovering.FamilyCovering I M)

end Matroid
