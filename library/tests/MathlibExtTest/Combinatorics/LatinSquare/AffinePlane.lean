/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LatinSquare.AffinePlane

open WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted

-- The least order: a single square supplies the third parallel class.
example : ∃ (P B : Type) (_inc : Membership P B), AffinePlane P B ∧
    ∀ l : B, Nat.card {p : P // p ∈ l} = 2 := by
  apply (IsMOLS.mols_iff_affinePlane (by decide : 2 ≤ 2)).mp
  refine ⟨fun _ x y => x + y, ?_, ?_, ?_⟩
  · intro i x; exact (Equiv.addLeft x).bijective
  · intro i y; exact (Equiv.addRight y).bijective
  · intro i j hij; exact (hij (by omega)).elim

-- A plane of order three gives a pair with the ordered-pair bijection.
example {P B : Type} [Membership P B] [AffinePlane P B]
    (size : ∀ l : B, Nat.card {p : P // p ∈ l} = 3) :
    ∃ L : Fin 2 → Fin 3 → Fin 3 → Fin 3, IsMOLS L :=
  (IsMOLS.mols_iff_affinePlane (by decide : 2 ≤ 3)).mpr ⟨P, B, inferInstance, inferInstance, size⟩
