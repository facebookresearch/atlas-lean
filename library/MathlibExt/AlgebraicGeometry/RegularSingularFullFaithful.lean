/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import MathlibExt.AlgebraicGeometry.RegularSingularHorizontalMatrices
import MathlibExt.AlgebraicGeometry.RegularSingularSolutionSheaf

/-!
# Full faithfulness for regular singular connections on the punctured line

Let `A` and `B` be square matrices of rational functions with poles in a finite set `S ⊆ ℂ` whose
connections are regular singular at every point of `ℂ` and at infinity. Every morphism from the
sheaf of holomorphic solutions of `v' = A v` on `ℂ \ S` to that of `w' = B w` is induced by exactly
one horizontal matrix of rational functions with poles in `S` (`regular_singular_full_faithful`).

Source: Deligne, *Équations différentielles à points singuliers réguliers*,
Lecture Notes in Mathematics 163 (1970), Chapter II §5.
-/

public section

namespace WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RegularSingularConnections

/-- Every map of solution local systems algebraizes uniquely to the actual
horizontal rational gauge matrix, with no new poles on the open line. -/
theorem regular_singular_full_faithful
    (δ : RationalDerivative) (S : Finset ℂ) (r s : ℕ)
    (A : Matrix (Fin r) (Fin r) RationalFunctions)
    (B : Matrix (Fin s) (Fin s) RationalFunctions)
    (hA : PolesWithin S A) (hB : PolesWithin S B)
    (hAreg : ∀ a, RegularSingularAt δ A a)
    (hBreg : ∀ a, RegularSingularAt δ B a)
    (hAinf : RegularSingularAtInfinity δ A)
    (hBinf : RegularSingularAtInfinity δ B)
    (φ : solutionSheaf S A hA ⟶ solutionSheaf S B hB) :
    ∃! G : Matrix (Fin s) (Fin r) RationalFunctions,
      ∃ hG : PolesWithin S G, HorizontalMatrix δ A B G ∧ InducedByMatrix S A B hA hB φ G hG := by
  obtain ⟨G, hG, hφ⟩ := exists_horizontal_of_hom S hA hB φ
  obtain ⟨R, ⟨hR, hRh, hRG⟩, huniq⟩ :=
    existsUnique_rational_of_horizontal δ S hA hB hAreg hBreg hAinf hBinf hG
  refine ⟨R, ⟨hR, hRh, fun U v ↦ ?_⟩, fun R' ⟨hR', hR'h, hind⟩ ↦
    huniq R' ⟨hR', hR'h, fun z hz ↦ ?_⟩⟩
  · obtain ⟨w, hw, hφw⟩ := hφ U v
    refine ⟨w, fun z hz i ↦ ?_, hφw⟩
    obtain ⟨x, -, rfl⟩ := id hz
    rw [hRG _ x.2]
    exact congrFun (hw _ hz) i
  · -- Compare both matrices on a solution whose value at `z` is the `j`-th basis vector.
    ext i j
    obtain ⟨U, v, hzU, hv⟩ := exists_solutionSections_eq S hA hz (EuclideanSpace.single j 1)
    obtain ⟨w, hw, hφw⟩ := hφ U v
    obtain ⟨w', hw', hφw'⟩ := hind U v
    have := isIso_solutionUnit S hB
    have hinj : Function.Injective ((solutionUnit S B hB).app (.op U)) :=
      ((forget (ModuleCat ℂ)).mapIso (asIso ((solutionUnit S B hB).app (.op U)))).toEquiv.injective
    obtain rfl : w = w' := hinj (hφw.symm.trans hφw')
    simpa [hv] using (hw' z hzU i).symm.trans (congrFun (hw z hzU) i)

end WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted
