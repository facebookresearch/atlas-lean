/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.SectionPowers
public import MathlibExt.AlgebraicGeometry.Modules.Internal.FrameLocus

/-!
# Tests for twists by a line bundle and multiplication by a section

The twists and the powers of a section in low degrees, and nonvanishing loci: they are the frame
loci, the unit section of the structure sheaf vanishes nowhere, and the nonvanishing locus of a
global function is the open subset on which it is invertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)
open MathlibExt.AlgebraicGeometry.ModulesCohomology.Internal
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn frameLocus isFrameOn_one)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}}

section Twists

variable (L F : X.Modules) {N : X.Modules} (s : Γ(N, ⊤)) (E : X.Modules)

-- The twists in low degrees.
example : twists L F 0 = F := rfl

example : twists L F 2 = L ⊗ (L ⊗ F) := rfl

-- Twisting preserves zero morphisms.
example (t : ℕ) : (twistsFunctor L t).map (0 : F ⟶ E) = 0 := Functor.map_zero _ _ _

-- The powers of a section in degrees zero and two.
example : powerMap s E (Nat.zero_le 0) = 𝟙 E := powerMap_self s E 0

example : powerMap s E (Nat.zero_le 2) = mulSec s E ≫ mulSec s (N ⊗ E) :=
  (powerMap_trans s E (Nat.le_succ 0) (Nat.le_succ 1)).symm.trans
    (congrArg₂ (· ≫ ·) (powerMap_le_succ s E 0) (powerMap_le_succ s E 1))

end Twists

section Locus

variable {N : X.Modules} (s : Γ(N, ⊤)) (V : X.Opens)

-- The nonvanishing locus is the frame locus, so it is unique.
example : IsNonvanishingLocus s V ↔ V = frameLocus s := isNonvanishingLocus_iff

-- The unit section of the structure sheaf vanishes nowhere.
example : IsNonvanishingLocus (N := structureModule X) (1 : Γ(X, ⊤)) ⊤ :=
  isNonvanishingLocus_iff.2 (top_le_iff.1 (isFrameOn_one ⊤).le_frameLocus).symm

-- A global function, as a section of the structure sheaf, does not vanish where it is invertible.
example (a : Γ(X, ⊤)) : IsNonvanishingLocus (N := structureModule X) a (X.basicOpen a) where
  frame := (isFrameOn_one (Y := X) ⊤).basicOpen a
    ((congrArg (a • ·) (map_one (X.presheaf.map (homOfLE (le_refl ⊤)).op).hom)).trans
      ((mul_one a).trans (rs_self (structureModule X) le_rfl a).symm))
  le U e he b hb := by
    obtain ⟨c, hc⟩ := (frame_bijective he le_rfl).2 (1 : Γ(X, U))
    have hu : IsUnit (show Γ(X, U) from e) := by
      dsimp only at hc
      rw [rs_self] at hc
      exact IsUnit.of_mul_eq_one_right c hc
    have h : X.basicOpen (ro (le_top : U ≤ ⊤) a) = X.basicOpen b := by
      rw [show ro (le_top : U ≤ ⊤) a = b * (show Γ(X, U) from e) from hb, X.basicOpen_mul,
        X.basicOpen_of_isUnit hu]
      exact inf_eq_left.2 (X.basicOpen_le b)
    rw [← h, X.basicOpen_res]
    exact inf_le_right

end Locus

end MathlibExt.AlgebraicGeometry.ModulesCohomology
