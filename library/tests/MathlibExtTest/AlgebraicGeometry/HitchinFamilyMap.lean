/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HitchinFamilyMap

/-!
# Tests for the normalized Hitchin family map

Evaluate polynomial generators of the constructed map. In particular a rank-two trace
supported on one basis vector must recover its scalar there and zero in every other trace slot.
The scalar is an arbitrary parameter function; no reduction of the base is used.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.LineSectionScalars
open MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles
open MathlibExt.AlgebraicGeometry.HitchinFamilyCoefficients

noncomputable section

variable {C T : ComplexScheme} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]

private theorem reads_coefficients {r : ℕ} (B : CoefficientChart C r)
    (E : CurveFamily C T (Omega C 1) r) (K : CharacteristicSections E)
    (P : PullbackPowers (prod.fst : prod C T ⟶ C).left) (i : Fin r)
    (a : Fin (B.dimension i) → Γ(T.left, ⊤))
    (h : K.coefficient (i.val + 1) ≫ (P.comparison (i.val + 1)).inv.app (Omega C 1) =
      ∑ j, scale (pullFunction (prod.snd : prod C T ⟶ T).left (a j))
        (pullbackSection (prod.fst : prod C T ⟶ C).left (basisSection B i j)))
    (j : Fin (B.dimension i)) :
    (hitchinFamilyMap C r B T E K P).map.left.appTop
      ((Scheme.ΓSpecIso (.of (coordinateRing B))).inv (MvPolynomial.X ⟨i, j⟩)) = a j :=
  coordinate_eq_of_expansion B _ i a
    (((hitchinFamilyMap C r B T E K P).normalization i).symm.trans h) j

private lemma scale_zero {X : Scheme} {M : X.Modules} (s : Section M) : scale 0 s = 0 := by
  have hz : scalarEnd X 0 = 0 := by
    apply (structureModule X).unitHomEquiv.injective
    change (structureModule X).unitHomEquiv ((structureModule X).unitHomEquiv.symm _) = _
    rw [Equiv.apply_symm_apply]
    ext U
    change (structureModule X).presheaf.map _ 0 = 0
    exact map_zero _
  change scalarEnd X 0 ≫ s = 0
  rw [hz, Limits.zero_comp]

example (B : CoefficientChart C 2) (E : CurveFamily C T (Omega C 1) 2)
    (K : CharacteristicSections E) (P : PullbackPowers (prod.fst : prod C T ⟶ C).left)
    (j₀ j : Fin (B.dimension 0)) (u : Γ(T.left, ⊤))
    (h : traceSection K ≫ (P.comparison 1).inv.app (Omega C 1) =
      scale (pullFunction (prod.snd : prod C T ⟶ T).left u)
        (pullbackSection (prod.fst : prod C T ⟶ C).left (basisSection B 0 j₀))) :
    coordinate (hitchinFamilyMap C 2 B T E K P).map ⟨0, j⟩ = if j = j₀ then u else 0 := by
  apply reads_coefficients B E K P 0 (fun l ↦ if l = j₀ then u else 0) _ j
  rw [Finset.sum_eq_single j₀]
  · simp only
    exact h
  · intro l _ hl
    simp only [ite_eq_right hl, pullFunction, map_zero, scale_zero]
  · simp
