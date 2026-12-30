/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveBoundaryQuotients

/-!
# Degree additivity on proper curves

Frame changes of a line bundle give two boundary modifications relating
the structure sheaf to the line bundle. After tensoring the frames by
those of another line bundle, the same multipliers work. Hence the
difference of Euler characteristics is unchanged.

Reference: Stacks Project, Tag 0AYX.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.CurvePositivity
open MathlibExt.AlgebraicGeometry.CurveFrameBoundary

universe u

namespace MathlibExt.AlgebraicGeometry.CurveFrameBoundary

variable {X : Scheme.{u}} {L M : X.Modules}

private lemma tensor_compat (D : Cover X) (x : D.Point)
    {a : Γ(L, D.U)} {b : Γ(L, D.V x)} {c e : Γ(X, D.V x)}
    (h : X.presheaf.map (homOfLE (X.basicOpen_le (D.s x))).op c • res L (D.inside x) a =
      res L (X.basicOpen_le (D.s x)) (e • b))
    {m : Γ(M, D.U)} (hm : IsFrameOn m D.U) (n : Γ(M, D.V x)) :
    ∃ z : Γ(X, X.basicOpen (D.s x)),
      res M (X.basicOpen_le (D.s x)) (c • n) = z • res M (D.inside x) m ∧
      res (L ⊗ M) (X.basicOpen_le (D.s x)) (e • tensorSections b n) =
        z • res (L ⊗ M) (D.inside x) (tensorSections a m) := by
  have k := X.basicOpen_le (D.s x)
  obtain ⟨r, hr⟩ := (hm.bijective (D.inside x) (D.inside x)).surjective (res M k n)
  change r • res M (D.inside x) m = res M k n at hr
  refine ⟨X.presheaf.map (homOfLE k).op c * r, ?_, ?_⟩
  · rw [res_smul, ← hr, mul_smul]
  · rw [← tensorSections_smul_left]
    change (L ⊗ M).presheaf.map (homOfLE k).op (tensorSections (e • b) n) =
      _ • (L ⊗ M).presheaf.map (homOfLE (D.inside x)).op (tensorSections a m)
    rw [map_tensorSections, map_tensorSections]
    change tensorSections (res L k (e • b)) (res M k n) =
      _ • tensorSections (res L (D.inside x) a) (res M (D.inside x) m)
    rw [← h, ← hr, tensorSections_smul_left, tensorSections_smul_right, mul_smul]

private lemma unit_frame (U : X.Opens) :
    ∃ a : Γ(structureModule X, U), IsFrameOn a U :=
  exists_isFrameOn_of_pullback_iso_unit U
    (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫
      Scheme.Modules.restrictUnitIso U.ι)

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProperCurve f]

private lemma tensor_difference (T : CurveTensorEulerInputs f) (L M : X.Modules)
    (hL : IsLineBundle L) (hM : IsLineBundle M) :
    finrankEuler01 f (moduleTensor X L M) - finrankEuler01 f M =
      finrankEuler01 f L - finrankEuler01 f (structureModule X) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  obtain ⟨D, ⟨a, ha⟩, ⟨b, hb⟩, hv, hw⟩ :=
    exists_cover (IsProperCurve.topologicalKrullDim_eq_one f).le hL hM
  choose v hv using hv
  choose w hw using hw
  choose c e hc he hz h using fun x ↦ exists_multipliers D x ha (hv x)
  obtain ⟨d, hd⟩ := exists_euler_change f D c hc
  obtain ⟨d', hd'⟩ := exists_euler_change f D e he
  have compare (N : X.Modules) (hN : IsLineBundle N) {m : Γ(N, D.U)} (hm : IsFrameOn m D.U)
      {n : ∀ x, Γ(N, D.V x)} (hn : ∀ x, IsFrameOn (n x) (D.V x)) :
      finrankEuler01 f (L ⊗ N) - finrankEuler01 f N = (d' : ℤ) - d := by
    obtain ⟨K, i, j, hi, hj⟩ := common_subsheaf D hm (ha.tensorSections hm)
      hn (fun x ↦ (hv x).tensorSections (hn x)) hz
      (fun x ↦ tensor_compat D x (h x) hm (n x))
    have fin (r : ℕ) (hr : r ≤ 1) : Module.Finite k (cohomology f (L ⊗ N) r) := by
      have := T.finite _ (T.tensor_line L N hL hN) r hr
      exact Module.Finite.equiv
        (((sectionsFunctor f).rightDerived r).mapIso (moduleTensorIso L N)).toLinearEquiv
    rw [hd hi (T.finite _ hN 0 (by decide)) (T.finite _ hN 1 le_rfl),
      hd' hj (fin 0 (by decide)) (fin 1 le_rfl)]
    omega
  obtain ⟨o, ho⟩ := unit_frame D.U
  choose p hp using fun x ↦ unit_frame (D.V x)
  have ho' := compare (structureModule X) (isLineBundle_structureModule X) ho hp
  rw [finrankEuler01_eq_of_iso f (show L ⊗ structureModule X ≅ L from ρ_ L)] at ho'
  rw [finrankEuler01_eq_of_iso f (moduleTensorIso L M), compare M hM hb hw, ho']

end MathlibExt.AlgebraicGeometry.CurveFrameBoundary

namespace WantedExt.AlgebraicGeometry.CurveCohomologyCalculusWanted

/-!
The theorem assumes `CurveTensorEulerInputs f` for the proper curve over the field `k`.
This hypothesis says that the tensor product of two line bundles is a line bundle
and that every line bundle has finite-dimensional H⁰ and H¹ over `k`.
-/

/-- The degree of line bundles on a proper curve is additive under tensor products. -/
public theorem isDegreeAdditive {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProperCurve f] (T : CurveTensorEulerInputs f) :
    IsDegreeAdditive f T := by
  intro L M hL hM
  have h := tensor_difference f T L M hL hM
  simp only [degree_eq_finrankEuler01_sub]
  omega

end WantedExt.AlgebraicGeometry.CurveCohomologyCalculusWanted
