/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundleMul

@[expose] public noncomputable section

/-!
# Morphisms into and out of glued bundles

A morphism from a sheaf of modules to a glued bundle is given by tuples of rational functions,
compatible with sums, scalars and restrictions and satisfying the gluing conditions. A coordinate
of a glued bundle whose row of the gluing matrix is regular on the first chart gives a morphism
to the structure sheaf.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] {r : ℕ}

section ToGlued

variable (U V : Y.Opens) (h : Matrix (Fin r) (Fin r) Y.functionField) (M : Y.Modules)

-- Tuples of rational functions attached to the sections of `M` over nonempty open sets, compatible
-- with sums, scalars and restrictions, regular on `V` and with image under `h` regular on `U`. They
-- define a morphism from `M` to the glued sheaf.
structure TupleMap where
  -- The tuple of a section.
  T : ∀ O : Y.Opens, Nonempty O → Γ(M, O) → Fin r → Y.functionField
  add : ∀ O hO m m', T O hO (m + m') = T O hO m + T O hO m'
  smul : ∀ O hO (a : Γ(Y, O)) m, T O hO (a • m) = @Scheme.germToFunctionField _ _ O hO a • T O hO m
  res : ∀ (O O' : Y.Opens) hO hO' (hle : O' ≤ O) m,
    T O' hO' (M.presheaf.map (homOfLE hle).op m) = T O hO m
  pred : ∀ O hO m, IsRegularTuple (O ⊓ V) (T O hO m) ∧ IsRegularTuple (O ⊓ U) (h.mulVec (T O hO m))

variable {U V h M}

-- The tuple supplied by the chart map satisfies the gluing conditions.
theorem TupleMap.gluedPred (D : TupleMap U V h M) (O : Y.Opens) (hO : Nonempty O) (m : Γ(M, O)) :
    gluedPred U V h O (ofRatTuple O hO (D.T O hO m)) := by
  intro hO'
  rw [show hO' = hO from Subsingleton.elim _ _, ratTuple_ofRatTuple]
  exact D.pred O hO m

open scoped Classical in
-- The morphism on sections.
def TupleMap.fn (D : TupleMap U V h M) (O : Y.Opens) (m : Γ(M, O)) : Γ(gluedSheaf U V h, O) :=
  if hO : Nonempty O then ⟨ofRatTuple O hO (D.T O hO m), D.gluedPred O hO m⟩ else 0

-- Rational coordinates of the section assigned by a tuple map.
private theorem TupleMap.ratTuple_fn (D : TupleMap U V h M) (O : Y.Opens) (hO : Nonempty O)
    (m : Γ(M, O)) : ratTuple O hO (gluedIncl _ _ _ O (D.fn O m)) = D.T O hO m := by
  have e : D.fn O m = ⟨ofRatTuple O hO (D.T O hO m), D.gluedPred O hO m⟩ := dite_eq_left hO
  rw [e]
  exact ratTuple_ofRatTuple _ _ _

-- The function of a tuple map preserves addition.
private theorem TupleMap.fn_add (D : TupleMap U V h M) (O : Y.Opens) (m m' : Γ(M, O)) :
    D.fn O (m + m') = D.fn O m + D.fn O m' := by
  by_cases hO : Nonempty O
  · apply glued_ext O hO
    rw [map_add, ratTuple_add, D.ratTuple_fn, D.ratTuple_fn, D.ratTuple_fn, D.add]
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U V h) hO
    exact Subsingleton.elim _ _

-- The function of a tuple map commutes with scalar multiplication.
private theorem TupleMap.fn_smul (D : TupleMap U V h M) (O : Y.Opens) (a : Γ(Y, O)) (m : Γ(M, O)) :
    D.fn O (a • m) = a • D.fn O m := by
  by_cases hO : Nonempty O
  · apply glued_ext O hO
    rw [map_smul, ratTuple_smul, D.ratTuple_fn, D.ratTuple_fn, D.smul]
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U V h) hO
    exact Subsingleton.elim _ _

-- The function of a tuple map commutes with restrictions.
private theorem TupleMap.fn_res (D : TupleMap U V h M) {O O' : Y.Opens} (hle : O' ≤ O)
    (m : Γ(M, O)) :
    D.fn O' (M.presheaf.map (homOfLE hle).op m) =
      (gluedSheaf U V h).presheaf.map (homOfLE hle).op (D.fn O m) := by
  by_cases hO' : Nonempty O'
  · have hO : Nonempty O := ⟨⟨hO'.some.1, hle hO'.some.2⟩⟩
    apply glued_ext O' hO'
    rw [D.ratTuple_fn]
    change D.T O' hO' _ = ratTuple O' hO' ((rationalPow Y r).presheaf.map (homOfLE hle).op
      (gluedIncl _ _ _ O (D.fn O m)))
    rw [ratTuple_map hO hO' hle, D.ratTuple_fn, D.res O O' hO hO' hle]
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U V h) hO'
    exact Subsingleton.elim _ _

-- The function of a tuple map preserves zero.
private theorem TupleMap.fn_zero (D : TupleMap U V h M) (O : Y.Opens) : D.fn O 0 = 0 := by
  have := D.fn_add O 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

-- **The morphism to a glued bundle** defined by tuples.
def TupleMap.hom (D : TupleMap U V h M) : M ⟶ gluedSheaf U V h :=
  ⟨PresheafOfModules.homMk
    { app := fun O ↦ AddCommGrpCat.ofHom
        { toFun := D.fn O.unop
          map_zero' := by exact D.fn_zero O.unop
          map_add' := by exact D.fn_add O.unop }
      naturality := fun O O' i ↦ by
        ext m
        exact D.fn_res (leOfHom i.unop) m }
    (fun O a m ↦ by exact D.fn_smul O.unop a m)⟩

-- The morphism induced by a tuple map has its prescribed rational coordinates.
theorem TupleMap.ratTuple_hom_app (D : TupleMap U V h M) (O : Y.Opens) (hO : Nonempty O)
    (m : Γ(M, O)) : ratTuple O hO (gluedIncl _ _ _ O (D.hom.app O m)) = D.T O hO m :=
  D.ratTuple_fn O hO m

-- Morphisms to a glued bundle are determined by the tuples of the images of sections.
theorem glued_hom_ext {φ ψ : M ⟶ gluedSheaf U V h}
    (H : ∀ (O : Y.Opens) (hO : Nonempty O) (m : Γ(M, O)),
      ratTuple O hO (gluedIncl _ _ _ O (φ.app O m)) =
        ratTuple O hO (gluedIncl _ _ _ O (ψ.app O m))) :
    φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun O ↦ AddCommGrpCat.ext fun m ↦ ?_
  by_cases hO : Nonempty O
  · exact glued_ext O hO (H O hO m)
  · have := subsingleton_of_isEmpty_opens (gluedSheaf U V h) hO
    exact Subsingleton.elim _ _

end ToGlued

-- Morphisms to the structure sheaf are determined by the rational functions of the images of
-- sections.
theorem unit_hom_ext {M : Y.Modules} {φ ψ : M ⟶ SheafOfModules.unit Y.ringCatSheaf}
    (H : ∀ (O : Y.Opens) (hO : Nonempty O) (m : Γ(M, O)),
      @Scheme.germToFunctionField _ _ O hO (φ.app O m) =
        @Scheme.germToFunctionField _ _ O hO (ψ.app O m)) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun O ↦ AddCommGrpCat.ext fun m ↦ ?_
  by_cases hO : Nonempty O
  · exact @Scheme.germToFunctionField_injective _ _ _ hO _ _ (H O hO m)
  · have := subsingleton_of_isEmpty_opens (SheafOfModules.unit Y.ringCatSheaf) hO
    exact Subsingleton.elim _ _

section Coord

-- The function on `O` representing a rational function regular on `O`.
def IsRegularOn.rep {O : Y.Opens} {z : Y.functionField} (hz : IsRegularOn O z) (hO : Nonempty O) :
    Γ(Y, O) :=
  (hz hO).choose

-- A representative of a regular rational function has that function as its germ.
theorem IsRegularOn.germ_rep {O : Y.Opens} {z : Y.functionField} (hz : IsRegularOn O z)
    (hO : Nonempty O) : @Scheme.germToFunctionField _ _ O hO (hz.rep hO) = z :=
  (hz hO).choose_spec

variable {U V : Y.Opens} {h g : Matrix (Fin r) (Fin r) Y.functionField} (hUV : U ⊔ V = ⊤)
  (hgh : g * h = 1) (j : Fin r) (hrow : ∀ k, IsRegularOn U (g j k))
include hUV hgh hrow

-- A coordinate of a glued bundle whose row of the gluing matrix is regular on `U` is regular.
theorem isRegularOn_coord {O : Y.Opens} (hO : Nonempty O) (s : Γ(gluedSheaf U V h, O)) :
    IsRegularOn O (ratTuple O hO (gluedIncl _ _ _ O s) j) := by
  obtain ⟨h1, h2⟩ := s.2 hO
  refine IsRegularOn.of_locally fun y hy ↦ ?_
  have hy' : y ∈ U ⊔ V := by rw [hUV]; trivial
  rcases hy' with hyU | hyV
  · refine ⟨O ⊓ U, inf_le_left, ⟨hy, hyU⟩, ?_⟩
    have : ratTuple O hO (gluedIncl _ _ _ O s) =
        g.mulVec (h.mulVec (ratTuple O hO (gluedIncl _ _ _ O s))) := by
      rw [Matrix.mulVec_mulVec, hgh, Matrix.one_mulVec]
    rw [this, Matrix.mulVec, dotProduct]
    exact IsRegularOn.sum _ fun k _ ↦ ((hrow k).mono inf_le_right).mul (h2 k)
  · exact ⟨O ⊓ V, inf_le_left, ⟨hy, hyV⟩, h1 j⟩

open scoped Classical in
-- The coordinate on sections.
def coordFn (O : Y.Opens) (s : Γ(gluedSheaf U V h, O)) : Γ(Y, O) :=
  if hO : Nonempty O then (isRegularOn_coord hUV hgh j hrow hO s).rep hO else 0

-- Rational function of the local coordinate section.
private theorem germ_coordFn (O : Y.Opens) (hO : Nonempty O) (s : Γ(gluedSheaf U V h, O)) :
    @Scheme.germToFunctionField _ _ O hO (coordFn hUV hgh j hrow O s) =
      ratTuple O hO (gluedIncl _ _ _ O s) j := by
  rw [coordFn, dite_eq_left hO]
  exact IsRegularOn.germ_rep _ _

omit hrow hUV hgh [_root_.AlgebraicGeometry.IsIntegral Y] in
private theorem subsingleton_sections_of_isEmpty {O : Y.Opens} (hO : ¬ Nonempty O) :
    Subsingleton Γ(Y, O) :=
  subsingleton_of_isEmpty_opens (SheafOfModules.unit _) hO

-- The chart coordinate function preserves addition.
private theorem coordFn_add (O : Y.Opens) (s s' : Γ(gluedSheaf U V h, O)) :
    coordFn hUV hgh j hrow O (s + s') =
      coordFn hUV hgh j hrow O s + coordFn hUV hgh j hrow O s' := by
  by_cases hO : Nonempty O
  · apply @Scheme.germToFunctionField_injective _ _ _ hO
    rw [map_add, germ_coordFn, germ_coordFn, germ_coordFn, map_add, ratTuple_add, Pi.add_apply]
  · have := subsingleton_sections_of_isEmpty (Y := Y) hO
    exact Subsingleton.elim _ _

-- The chart coordinate function commutes with scalar multiplication.
private theorem coordFn_smul (O : Y.Opens) (a : Γ(Y, O)) (s : Γ(gluedSheaf U V h, O)) :
    coordFn hUV hgh j hrow O (a • s) = a * coordFn hUV hgh j hrow O s := by
  by_cases hO : Nonempty O
  · apply @Scheme.germToFunctionField_injective _ _ _ hO
    rw [map_mul, germ_coordFn, germ_coordFn, map_smul, ratTuple_smul, Pi.smul_apply, smul_eq_mul]
  · have := subsingleton_sections_of_isEmpty (Y := Y) hO
    exact Subsingleton.elim _ _

-- The chart coordinate function commutes with restrictions.
private theorem coordFn_res {O O' : Y.Opens} (hle : O' ≤ O) (s : Γ(gluedSheaf U V h, O)) :
    coordFn hUV hgh j hrow O' ((gluedSheaf U V h).presheaf.map (homOfLE hle).op s) =
      Y.presheaf.map (homOfLE hle).op (coordFn hUV hgh j hrow O s) := by
  by_cases hO' : Nonempty O'
  · have hO : Nonempty O := ⟨⟨hO'.some.1, hle hO'.some.2⟩⟩
    apply @Scheme.germToFunctionField_injective _ _ _ hO'
    rw [germ_coordFn, @germToFunctionField_map _ _ _ _ hO' hle, germ_coordFn]
    change ratTuple O' hO' ((rationalPow Y r).presheaf.map (homOfLE hle).op
      (gluedIncl _ _ _ O s)) j = _
    rw [ratTuple_map hO hO' hle]
  · have := subsingleton_sections_of_isEmpty (Y := Y) hO'
    exact Subsingleton.elim _ _

-- The chart coordinate function preserves zero.
private theorem coordFn_zero (O : Y.Opens) : coordFn hUV hgh j hrow O 0 = 0 := by
  have := coordFn_add hUV hgh j hrow O 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

-- **A coordinate of a glued bundle.** If `U` and `V` cover the scheme, `g h = 1` and the `j`-th row
-- of `g` is regular on `U`, the `j`-th coordinate is a morphism from the glued sheaf with inverse
-- gluing matrix `h` to the structure sheaf.
def gluedCoord : gluedSheaf U V h ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  ⟨PresheafOfModules.homMk
    { app := fun O ↦ AddCommGrpCat.ofHom
        { toFun := coordFn hUV hgh j hrow O.unop
          map_zero' := by exact coordFn_zero hUV hgh j hrow O.unop
          map_add' := by exact coordFn_add hUV hgh j hrow O.unop }
      naturality := fun O O' i ↦ by
        ext s
        exact coordFn_res hUV hgh j hrow (leOfHom i.unop) s }
    (fun O a s ↦ by exact coordFn_smul hUV hgh j hrow O.unop a s)⟩

-- The chart coordinate gives the `j`-th entry of the section's rational tuple.
theorem germ_gluedCoord_app (O : Y.Opens) (hO : Nonempty O) (s : Γ(gluedSheaf U V h, O)) :
    @Scheme.germToFunctionField _ _ O hO ((gluedCoord hUV hgh j hrow).app O s) =
      ratTuple O hO (gluedIncl _ _ _ O s) j :=
  germ_coordFn hUV hgh j hrow O hO s

end Coord

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
