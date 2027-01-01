/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundleMul
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionFacts

@[expose] public noncomputable section

/-!
# Multiplication by a matrix between rational sheaves

For subsheaves `P` of `K^a` and `Q` of `K^b` on an integral scheme, where `K` is the sheaf of
rational functions, a `b × a` matrix of rational functions sending the tuples of sections of `P` to
tuples of sections of `Q` defines a morphism `P ⟶ Q`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

-- The sections of a rational sheaf as sections of `K^a`.
abbrev subIncl {Y : Scheme.{u}} [IsIntegral Y] {a : ℕ} (P : (rationalPow Y a).Submodule)
    (O : Y.Opens) :
    P.obj (op O) →ₗ[Γ(Y, O)] Γ(rationalPow Y a, O) :=
  (P.obj (op O)).subtype

variable {Y : Scheme.{u}} [IsIntegral Y] {a b : ℕ} (P : (rationalPow Y a).Submodule)
  (Q : (rationalPow Y b).Submodule) (S : Matrix (Fin b) (Fin a) Y.functionField)
  (hPQ : ∀ (O : Y.Opens) (hO : Nonempty O) (s : Γ(rationalPow Y a, O)), s ∈ P.obj (op O) →
    ofRatTuple O hO (S.mulVec (ratTuple O hO s)) ∈ Q.obj (op O))
include hPQ

open scoped Classical in
-- Multiplication by `S` on sections.
def subMulFun (O : Y.Opens) (s : P.obj (op O)) : Q.obj (op O) :=
  if hO : Nonempty O then
    ⟨ofRatTuple O hO (S.mulVec (ratTuple O hO (subIncl P O s))), hPQ O hO _ s.2⟩
  else 0

private theorem ratTuple_subMulFun (O : Y.Opens) (hO : Nonempty O) (s : P.obj (op O)) :
    ratTuple O hO (subIncl Q O (subMulFun P Q S hPQ O s)) =
      S.mulVec (ratTuple O hO (subIncl P O s)) := by
  have e : subMulFun P Q S hPQ O s =
      ⟨ofRatTuple O hO (S.mulVec (ratTuple O hO (subIncl P O s))), hPQ O hO _ s.2⟩ :=
        dite_eq_left hO
  rw [e]
  exact ratTuple_ofRatTuple _ _ _

omit hPQ in
private theorem sub_ext (O : Y.Opens) (hO : Nonempty O) {m m' : Q.obj (op O)}
    (e : ratTuple O hO (subIncl Q O m) = ratTuple O hO (subIncl Q O m')) :
    m = m' :=
  Subtype.ext (ratTuple_injective hO e)

omit hPQ in
private theorem subsingleton_sub_of_isEmpty (O : Y.Opens) (hO : ¬ Nonempty O) :
    Subsingleton (Q.obj (op O)) := by
  have := subsingleton_of_isEmpty_opens (rationalPow Y b) hO
  exact ⟨fun m m' ↦ Subtype.ext (@Subsingleton.elim Γ(rationalPow Y b, O) this _ _)⟩

-- Matrix multiplication on the subsheaf preserves addition.
private theorem subMulFun_add (O : Y.Opens) (s s' : P.obj (op O)) :
    subMulFun P Q S hPQ O (s + s') = subMulFun P Q S hPQ O s + subMulFun P Q S hPQ O s' := by
  by_cases hO : Nonempty O
  · apply sub_ext Q O hO
    rw [map_add, ratTuple_add, ratTuple_subMulFun, ratTuple_subMulFun, ratTuple_subMulFun,
      map_add, ratTuple_add, Matrix.mulVec_add]
  · have := subsingleton_sub_of_isEmpty Q O hO
    exact Subsingleton.elim _ _

-- Matrix multiplication on the subsheaf commutes with scalar multiplication.
private theorem subMulFun_smul (O : Y.Opens) (c : Γ(Y, O)) (s : P.obj (op O)) :
    subMulFun P Q S hPQ O (c • s) = c • subMulFun P Q S hPQ O s := by
  by_cases hO : Nonempty O
  · apply sub_ext Q O hO
    rw [map_smul, ratTuple_smul, ratTuple_subMulFun, ratTuple_subMulFun,
      map_smul, ratTuple_smul, Matrix.mulVec_smul]
  · have := subsingleton_sub_of_isEmpty Q O hO
    exact Subsingleton.elim _ _

-- Matrix multiplication on the subsheaf preserves zero.
private theorem subMulFun_zero (O : Y.Opens) : subMulFun P Q S hPQ O 0 = 0 := by
  have := subMulFun_add P Q S hPQ O 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

-- Matrix multiplication on the subsheaf commutes with restrictions.
private theorem subMulFun_res {O O' : Y.Opens} (hle : O' ≤ O) (s : P.obj (op O)) :
    subMulFun P Q S hPQ O' (P.toPresheafOfModules.map (homOfLE hle).op s) =
      Q.toPresheafOfModules.map (homOfLE hle).op (subMulFun P Q S hPQ O s) := by
  by_cases hO' : Nonempty O'
  · have hO : Nonempty O := ⟨⟨hO'.some.1, hle hO'.some.2⟩⟩
    apply sub_ext Q O' hO'
    erw [ratTuple_subMulFun]
    change S.mulVec (ratTuple O' hO' ((rationalPow Y a).presheaf.map (homOfLE hle).op
      (subIncl P O s))) = ratTuple O' hO' ((rationalPow Y b).presheaf.map
      (homOfLE hle).op (subIncl Q O (subMulFun P Q S hPQ O s)))
    rw [ratTuple_map hO hO' hle, ratTuple_map hO hO' hle, ratTuple_subMulFun]
  · have := subsingleton_sub_of_isEmpty Q O' hO'
    exact Subsingleton.elim _ _

-- **Multiplication by a matrix** as a morphism of rational sheaves.
def subMulHom : P.toSheafOfModules ⟶ Q.toSheafOfModules :=
  ⟨PresheafOfModules.homMk
    { app := fun O ↦ AddCommGrpCat.ofHom
        { toFun := subMulFun P Q S hPQ O.unop
          map_zero' := by exact subMulFun_zero P Q S hPQ O.unop
          map_add' := by exact subMulFun_add P Q S hPQ O.unop }
      naturality := fun O O' i ↦ by
        ext s
        exact subMulFun_res P Q S hPQ (leOfHom i.unop) s }
    (fun O c s ↦ by exact subMulFun_smul P Q S hPQ O.unop c s)⟩

-- Injectivity of the map on sections under the given coordinate injectivity condition.
private theorem subMulFun_injective (hS : ∀ z : Fin a → Y.functionField, S.mulVec z = 0 → z = 0)
    (O : Y.Opens) : Function.Injective (subMulFun P Q S hPQ O) := by
  intro s s' hss
  by_cases hO : Nonempty O
  · apply sub_ext P O hO
    have h2 := congrArg (fun m ↦ ratTuple O hO (subIncl Q O m)) hss
    simp only [ratTuple_subMulFun] at h2
    have h3 := hS (ratTuple O hO (subIncl P O s) - ratTuple O hO (subIncl P O s'))
      (by rw [Matrix.mulVec_sub, h2, sub_self])
    exact sub_eq_zero.mp h3
  · have := subsingleton_sub_of_isEmpty P O hO
    exact Subsingleton.elim _ _

-- Multiplication by a matrix without kernel is a monomorphism of rational sheaves.
theorem mono_subMulHom (hS : ∀ z : Fin a → Y.functionField, S.mulVec z = 0 → z = 0) :
    Mono (subMulHom P Q S hPQ) :=
  AffineVanishing.mono_of_injective_app _ fun O ↦ subMulFun_injective P Q S hPQ hS O

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
