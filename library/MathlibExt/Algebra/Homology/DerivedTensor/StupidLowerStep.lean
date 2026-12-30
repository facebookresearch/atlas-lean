/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.RingTheory.Flat.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# The actual lower stupid-truncation step

For a cochain complex supported in degrees at least a, its native stupid truncation in
degrees at least a+1 maps into it. The quotient is its actual module in degree a, placed in
degree a with zero differential. We construct the quotient map and an actual splitting in
every module degree. The sequence is not asserted to split as cochain complexes.

These degree splittings supply the exact tensor-total step for completely unbounded moving
coefficient complexes. Native restriction and extension preserve projectivity of every term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual native stupid truncation in cochain degrees at least a. -/
abbrev stupidLower (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE a)

/-- Its actual native inclusion into the original cochain complex. -/
abbrev stupidLowerι (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) : stupidLower K a ⟶ K :=
  K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)

/-- Every term of the lower stupid truncation of a complex with projective terms is projective. -/
instance stupidLower_term_projective (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ)
    [∀ j : ℤ, Projective (K.X j)] : Projective ((stupidLower K a).X i) := by
  let e := ComplexShape.embeddingUpIntGE a
  letI : ∀ n : ℕ, Projective ((K.restriction e).X n) :=
    fun n => inferInstanceAs (Projective (K.X (e.f n)))
  change Projective (((K.restriction e).extend e).X i)
  infer_instance

/-- A zero module is flat, using its native categorical projectivity. -/
theorem moduleFlat_of_isZero (M : ModuleCat.{u} R) (hM : IsZero M) : Module.Flat R M := by
  letI : Projective M := hM.projective
  infer_instance

/-- Native lower stupid truncation preserves actual term flatness: image degrees use
its native linear equivalence, and the complementary degrees are zero modules. -/
instance stupidLower_term_flat (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ)
    [∀ j : ℤ, Module.Flat R (K.X j)] : Module.Flat R ((stupidLower K a).X i) := by
  by_cases hi : ∃ n : ℕ, (ComplexShape.embeddingUpIntGE a).f n = i
  · obtain ⟨n, hn⟩ := hi
    exact Module.Flat.of_linearEquiv
      (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE a) hn).toLinearEquiv
  · exact moduleFlat_of_isZero _
      (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a) i (fun n hn => hi ⟨n, hn⟩))

/-- The projection onto the actual lowest module is a cochain map because there is no
incoming differential below the lower support bound. -/
def stupidLowerStepProjection (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj (K.X a) :=
  HomologicalComplex.mkHomToSingle (𝟙 (K.X a)) (fun i hi => by
    have hia : i < a := by change i + 1 = a at hi; omega
    exact (K.isZero_of_isStrictlyGE a i hia).eq_of_src _ _)

/-- The lowest-degree component of the quotient is the actual single-complex identification. -/
theorem stupidLowerStepProjection_f (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    (stupidLowerStepProjection K a).f a =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (K.X a)).inv := by
  simp only [stupidLowerStepProjection, HomologicalComplex.mkHomToSingle_f, Category.id_comp]

/-- The actual lower stupid-truncation step as a short complex. -/
def stupidLowerStep (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (stupidLowerι K (a + 1)) (stupidLowerStepProjection K a) (by
    apply HomologicalComplex.to_single_hom_ext
    exact (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE (a + 1)) a
      (fun n h => by change a + 1 + (n : ℤ) = a at h; omega)).eq_of_src _ _)

/-- Every degree of the actual truncation step has an explicit splitting. At the lowest
module it is the single-complex identity; above it the native truncation inclusion is an
isomorphism; below it all three module terms are zero. -/
def stupidLowerStepDegreeSplitting (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) [K.IsStrictlyGE a] :
    ((stupidLowerStep K a).map
      (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i)).Splitting := by
  by_cases hia : i < a
  · have hK := K.isZero_of_isStrictlyGE a i hia
    have hT := K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE (a + 1)) i
      (fun n h => by change a + 1 + (n : ℤ) = i at h; omega)
    have hS := HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) a (K.X a) i (ne_of_lt hia)
    exact
      { r := 0
        s := 0
        f_r := hT.eq_of_src _ _
        s_g := hS.eq_of_src _ _
        id := hK.eq_of_src _ _ }
  · by_cases hia' : i = a
    · subst i
      have hT := K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE (a + 1)) a
        (fun n h => by change a + 1 + (n : ℤ) = a at h; omega)
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (K.X a)
      exact
        { r := 0
          s := e.hom
          f_r := hT.eq_of_src _ _
          s_g := by
            change e.hom ≫ (stupidLowerStepProjection K a).f a = 𝟙 _
            rw [stupidLowerStepProjection_f]
            exact e.hom_inv_id
          id := by
            change ((0 : K.X a ⟶ (stupidLower K (a + 1)).X a) ≫
                (stupidLowerι K (a + 1)).f a) +
                ((stupidLowerStepProjection K a).f a ≫ e.hom) = 𝟙 (K.X a)
            rw [zero_comp, zero_add, stupidLowerStepProjection_f]
            exact e.inv_hom_id }
    · have hai : a < i := by omega
      let n := (i - (a + 1)).toNat
      have hn : (ComplexShape.embeddingUpIntGE (a + 1)).f n = i := by
        change a + 1 + (n : ℤ) = i
        dsimp only [n]
        omega
      let f : (stupidLower K (a + 1)).X i ⟶ K.X i := (stupidLowerι K (a + 1)).f i
      let e : (stupidLower K (a + 1)).X i ≅ K.X i := by
        letI : IsIso f :=
          K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE (a + 1)) hn
        exact asIso f
      let S := (CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj (K.X a)
      have hS := HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℤ) a (K.X a) i (ne_of_gt hai)
      exact
        { r := e.inv
          s := 0
          f_r := by
            change e.hom ≫ e.inv = 𝟙 ((stupidLower K (a + 1)).X i)
            exact e.hom_inv_id
          s_g := hS.eq_of_src _ _
          id := by
            change (e.inv ≫ e.hom) +
                ((stupidLowerStepProjection K a).f i ≫ (0 : S.X i ⟶ K.X i)) = 𝟙 (K.X i)
            rw [comp_zero, add_zero, e.inv_hom_id] }

/-- The actual lower stupid-truncation step is short exact in cochain complexes. -/
theorem stupidLowerStep_shortExact (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    (stupidLowerStep K a).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun i => (stupidLowerStepDegreeSplitting K a i).shortExact)

end ModuleCat.DerivedTensor
