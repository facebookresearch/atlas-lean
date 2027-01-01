/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import MathlibExt.Algebra.Homology.DerivedCategory.BoundedDevissage
import MathlibExt.Algebra.Homology.HomotopyCategory.BoundedProjectiveLift

/-!
# Bounded resolutions of complexes with bounded homology

Let `P` be a class of projective objects of an abelian category, closed under finite products. A
cochain complex whose homology objects vanish outside the degrees `[a, b]` and have resolutions of
length `d` by objects of `P` receives a quasi-isomorphism from a complex with terms in `P` that
vanishes outside the degrees `[a - d, b]`
(`CochainComplex.exists_quasiIso_of_hasFiniteResolutionOfLength`). A resolution of a single object
by a chain complex is packaged in `CategoryTheory.Abelian.FiniteResolution`.

Source: [The Stacks Project, *More on Algebra*][stacks-project], for the classical case of modules,
that a complex with bounded cohomology is perfect if its cohomology modules are perfect; the general
form is formalized here.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] HasDerivedCategory.standard
  ObjectProperty.IsClosedUnderBinaryProducts.closedUnderIsomorphisms

-- `X` is represented by a complex with terms in `P` that vanishes outside `[a, b]`.
private def HasModel (P : ObjectProperty C) (a b : ℤ) : ObjectProperty (DerivedCategory C) :=
  fun X ↦ ∃ L : CochainComplex C ℤ, (∀ i, P (L.X i)) ∧ (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
    Nonempty (Q.obj L ≅ X)

variable {P : ObjectProperty C} {a b : ℤ} {X : DerivedCategory C}

private instance HasModel.isClosedUnderIsomorphisms :
    (HasModel P a b).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨L, h, h', ⟨i⟩⟩ ↦ ⟨L, h, h', ⟨i ≪≫ e⟩⟩

private lemma HasModel.mono {a' b' : ℤ} (h : HasModel P a b X) (ha : a' ≤ a) (hb : b ≤ b') :
    HasModel P a' b' X := by
  obtain ⟨L, hP, h, i⟩ := h
  exact ⟨L, hP, fun j hj ↦ h j (by omega), i⟩

private lemma HasModel.shift (h : HasModel P a b X) (n : ℤ) :
    HasModel P (a - n) (b - n) (X⟦n⟧) := by
  obtain ⟨L, hP, h, ⟨i⟩⟩ := h
  exact ⟨L⟦n⟧, fun j ↦ hP (j + n), fun j hj ↦ h (j + n) (by omega),
    ⟨(Q.commShiftIso n).app L ≪≫ (CategoryTheory.shiftFunctor _ n).mapIso i⟩⟩

private lemma exists_Q_map_eq (hP : P ≤ isProjective C) {K L : CochainComplex C ℤ}
    (hK : ∀ i, P (K.X i)) (hK' : ∀ i, b < i → IsZero (K.X i)) (φ : Q.obj K ⟶ Q.obj L) :
    ∃ f : K ⟶ L, Q.map f = φ := by
  obtain ⟨K', s, _, g, rfl⟩ := right_fac φ
  obtain ⟨t, ⟨H⟩⟩ := exists_boundedProjectiveLift b hK' (fun i ↦ hP _ (hK i)) s
    ((isIso_Q_map_iff_quasiIso C s).1 inferInstance) (𝟙 K)
  have h : Q.map t ≫ Q.map s = 𝟙 _ := by rw [← Q.map_comp, Q_map_eq_of_homotopy C H, Q.map_id]
  exact ⟨t ≫ g, by rw [Q.map_comp, IsIso.inv_eq_of_inv_hom_id h]⟩

variable [P.IsClosedUnderFiniteProducts]

open ZeroObject in
private lemma HasModel.of_isZero (h : IsZero X) : HasModel P a b X := by
  have h₀ (i : ℤ) : IsZero ((0 : CochainComplex C ℤ).X i) :=
    (HomologicalComplex.eval C _ i).map_isZero (isZero_zero _)
  exact ⟨0, fun i ↦ P.prop_of_isTerminal _ (h₀ i).isTerminal, fun i _ ↦ h₀ i,
    ⟨(Q.map_isZero (isZero_zero _)).iso h⟩⟩

private lemma HasModel.of_distTriang (hP : P ≤ isProjective C) {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang _) (h₁ : HasModel P (a + 1) (b + 1) T.obj₁) (h₂ : HasModel P a b T.obj₂) :
    HasModel P a b T.obj₃ := by
  obtain ⟨K, hK, hK', ⟨i⟩⟩ := h₁
  obtain ⟨L, hL, hL', ⟨j⟩⟩ := h₂
  obtain ⟨f, hf⟩ := exists_Q_map_eq hP hK (fun n hn ↦ hK' n (.inr hn)) (i.hom ≫ T.mor₁ ≫ j.inv)
  exact ⟨mappingCone f, fun n ↦ P.prop_of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl ≪≫ biprod.isoProd _ _).symm
      (P.prop_prod _ _ (hK _) (hL _)),
    fun n hn ↦ (mappingCone.isZero_X_iff f n).2 ⟨hK' _ (by omega), hL' _ hn⟩,
    ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ T (mappingCone_triangle_distinguished f) hT i j
      (by change Q.map f ≫ j.hom = _; rw [hf]; simp))⟩⟩

private lemma HasModel.single (hP : P ≤ isProjective C) {M : C} {d : ℕ}
    (h : P.hasFiniteResolutionOfLength d M) (n : ℤ) :
    HasModel P (n - d) n ((DerivedCategory.singleFunctor C n).obj M) := by
  have h₀ {M : C} (hM : P M) : HasModel P n n ((DerivedCategory.singleFunctor C n).obj M) := by
    have hz (i : ℤ) (hi : i ≠ n) := HomologicalComplex.isZero_single_obj_X (.up ℤ) n M i hi
    refine ⟨_, fun i ↦ ?_, fun i hi ↦ hz i (by omega), ⟨Iso.refl _⟩⟩
    by_cases hi : i = n
    · subst hi
      exact P.prop_of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) i M).symm hM
    · exact P.prop_of_isTerminal _ (hz i hi).isTerminal
  induction h with
  | zero M hM => exact (h₀ hM).mono (by simp) le_rfl
  | succ S d hS h₂ _ ih =>
    exact .of_distTriang hP
      (triangleOfSES_distinguished (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) n)))
      (ih.mono (by push_cast; omega) (by omega)) ((h₀ h₂).mono (by omega) le_rfl)

/-- **Bounded resolutions of complexes with bounded homology.** Let $P$ be a class of projective
objects of an abelian category that is closed under finite products. Let $a$ and $b$ be integers,
$d$ a natural number and $K$ a cochain complex whose homology vanishes outside the degrees $[a, b]$.
Suppose that its homology object $H$ in each degree of $[a, b]$ has a resolution
$0 \to P_d \to \cdots \to P_0 \to H \to 0$ with all $P_i$ in $P$. Then there is a
quasi-isomorphism $L \to K$ where $L$ is a complex with terms in $P$ that vanishes outside the
degrees $[a - d, b]$.

Source: [The Stacks Project, *More on Algebra*][stacks-project], for the classical case of modules,
that a complex with bounded cohomology is perfect if its cohomology modules are perfect; the general
form is formalized here. -/
public theorem exists_quasiIso_of_hasFiniteResolutionOfLength (P : ObjectProperty C)
    [P.IsClosedUnderFiniteProducts] (hP : P ≤ isProjective C) (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsGE a] [K.IsLE b] (d : ℕ)
    (hK : ∀ i, a ≤ i → i ≤ b → P.hasFiniteResolutionOfLength d (K.homology i)) :
    ∃ (L : CochainComplex C ℤ) (f : L ⟶ K), QuasiIso f ∧ L.IsStrictlyGE (a - d) ∧
      L.IsStrictlyLE b ∧ ∀ i, P (L.X i) := by
  have h : HasModel P (a - d) b (Q.obj K) := by
    refine MathlibExt.BoundedDevissage.prop_of_isGE_of_isLE _ (fun _ ↦ .of_isZero)
      (fun T hT h₁ h₃ ↦ .of_distTriang hP (inv_rot_of_distTriang _ hT)
        ((h₃.shift (-1)).mono (by omega) (by omega)) h₁)
      a (b - a + 1).toNat _ inferInstance ((DerivedCategory.isLE_iff _ _).2 fun i hi ↦ ?_)
      fun n ↦ ?_
    · exact (Q.obj K).isZero_of_isLE b i (by omega)
    · by_cases hn : a ≤ n ∧ n ≤ b
      · exact (HasModel.single hP ((P.hasFiniteResolutionOfLength d).prop_of_iso
          ((homologyFunctorFactors C n).app K).symm (hK n hn.1 hn.2)) n).mono (by omega) hn.2
      · refine .of_isZero ((DerivedCategory.singleFunctor C n).map_isZero ?_)
        by_cases ha : a ≤ n
        · exact (Q.obj K).isZero_of_isLE b n (by omega)
        · exact (Q.obj K).isZero_of_isGE a n (by omega)
  obtain ⟨L, hL, hL', ⟨e⟩⟩ := h
  obtain ⟨f, hf⟩ := exists_Q_map_eq hP hL (fun n hn ↦ hL' n (.inr hn)) e.hom
  exact ⟨L, f, (isIso_Q_map_iff_quasiIso C f).1 (hf ▸ inferInstance),
    (isStrictlyGE_iff _ _).2 fun i hi ↦ hL' i (.inl hi),
    (isStrictlyLE_iff _ _).2 fun i hi ↦ hL' i (.inr hi), hL⟩

end CochainComplex
