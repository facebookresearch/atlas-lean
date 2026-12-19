/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowObstructionSplittingIndependence
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismIsomorphisms
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Two invertible integral split-row actions with different orders

Work in ModuleCat ℤ with V=ℤ and the standard split row
V→V⊞V→V. The first action has endpoint maps -1,1 and defect 1;
the second has endpoint maps 1,1 and defect 3. Both are actual
isomorphisms constructed by the public endpoint-defect isoMk.

Their ordered composite defects are 4 and -2, so their difference is 6.
The first and last endpoint commutators both vanish, but the row actions
do not commute. On the point given by the standard section, the first
coordinate of the middle commutator is the nonzero scalar 6. Its endpoint
obstruction is nonzero, and the last identity point has no commuting lift.
The next client tensors these same actions with ℤ/6, without changing them.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ShortComplex.Splitting

namespace MathlibExtTest.IntegralSplitRowOrderedActionControls

abbrev C := ModuleCat.{0} ℤ
abbrev V : C := ModuleCat.of ℤ ℤ

/-- The standard integral row is \(\mathbb Z\to\mathbb Z\oplus\mathbb Z\to\mathbb Z\).

Source: derived here. -/
abbrev row : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)

/-- The chosen actual splitting uses the first projection and second inclusion.
\(r=\operatorname{fst}\), \(\sigma=\operatorname{inr}\).

Source: derived here. -/
abbrev standard : row.Splitting := ofHasBinaryBiproduct V V

/-- The integral scalar morphism is \(m_n(x)=nx\).

Source: derived here. -/
def integerScalar (n : ℤ) : V ⟶ V := n • 𝟙 V

/-- Evaluation of the actual scalar morphism is integer multiplication.
\(m_n(x)=nx\).

Source: derived here. -/
theorem integerScalar_apply (n x : ℤ) : (integerScalar n).hom x = n * x := by
  simp [integerScalar, zsmul_eq_mul]

/-- The reflection-translation action has coordinates \((-1,1,1)\).

Source: derived here. -/
def reflectionTranslation : row ⟶ row := homMk standard standard (-𝟙 V) (𝟙 V) (𝟙 V)

/-- The second translation has coordinates \((1,1,3)\).

Source: derived here. -/
def translationThree : row ⟶ row :=
  homMk standard standard (𝟙 V) (𝟙 V) (integerScalar 3)

/-- Negation is an actual integral endpoint isomorphism with inverse negation.
\((-1)^{-1}=-1\).

Source: derived here. -/
def negationIso : V ≅ V where
  hom := -𝟙 V
  inv := -𝟙 V
  hom_inv_id := by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, neg_neg]
  inv_hom_id := by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, neg_neg]

/-- The first row action is the hom of the public constructed row isomorphism.
Its endpoints are negation and identity, and its defect is the identity.

Source: derived here. -/
theorem reflectionTranslation_isIso : IsIso reflectionTranslation := by
  change IsIso (isoMk standard standard negationIso (Iso.refl V) (𝟙 V)).hom
  infer_instance

/-- The second row action is an actual isomorphism, with identity endpoints and defect three.

Source: derived here. -/
theorem translationThree_isIso : IsIso translationThree := by
  change IsIso (isoMk standard standard (Iso.refl V) (Iso.refl V) (integerScalar 3)).hom
  infer_instance

/-- The first endpoint maps commute despite the noncommuting row actions.
\((-1)1=1(-1)\).

Source: derived here. -/
theorem first_endpoints_commute :
    reflectionTranslation.τ₁ ≫ translationThree.τ₁ =
      translationThree.τ₁ ≫ reflectionTranslation.τ₁ := by
  change (-𝟙 V) ≫ 𝟙 V = 𝟙 V ≫ (-𝟙 V)
  rw [Category.comp_id, Category.id_comp]

/-- The last endpoint maps are both the identity.
\(q_fq_g=q_gq_f=1\).

Source: derived here. -/
theorem last_endpoints_commute :
    reflectionTranslation.τ₃ ≫ translationThree.τ₃ =
      translationThree.τ₃ ≫ reflectionTranslation.τ₃ := rfl

/-- Reflection followed by translation has composite defect four.
\(d_{fg}=1\cdot1+1\cdot3=4\).

Source: derived here. -/
theorem reflection_translation_defect :
    sourceDefect standard standard (reflectionTranslation ≫ translationThree) =
      integerScalar 4 := by
  rw [sourceDefect_comp, sourceDefect_homMk, sourceDefect_homMk]
  change (𝟙 V) ≫ (𝟙 V) + (𝟙 V) ≫ integerScalar 3 = integerScalar 4
  rw [Category.id_comp, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + (3 : ℤ) • x = (4 : ℤ) • x
  simp only [zsmul_eq_mul]
  ring

/-- Translation followed by reflection has composite defect minus two.
\(d_{gf}=3\cdot(-1)+1\cdot1=-2\).

Source: derived here. -/
theorem translation_reflection_defect :
    sourceDefect standard standard (translationThree ≫ reflectionTranslation) =
      integerScalar (-2) := by
  rw [sourceDefect_comp, sourceDefect_homMk, sourceDefect_homMk]
  change integerScalar 3 ≫ (-𝟙 V) + (𝟙 V) ≫ (𝟙 V) = integerScalar (-2)
  rw [Preadditive.comp_neg, Category.comp_id, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change -((3 : ℤ) • x) + x = (-2 : ℤ) • x
  simp only [zsmul_eq_mul]
  ring

/-- The ordered composite-defect difference is the original nonzero scalar six.
\(d_{fg}-d_{gf}=6\,1_V\).

Source: derived here. -/
theorem ordered_defect_difference :
    sourceDefect standard standard (reflectionTranslation ≫ translationThree) -
      sourceDefect standard standard (translationThree ≫ reflectionTranslation) =
        integerScalar 6 := by
  rw [reflection_translation_defect, translation_reflection_defect]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℤ) • x - (-2 : ℤ) • x = (6 : ℤ) • x
  simp only [zsmul_eq_mul]
  ring

/-- Scalar six is nonzero as an integral morphism, detected at the original element one.
\(m_6(1)=6\ne0\).

Source: derived here. -/
theorem integerScalar_six_ne_zero : integerScalar 6 ≠ 0 := by
  intro h
  have hv := congrArg (fun k : V ⟶ V => k.hom 1) h
  rw [integerScalar_apply] at hv
  change (6 : ℤ) * 1 = 0 at hv
  norm_num at hv

/-- The two actual invertible row actions do not commute.
Their endpoint maps commute, but their ordered defects differ by nonzero six.

Source: derived here. -/
theorem ordered_actions_ne :
    reflectionTranslation ≫ translationThree ≠ translationThree ≫ reflectionTranslation := by
  intro h
  apply integerScalar_six_ne_zero
  rw [← ordered_defect_difference, h, sub_self]

/-- The standard-section point sees the nonzero first-coordinate commutator six.
\(((\sigma f_2)g_2-(\sigma g_2)f_2)\star r=6\,1_V\).

Source: derived here. -/
theorem section_point_commutator :
    (((standard.s ≫ reflectionTranslation.τ₂) ≫ translationThree.τ₂) -
      ((standard.s ≫ translationThree.τ₂) ≫ reflectionTranslation.τ₂)) ≫ standard.r =
        integerScalar 6 := by
  have h := point_commutator_first_coordinate standard reflectionTranslation
    translationThree standard.s
  rw [← sourceDefect_comp, ← sourceDefect_comp, ordered_defect_difference] at h
  simpa only [standard.s_r, standard.s_g, Limits.zero_comp,
    Category.id_comp, zero_add] using h

/-- The last identity point has a nonzero commuting-lift obstruction.
Since the first commutator is zero, its denominator is zero, while its representative is six.

Source: derived here. -/
theorem identity_endpoint_obstruction_ne_zero :
    commutingLiftObstruction standard reflectionTranslation translationThree V (𝟙 V) ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ := (commutingLiftObstruction_eq_zero_iff standard
    reflectionTranslation translationThree V (𝟙 V)).1 h
  rw [first_endpoints_commute, sub_self, Limits.comp_zero,
    ordered_defect_difference, Category.id_comp] at hb
  exact integerScalar_six_ne_zero hb.symm

/-- The identity last point has no middle lift on which the actions commute.
\(\nexists x\in K_2(V),\ x\star S.g=1_V\).

Source: derived here. -/
theorem no_commuting_identity_lift :
    ¬ ∃ x : commutingPointSubgroup reflectionTranslation translationThree V,
      commutingPointLastMap reflectionTranslation translationThree V x = 𝟙 V := by
  intro h
  exact identity_endpoint_obstruction_ne_zero
    ((commutingLiftObstruction_eq_zero_iff_lift standard reflectionTranslation
      translationThree last_endpoints_commute V (𝟙 V)).2 h)

end MathlibExtTest.IntegralSplitRowOrderedActionControls
