/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.InverseLimitCategorical.Readout
public import MathlibExtTest.Algebra.Homology.InverseLimitIntegerPairObstruction
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# The native integer-pair limit and its even readout

The original transition is `(x,y) ↦ (x,3y+x)`. Its coherent families are
exactly the constant pairs `(2m,-m)`. The native chosen inverse limit is
therefore isomorphic to the integer group, and the actual readout becomes
doubling through this computed chart. Every original finite readout has a
section, while the native limit readout is not an epimorphism and misses one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.InverseLimitIntegerPairNativeGroups

open CategoryTheory CategoryTheory.Limits Opposite AdditiveInverseTower
open InverseLimitIntegerPairObstruction

/-- The original integer-pair tower as a native inverse-system diagram. -/
abbrev D : ℕᵒᵖ ⥤ AddCommGrpCat.{0} := Categorical.diagram step

/-- The actual chosen categorical limit of the original tower. -/
abbrev L : AddCommGrpCat.{0} := limit D

/-- The original first-coordinate readout on the actual native limit. -/
abbrev nativeReadout : L ⟶ AddCommGrpCat.of ℤ := Categorical.readout step readouts

/-- The original finite readout as a native categorical morphism. -/
def finiteReadoutMap (n : ℕ) : D.obj (op n) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (finiteReadout n)

/-- The original finite section as a native categorical morphism. -/
def finiteSectionMap (n : ℕ) : AddCommGrpCat.of ℤ ⟶ D.obj (op n) :=
  AddCommGrpCat.ofHom (finiteSection n)

/-- Every original finite stage has its actual native section. -/
@[reassoc] theorem finiteSectionMap_comp (n : ℕ) :
    finiteSectionMap n ≫ finiteReadoutMap n = 𝟙 (AddCommGrpCat.of ℤ) := by
  change AddCommGrpCat.ofHom ((finiteReadout n).comp (finiteSection n)) = 𝟙 _
  rw [finiteReadout_section, AddCommGrpCat.ofHom_id]

/-- Every original finite readout is an epimorphism in the native category. -/
theorem finiteReadoutMap_epi (n : ℕ) : Epi (finiteReadoutMap n) := by
  apply (AddCommGrpCat.epi_iff_surjective (finiteReadoutMap n)).mpr
  intro z
  refine ⟨finiteSection n z, ?_⟩
  exact congrArg (fun f : ℤ →+ ℤ => f z) (finiteReadout_section n)

/-- The native projection computes the same original readout at every stage. -/
theorem nativeReadout_eq_component (n : ℕ) :
    nativeReadout = limit.π D (op n) ≫ finiteReadoutMap n :=
  Categorical.readout_eq_component step readouts n

/-- The original weighted coordinate vanishes at every coherent stage. -/
theorem weightedCoordinate_zero_at (x : Families) (n : ℕ) :
    weightedCoordinate x n = 0 := by
  have h : (3 : ℤ) ^ n * weightedCoordinate x n = 0 :=
    (weightedCoordinate_pow x n).symm.trans (weightedCoordinate_zero x)
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n (by norm_num))

/-- The integer parameter of an original coherent pair family. -/
def familyParameter : Families →+ ℤ where
  toFun x := -(x.1 0).2
  map_zero' := by change -(0 : ℤ) = 0; exact neg_zero
  map_add' x y := by
    change -((x.1 0).2 + (y.1 0).2) = -(x.1 0).2 + -(y.1 0).2
    exact neg_add _ _

/-- Every original coherent family is the constant even family of its own parameter. -/
theorem family_eq_evenFamily (x : Families) : x = evenFamily (familyParameter x) := by
  apply Subtype.ext
  funext n
  apply Prod.ext
  · have h0 := weightedCoordinate_zero x
    change 2 * (x.1 0).2 + (x.1 0).1 = 0 at h0
    have hfirst := first_eq_zero x n
    change (x.1 n).1 = 2 * (-(x.1 0).2)
    omega
  · have h0 := weightedCoordinate_zero x
    have hn := weightedCoordinate_zero_at x n
    change 2 * (x.1 0).2 + (x.1 0).1 = 0 at h0
    change 2 * (x.1 n).2 + (x.1 0).1 = 0 at hn
    change (x.1 n).2 = -(-(x.1 0).2)
    omega

/-- The original even-family construction is an additive map. -/
def evenFamilyHom : ℤ →+ Families where
  toFun := evenFamily
  map_zero' := by
    apply Subtype.ext
    funext n
    apply Prod.ext
    · change 2 * (0 : ℤ) = 0; norm_num
    · change -(0 : ℤ) = 0; exact neg_zero
  map_add' m n := by
    apply Subtype.ext
    funext k
    apply Prod.ext
    · change 2 * (m + n) = 2 * m + 2 * n; ring
    · change -(m + n) = -m + -n; exact neg_add _ _

/-- The parameter retains the original integer of an even family. -/
@[simp] theorem familyParameter_evenFamily (m : ℤ) :
    familyParameter (evenFamily m) = m := by
  change -(-m) = m
  exact neg_neg m

/-- The computed parameter chart on the original coherent families. -/
def familyIntegerIso : AddCommGrpCat.of Families ≅ AddCommGrpCat.of ℤ where
  hom := AddCommGrpCat.ofHom familyParameter
  inv := AddCommGrpCat.ofHom evenFamilyHom
  hom_inv_id := by
    apply AddCommGrpCat.ext
    intro x
    exact (family_eq_evenFamily x).symm
  inv_hom_id := by
    apply AddCommGrpCat.ext
    intro m
    exact familyParameter_evenFamily m

/-- The native chosen inverse limit is computed by the original integer parameter. -/
def limitIntegerIso : L ≅ AddCommGrpCat.of ℤ :=
  Categorical.limitIsoCoherent step ≪≫ familyIntegerIso

/-- Returning an integer to the native limit retains each original pair coordinate. -/
theorem limitIntegerIso_inv_projection (m : ℤ) (n : ℕ) :
    limit.π D (op n) (limitIntegerIso.inv m) = (2 * m, -m) := by
  change Categorical.limitEvaluation step n (Categorical.fromCoherent step (evenFamily m)) = _
  exact Categorical.limitEvaluation_fromCoherent step (evenFamily m) n

/-- The native limit chart retains the actual original doubling readout. -/
@[reassoc] theorem limitIntegerIso_inv_comp_readout :
    limitIntegerIso.inv ≫ nativeReadout = AddCommGrpCat.ofHom doubling := by
  apply AddCommGrpCat.ext
  intro m
  change Categorical.readoutHom step readouts
      (Categorical.fromCoherent step (evenFamily m)) = doubling m
  exact (Categorical.readoutHom_fromCoherent step readouts (evenFamily m)).trans
    (readout_evenFamily m)

/-- The actual underlying native readout range is exactly the original even subgroup. -/
theorem nativeReadout_range : nativeReadout.hom.range = doubling.range :=
  (Categorical.readoutHom_range step readouts).trans readout_range_eq_doubling

/-- Every integer still lies in every original finite-component range. -/
theorem finiteReadoutMap_range_top (n : ℕ) : (finiteReadoutMap n).hom.range = ⊤ := by
  apply top_unique
  intro z hz
  exact mem_finiteReadout_range n z

/-- The actual native limit readout misses the original value one. -/
theorem one_not_mem_nativeReadout_range : (1 : ℤ) ∉ nativeReadout.hom.range := by
  rintro ⟨x, hx⟩
  apply one_not_mem_readout_range
  exact ⟨Categorical.toCoherent step x, hx⟩

/-- Finite-stage epimorphisms do not make this actual native readout an epimorphism. -/
theorem nativeReadout_not_epi : ¬ Epi nativeReadout := by
  intro h
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective nativeReadout).mp h (1 : ℤ)
  exact one_not_mem_nativeReadout_range ⟨x, hx⟩

/-- The finite-image intersection remains strictly larger than the native readout range. -/
theorem nativeReadout_range_ne_finiteImageIntersection :
    nativeReadout.hom.range ≠ readouts.finiteImageIntersection := by
  intro h
  exact readout_range_ne_finiteImageIntersection
    (readout_range_eq_doubling.trans (nativeReadout_range.symm.trans h))

/-- The original finite-versus-limit obstruction occurs on the actual chosen limit. -/
theorem finite_value_without_native_limit_lift :
    ∃ z : ℤ, (∀ n, ∃ x : D.obj (op n), finiteReadoutMap n x = z) ∧
      ¬ ∃ x : L, nativeReadout x = z := by
  refine ⟨1, ?_, ?_⟩
  · intro n
    refine ⟨finiteSection n 1, ?_⟩
    exact congrArg (fun f : ℤ →+ ℤ => f 1) (finiteReadout_section n)
  · rintro ⟨x, hx⟩
    exact one_not_mem_nativeReadout_range ⟨x, hx⟩

end MathlibExtTest.InverseLimitIntegerPairNativeGroups
