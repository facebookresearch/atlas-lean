/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Kernels
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Horizontal
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Triangles
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integral filled squares with unequal original arrows

The original scalar arrows 2, 3 and 5 on a constant rank-one complex give two
filled squares. Their original corrections 5 and 13 paste to 51, with source
map 6 and target map 15. Reversing the correction changes the actual cofiber
map. Reduction modulo 2 identifies the signs while retaining a nonzero map.
The same construction works at the missing predecessor of the up-natural shape.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w

namespace CofiberFilledIntegralPasting

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberSquare
open HomologicalComplex.homotopyCofiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
attribute [local instance] HomologicalComplex.CofiberSquare.mappedCofiberData

/-- The original integral matrix category. -/
abbrev C := Mat_ (SingleObj (ℤᵐᵒᵖ))

/-- The original rank-one integral object. -/
def Z : C := (Mat_.embedding (SingleObj (ℤᵐᵒᵖ))).obj (SingleObj.star (ℤᵐᵒᵖ))

/-- An original integer is the single matrix entry of the rank-one endomorphism. -/
def scalar (n : ℤ) : Z ⟶ Z := fun _ _ => MulOpposite.op n

/-- The two opposite conventions retain the original order of integer multiplication. -/
lemma scalar_comp (m n : ℤ) : scalar m ≫ scalar n = scalar (m * n) := by
  apply Mat_.hom_ext
  intro i j
  cases i
  cases j
  simp [scalar, Mat_.comp_apply, SingleObj.comp_as_mul]

/-- Original integer addition is the actual matrix addition. -/
lemma scalar_add (m n : ℤ) : scalar m + scalar n = scalar (m + n) := rfl

/-- Original integer negation is the actual matrix negation. -/
lemma scalar_neg (n : ℤ) : -scalar n = scalar (-n) := rfl

/-- The original single entry detects the integer without any reflection hypothesis. -/
lemma scalar_injective : Function.Injective scalar := by
  intro m n h
  have hh := congrArg (fun f : Z ⟶ Z => MulOpposite.unop (f PUnit.unit PUnit.unit)) h
  exact hh

variable {ι : Type w}

/-- The constant original rank-one graded family gives the native zero-differential complex. -/
def K (c : ComplexShape ι) : HomologicalComplex C c :=
  (zeroDifferentialFunctor c).obj (fun _ => Z)

/-- Every original scalar arrow is the native zero-model map on the original graded family. -/
def arrow (c : ComplexShape ι) (n : ℤ) : K c ⟶ K c :=
  (zeroDifferentialFunctor c).map (fun _ => scalar n)

/-- Each original scalar-arrow component is the original scalar endomorphism. -/
@[simp]
lemma arrow_f (c : ComplexShape ι) (n : ℤ) (i : ι) : (arrow c n).f i = scalar n := rfl

/-- The original scalar arrows compose by the original integer product. -/
lemma arrow_comp (c : ComplexShape ι) (m n : ℤ) : arrow c m ≫ arrow c n = arrow c (m * n) := by
  apply HomologicalComplex.hom_ext
  intro i
  exact scalar_comp m n

/-- The original scalar arrows admit every supported correction between their identical composites. -/
def square (c : ComplexShape ι) [DecidableRel c.Rel] (r s h : ℤ) :
    HomotopySquare (arrow c r) (arrow c s) where
  left := arrow c r
  right := arrow c s
  homotopy :=
    { hom := fun i j => if hij : c.Rel j i then scalar h else 0
      zero := by
        intro i j hij
        simp only [dif_neg hij]
      comm := by
        intro i
        let z : ∀ i j, (K c).X i ⟶ (K c).X j :=
          fun i j => if hij : c.Rel j i then scalar h else 0
        have hd : dNext (C := K c) (D := K c) i z = 0 := by
          by_cases hi : c.Rel i (c.next i)
          · rw [dNext_eq z hi]
            change (0 : Z ⟶ Z) ≫ z (c.next i) i = 0
            exact zero_comp
          · exact dNext_eq_zero z i hi
        have hp : prevD (C := K c) (D := K c) i z = 0 := by
          by_cases hi : c.Rel (c.prev i) i
          · rw [prevD_eq z hi]
            change z i (c.prev i) ≫ (0 : Z ⟶ Z) = 0
            exact comp_zero
          · exact prevD_eq_zero z i hi
        change (arrow c r ≫ arrow c s).f i =
          dNext i z + prevD i z + (arrow c r ≫ arrow c s).f i
        rw [hd, hp, zero_add, zero_add] }

/-- The original source map of the scalar square is retained. -/
@[simp]
lemma square_left (c : ComplexShape ι) [DecidableRel c.Rel] (r s h : ℤ) :
    (square c r s h).left = arrow c r := rfl

/-- The original target map of the scalar square is retained. -/
@[simp]
lemma square_right (c : ComplexShape ι) [DecidableRel c.Rel] (r s h : ℤ) :
    (square c r s h).right = arrow c s := rfl

/-- The original correction is read on every actual reverse edge. -/
lemma square_hom (c : ComplexShape ι) [DecidableRel c.Rel] (r s h : ℤ)
    (i j : ι) (hji : c.Rel j i) : (square c r s h).homotopy.hom i j = scalar h := by
  simp only [square, dif_pos hji]

/-- The two original unequal-arrow squares paste vertically. -/
def pasted (c : ComplexShape ι) [DecidableRel c.Rel] :
    HomotopySquare (arrow c 2) (arrow c 5) :=
  (square c 2 3 5).comp (square c 3 5 13)

/-- The original source map of the pasted square is the nonzero scalar 6. -/
lemma pasted_left (c : ComplexShape ι) [DecidableRel c.Rel] : (pasted c).left = arrow c 6 := by
  simp only [pasted, HomotopySquare.comp_left, square_left, arrow_comp] <;> norm_num

/-- The original target map of the pasted square is the nonzero scalar 15. -/
lemma pasted_right (c : ComplexShape ι) [DecidableRel c.Rel] : (pasted c).right = arrow c 15 := by
  simp only [pasted, HomotopySquare.comp_right, square_right, arrow_comp] <;> norm_num

/-- The original transported corrections give 5·5 + 2·13 = 51 on each actual edge. -/
lemma pasted_hom (c : ComplexShape ι) [DecidableRel c.Rel] (i j : ι) (hji : c.Rel j i) :
    (pasted c).homotopy.hom i j = scalar 51 := by
  simp only [pasted, HomotopySquare.comp_hom, square_hom c _ _ _ i j hji,
    square_left, square_right, arrow_f, scalar_comp, scalar_add] <;> norm_num

/-- The same original squares paste horizontally along their original scalar-3 middle map. -/
def horizontal (c : ComplexShape ι) [DecidableRel c.Rel] :
    HomotopySquare (arrow c 2 ≫ arrow c 3) (arrow c 3 ≫ arrow c 5) :=
  (square c 2 3 5).hcomp (square c 3 5 13) rfl

/-- Horizontal pasting retains the original correction 2·13 + 5·5 = 51. -/
lemma horizontal_hom (c : ComplexShape ι) [DecidableRel c.Rel] (i j : ι) (hji : c.Rel j i) :
    (horizontal c).homotopy.hom i j = scalar 51 := by
  simp only [horizontal, HomotopySquare.hcomp_hom, square_hom c _ _ _ i j hji,
    arrow_f, scalar_comp, scalar_add] <;> norm_num

/-- Reversing the original fill retains both original pasted endpoint maps. -/
def negative (c : ComplexShape ι) [DecidableRel c.Rel] :
    HomotopySquare (arrow c 2) (arrow c 5) := by
  let s := pasted c
  have hs : arrow c 2 ≫ s.right = s.left ≫ arrow c 5 := by
    change arrow c 2 ≫ (arrow c 3 ≫ arrow c 5) = (arrow c 2 ≫ arrow c 3) ≫ arrow c 5
    exact (Category.assoc _ _ _).symm
  exact
    { left := s.left
      right := s.right
      homotopy := (Homotopy.ofEq hs).trans (s.homotopy.symm.trans (Homotopy.ofEq hs)) }

/-- Every reversed correction is the negative of the original pasted correction. -/
lemma negative_hom (c : ComplexShape ι) [DecidableRel c.Rel] (i j : ι) :
    (negative c).homotopy.hom i j = -(pasted c).homotopy.hom i j := by
  simp only [negative, Homotopy.trans, Homotopy.ofEq, Homotopy.symm, zero_add, add_zero]

/-- The actual native cofiber maps detect the original integral sign. -/
lemma positive_ne_negative (c : ComplexShape ι) [DecidableRel c.Rel]
    (i j : ι) (hji : c.Rel j i) : (pasted c).map ≠ (negative c).map := by
  intro h
  have hh := HomotopySquare.hom_eq_of_map_eq h i j
  rw [pasted_hom c i j hji, negative_hom, pasted_hom c i j hji, scalar_neg] at hh
  have hn := scalar_injective hh
  norm_num at hn

/-- The coefficient matrix category retains the actual modulo-2 scalar objects. -/
abbrev C₂ := Mat_ (SingleObj ((ZMod 2)ᵐᵒᵖ))

/-- The original rank-one modulo-2 object. -/
def Z₂ : C₂ := (Mat_.embedding (SingleObj ((ZMod 2)ᵐᵒᵖ))).obj (SingleObj.star ((ZMod 2)ᵐᵒᵖ))

/-- A modulo-2 scalar is its original single matrix entry. -/
def scalar₂ (n : ZMod 2) : Z₂ ⟶ Z₂ := fun _ _ => MulOpposite.op n

/-- The native opposite-ring map gives the original integral coefficient reduction. -/
def reduction : ℤᵐᵒᵖ →+* (ZMod 2)ᵐᵒᵖ := RingHom.op (Int.castRingHom (ZMod 2))

/-- The native single-object functor retains the original ring-map coefficients. -/
def scalarFunctor : SingleObj (ℤᵐᵒᵖ) ⥤ SingleObj ((ZMod 2)ᵐᵒᵖ) :=
  reduction.toMonoidHom.toFunctor

/-- The original ring map gives additivity of the native single-object functor. -/
instance scalarFunctor_additive : scalarFunctor.Additive where
  map_add {X Y f g} := reduction.map_add f g

/-- The native matrix functor is the actual coefficient functor on the integral category. -/
def coefficient : C ⥤ C₂ := scalarFunctor.mapMat_

/-- The actual coefficient functor is additive entry by entry. -/
instance coefficient_additive : coefficient.Additive where
  map_add {X Y f g} := by
    apply Mat_.hom_ext
    intro i j
    exact scalarFunctor.map_add (f := f i j) (g := g i j)

/-- The original rank-one object is retained by the actual coefficient functor. -/
lemma coefficient_obj_Z : coefficient.obj Z = Z₂ := rfl

/-- The actual coefficient functor reduces the original scalar entry modulo 2. -/
lemma coefficient_scalar (n : ℤ) : coefficient.map (scalar n) = scalar₂ (n : ZMod 2) := rfl

/-- Reduction modulo 2 identifies the two actual cofiber maps with opposite integral corrections. -/
lemma coefficient_identifies_signs (c : ComplexShape ι) [DecidableRel c.Rel] :
    (coefficient.mapHomologicalComplex c).map (pasted c).map =
      (coefficient.mapHomologicalComplex c).map (negative c).map := by
  apply (HomotopySquare.map_coefficients_eq_iff_hom rfl rfl coefficient).2
  intro i j
  by_cases hji : c.Rel j i
  · rw [pasted_hom c i j hji, negative_hom, pasted_hom c i j hji, scalar_neg]
    change scalar₂ ((51 : ℤ) : ZMod 2) = scalar₂ ((-51 : ℤ) : ZMod 2)
    congr 1
    norm_num
  · rw [(pasted c).homotopy.zero i j hji, (negative c).homotopy.zero i j hji]

/-- The actual mapped pasted map remains nonzero through its original scalar-15 target component. -/
lemma mapped_pasted_ne_zero (c : ComplexShape ι) [DecidableRel c.Rel] (j : ι) :
    ((pasted c).mapCoefficients coefficient).map ≠ 0 := by
  intro h
  have hh := congrArg (fun f :
      homotopyCofiber ((coefficient.mapHomologicalComplex c).map (arrow c 2)) ⟶
        homotopyCofiber ((coefficient.mapHomologicalComplex c).map (arrow c 5)) =>
    inrX ((coefficient.mapHomologicalComplex c).map (arrow c 2)) j ≫ f.f j ≫
      sndX ((coefficient.mapHomologicalComplex c).map (arrow c 5)) j) h
  have hs : scalar₂ ((15 : ℤ) : ZMod 2) = 0 := by
    simpa only [HomotopySquare.inrX_map_sndX, HomotopySquare.mapCoefficients_right,
      pasted_right, arrow_f, coefficient_scalar, HomologicalComplex.zero_f,
      comp_zero, zero_comp] using hh
  have hn := congrArg (fun f : Z₂ ⟶ Z₂ => MulOpposite.unop (f PUnit.unit PUnit.unit)) hs
  change (15 : ZMod 2) = 0 at hn
  norm_num at hn

/-- The original native complex-functor image of the pasted map is also nonzero. -/
lemma original_mapped_pasted_ne_zero (c : ComplexShape ι) [DecidableRel c.Rel] (j : ι) :
    (coefficient.mapHomologicalComplex c).map (pasted c).map ≠ 0 := by
  intro h
  exact mapped_pasted_ne_zero c j
    ((HomotopySquare.map_coefficients_eq_zero_iff (pasted c) coefficient).1 h)

/-- The up-natural shape has a genuinely unrepresented original source index. -/
lemma upNat_zero_unrepresented : ¬ ∃ j : ℕ, (ComplexShape.up ℕ).Rel j 0 := by
  rintro ⟨j, hj⟩
  simp only [ComplexShape.up_Rel] at hj
  omega

/-- The actual first-edge up-natural maps distinguish the integral sign despite the missing predecessor. -/
lemma upNat_sign_sensitive :
    (pasted (ComplexShape.up ℕ)).map ≠ (negative (ComplexShape.up ℕ)).map :=
  positive_ne_negative _ 1 0 (by simp [ComplexShape.up_Rel])

/-- The first actual up-natural target component remains nonzero after coefficient reduction. -/
lemma upNat_mapped_nonzero :
    (coefficient.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (pasted (ComplexShape.up ℕ)).map ≠ 0 :=
  original_mapped_pasted_ne_zero _ 0

/-- The original integer-cochain pasting is the actual existing native mapping-cone map. -/
lemma cochain_native_pasted :
    (pasted (ComplexShape.up ℤ)).map =
      CochainComplex.mappingCone.mapOfHomotopy (pasted (ComplexShape.up ℤ)).homotopy :=
  HomotopySquare.map_eq_mapOfHomotopy (pasted (ComplexShape.up ℤ))

/-- The actual integral pasting retains the original negative-fst native triangle convention. -/
lemma cochain_native_triangle :
    (pasted (ComplexShape.up ℤ)).map ≫
        (CochainComplex.mappingCone.triangle (arrow (ComplexShape.up ℤ) 5)).mor₃ =
      (CochainComplex.mappingCone.triangle (arrow (ComplexShape.up ℤ) 2)).mor₃ ≫
        (pasted (ComplexShape.up ℤ)).left⟦1⟧' :=
  HomotopySquare.native_triangle_comm₃ (pasted (ComplexShape.up ℤ))

end CofiberFilledIntegralPasting
