/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SquareZeroSequentialProductDifference
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic

/-!
# A square-zero transition over ℤ/9

Every term of the tower is ℤ/9 and each transition is multiplication by 3.
The transition is not an epimorphism, while the product difference id − T
has inverse id + T. On constant sequences, the difference sends one to
seven and its inverse sends seven back to one. Changing the sign sends
one to four, so these values distinguish the operator and its transition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ZModNineSequentialProductDifference

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

/-- The coefficient object is the regular module over ZMod 9.
Every term in the countable tower below is this same module.
-/
abbrev V : ModuleCat (ZMod 9) := ModuleCat.of (ZMod 9) (ZMod 9)

/-- The constant tower X has Xₙ = V for every n : ℕ.
Its chosen categorical product is provided by ModuleCat limits.
-/
abbrev X : ℕ → ModuleCat (ZMod 9) := fun _ => V

/-- The transition on V is scalar multiplication by 3.
It is a morphism of ZMod 9-modules, not a hypothetical quotient model.
-/
def bond : V ⟶ V := (3 : ZMod 9) • 𝟙 V

/-- On the regular coefficient module V, the transition sends x to 3x.
This is the literal underlying linear map of the bond.
-/
lemma bond_apply (x : ZMod 9) : bond x = 3 * x := by
  change (3 : ZMod 9) • x = 3 * x
  exact smul_eq_mul _ _

/-- Two consecutive transitions vanish because 3 · 3 = 0
in ZMod 9. This earns the square-zero condition used by the product inverse.
-/
lemma bond_comp_bond : bond ≫ bond = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change bond (bond x) = 0
  rw [bond_apply, bond_apply, ← mul_assoc]
  have h : (3 : ZMod 9) * 3 = 0 := by decide
  rw [h, zero_mul]

/-- Multiplication by 3 on V is not epi. If it were surjective, some x
would satisfy 3x = 1; multiplication by 3 would give 0 = 3, contradicting
the nonzero residue class 3 in ZMod 9.
-/
lemma bond_not_epi : ¬ Epi bond := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective bond).mp h 1
  have hmul := congrArg (fun y : ZMod 9 => (3 : ZMod 9) * y) hx
  rw [bond_apply, ← mul_assoc] at hmul
  have hzero : (3 : ZMod 9) * 3 = 0 := by decide
  rw [hzero, zero_mul, mul_one] at hmul
  exact (by decide : (0 : ZMod 9) ≠ 3) hmul

/-- The shift T on the chosen product P = ∏ X is the reindexed map with n-th projection πₙ₊₁
followed by the bond.
-/
def shift : ∏ᶜ X ⟶ ∏ᶜ X := Pi.map' Nat.succ (fun _ => bond)

/-- The product difference δ is id_P minus the shift T.
It retains the multiplication-by-3 transition at every coordinate.
-/
def difference : ∏ᶜ X ⟶ ∏ᶜ X := 𝟙 (∏ᶜ X) - shift

/-- The shift on P has square zero, from bond_comp_bond
through the product projections.
-/
lemma shift_square_zero : shift ≫ shift = 0 :=
  sequentialProductShift_square_zero X (fun _ => bond) (fun _ => bond_comp_bond)

/-- The inverse on P has hom δ = id_P − T and inv id_P + T.
Both inverse identities follow from the transition square zero.
-/
def differenceIso : ∏ᶜ X ≅ ∏ᶜ X :=
  squareZeroSequentialProductDifferenceIso X (fun _ => bond) (fun _ => bond_comp_bond)

/-- The isomorphism has the sequential product-difference operator as its forward map.
-/
lemma differenceIso_hom : differenceIso.hom = difference := rfl

/-- The inverse has the literal id-plus-shift formula on P.
The plus sign is the one proved by the square-zero inverse identities.
-/
lemma differenceIso_inv : differenceIso.inv = 𝟙 (∏ᶜ X) + shift := rfl

/-- For n : ℕ, the difference reads πₙ − πₙ₊₁ ≫ bond.
This is the unchanged first-minus-bond characteristic of the product-difference projection formula.
-/
@[reassoc]
lemma difference_π (n : ℕ) :
    difference ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ bond := by
  have hδ : (squareZeroSequentialProductDifferenceIso X (fun _ => bond)
      (fun _ => bond_comp_bond)).hom = difference := by
    rfl
  rw [← hδ]
  exact squareZeroSequentialProductDifferenceIso_hom_π X (fun _ => bond)
    (fun _ => bond_comp_bond) n

/-- The inverse reads πₙ + πₙ₊₁ ≫ bond for each coordinate n.
The same transition appears in both characteristics with opposite signs.
-/
@[reassoc]
lemma inverse_π (n : ℕ) :
    differenceIso.inv ≫ Pi.π X n = Pi.π X n + Pi.π X (n + 1) ≫ bond :=
  squareZeroSequentialProductDifferenceIso_inv_π X (fun _ => bond)
    (fun _ => bond_comp_bond) n

/-- The difference is invertible despite its non-epi
transition. The product projection equations identify this δ
with the square-zero difference, with no assumed Iso premise.
-/
instance difference_isIso : IsIso difference :=
  squareZeroSequentialProductDifference_isIso_of_projection X (fun _ => bond)
    (fun _ => bond_comp_bond) difference difference_π

/-- The categorical product as a module over ℤ/9. -/
abbrev productObject : ModuleCat (ZMod 9) := ∏ᶜ X

/-- The chosen product has the concrete function-module chart supplied by ModuleCat. -/
def productChart : productObject ≅
    ModuleCat.of (ZMod 9) (ℕ → ZMod 9) :=
  ModuleCat.piIsoPi.{0, 0, 0} (R := ZMod 9) X

/-- The product chart encodes the concrete constant-r
sequence in P. Its inverse is the ModuleCat.piIsoPi inverse.
-/
def constant (r : ZMod 9) : productObject :=
  productChart.inv (show ℕ → ZMod 9 from fun _ => r)

/-- Reading any projection of the encoded constant sequence returns r.
This is the product chart characteristic, not a new model hypothesis.
-/
lemma constant_π (r : ZMod 9) (n : ℕ) : Pi.π X n (constant r) = r := by
  have h := congrArg (fun f : ModuleCat.of (ZMod 9) (ℕ → ZMod 9) ⟶ V =>
    f (show ℕ → ZMod 9 from fun _ => r))
    (ModuleCat.piIsoPi_inv_kernel_ι (R := ZMod 9) X n)
  change (ConcreteCategory.hom ((ModuleCat.piIsoPi X).inv ≫ Pi.π X n))
    (show ℕ → ZMod 9 from fun _ => r) = r
  simpa only [ModuleCat.hom_ofHom, LinearMap.proj_apply] using h

private lemma product_element_ext (x y : productObject)
    (h : ∀ n, Pi.π X n x = Pi.π X n y) : x = y := by
  apply productChart.toLinearEquiv.injective
  funext n
  have hx := congrArg (fun f : productObject ⟶ V => f x)
    (ModuleCat.piIsoPi_hom_ker_subtype (R := ZMod 9) X n)
  have hy := congrArg (fun f : productObject ⟶ V => f y)
    (ModuleCat.piIsoPi_hom_ker_subtype (R := ZMod 9) X n)
  have hx' : (productChart.hom x) n = Pi.π X n x := by
    change (ModuleCat.piIsoPi X).hom.hom x n = (Pi.π X n).hom x
    change ((LinearMap.proj n).comp (ModuleCat.piIsoPi X).hom.hom) x =
      (Pi.π X n).hom x at hx
    exact hx
  have hy' : (productChart.hom y) n = Pi.π X n y := by
    change (ModuleCat.piIsoPi X).hom.hom y n = (Pi.π X n).hom y
    change ((LinearMap.proj n).comp (ModuleCat.piIsoPi X).hom.hom) y =
      (Pi.π X n).hom y at hy
    exact hy
  exact hx'.trans ((h n).trans hy'.symm)

/-- Let r : ZMod 9. On the chart constant-r element of P, the
difference reads r − 3r at every coordinate n. This is
the coordinate formula before any concrete residue arithmetic is specialized.
-/
lemma difference_constant_π (r : ZMod 9) (n : ℕ) :
    Pi.π X n (difference (constant r)) = r - 3 * r := by
  have h := congrArg (fun f : productObject ⟶ V => f (constant r)) (difference_π n)
  change ((Pi.π X n).hom.comp difference.hom) (constant r) =
    ((Pi.π X n).hom - bond.hom.comp (Pi.π X (n + 1)).hom) (constant r) at h
  change (Pi.π X n).hom (difference.hom (constant r)) = r - 3 * r
  have hn : (Pi.π X n).hom (constant r) = r := constant_π r n
  have hs : (Pi.π X (n + 1)).hom (constant r) = r := constant_π r (n + 1)
  have hb : bond.hom r = 3 * r := bond_apply r
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, hn, hs, hb] using h

/-- For the same r and P, the inverse reads r + 3r at every coordinate.
The product chart therefore computes the inverse on every
constant sequence, without any inverse or value conclusion as a hypothesis.
-/
lemma inverse_constant_π (r : ZMod 9) (n : ℕ) :
    Pi.π X n (differenceIso.inv (constant r)) = r + 3 * r := by
  have h := congrArg (fun f : productObject ⟶ V => f (constant r)) (inverse_π n)
  change ((Pi.π X n).hom.comp differenceIso.inv.hom) (constant r) =
    ((Pi.π X n).hom + bond.hom.comp (Pi.π X (n + 1)).hom) (constant r) at h
  change (Pi.π X n).hom (differenceIso.inv.hom (constant r)) = r + 3 * r
  have hn : (Pi.π X n).hom (constant r) = r := constant_π r n
  have hs : (Pi.π X (n + 1)).hom (constant r) = r := constant_π r (n + 1)
  have hb : bond.hom r = 3 * r := bond_apply r
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, hn, hs, hb] using h

/-- For r : ZMod 9, the difference maps the encoded constant-r
element of P to constant(r − 3r). The whole-product equality follows from
the chart and all coordinate characteristics.
-/
lemma difference_constant (r : ZMod 9) :
    difference (constant r) = constant (r - 3 * r) := by
  apply product_element_ext
  intro n
  rw [difference_constant_π, constant_π]

/-- The inverse maps the same constant-r element to
constant(r + 3r). This whole-product formula holds for every coefficient r, and specializes to the
nonzero control seven below.
-/
lemma inverse_constant (r : ZMod 9) :
    differenceIso.inv (constant r) = constant (r + 3 * r) := by
  apply product_element_ext
  intro n
  rw [inverse_constant_π, constant_π]

/-- In the categorical product P, the difference sends
the chart constant-one element to the constant-seven element.
Equality is from every projection and chart injectivity.
-/
lemma difference_constant_one : difference (constant 1) = constant 7 := by
  have h : (1 : ZMod 9) - 3 * 1 = 7 := by decide
  rw [difference_constant, h]

/-- In the same P, the inverse sends constant seven back
to constant one. This verifies the stated inverse on a nonzero element, preserving both the
transition and its plus sign.
-/
lemma inverse_constant_seven : differenceIso.inv (constant 7) = constant 1 := by
  have h : (7 : ZMod 9) + 3 * 7 = 1 := by decide
  rw [inverse_constant, h]

/-- With the same constant-one input, reversing the difference
sign gives constant four, since 1 + 3 · 1 = 4 in ZMod 9. This differs
from the first-minus-shift value constant seven.
-/
lemma plus_constant_one : differenceIso.inv (constant 1) = constant 4 := by
  have h : (1 : ZMod 9) + 3 * 1 = 4 := by decide
  rw [inverse_constant, h]

/-- The chart distinguishes the transition and sign:
on constant one, omitting the shift reads one, reversing its sign reads
four, and the difference reads seven. These three residue values differ.
-/
lemma constant_one_detects_transition_and_sign :
    (7 : ZMod 9) ≠ 1 ∧ (7 : ZMod 9) ≠ 4 := by decide

/-- Omitting the shift would fix constant one, whereas the
difference does not. Projection zero reads seven versus one.
-/
lemma difference_constant_one_ne_original : difference (constant 1) ≠ constant 1 := by
  intro h
  have hv := congrArg (fun x : productObject => Pi.π X 0 x) h
  rw [difference_constant_one, constant_π, constant_π] at hv
  exact constant_one_detects_transition_and_sign.1 hv

/-- Reversing the shift sign changes the value on constant one from
seven to four. The difference and its inverse therefore
give distinct product elements on this same input.
-/
lemma difference_constant_one_ne_plus :
    difference (constant 1) ≠ differenceIso.inv (constant 1) := by
  intro h
  have hv := congrArg (fun x : productObject => Pi.π X 0 x) h
  rw [difference_constant_one, plus_constant_one, constant_π, constant_π] at hv
  exact constant_one_detects_transition_and_sign.2 hv

end ZModNineSequentialProductDifference
