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
# A square-zero transition and an invertible product difference over ℤ/9

Every term of the original tower is ℤ/9 and every transition is
multiplication by 3. The transition is not epi, whereas id minus the
actual sequential shift is an isomorphism with inverse id plus shift.
The native module-product chart reads the constant-one sequence as
constant seven under the difference and back to constant one under its
inverse. These values detect both the transition and the sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ZModNineSequentialProductDifference

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

/-- The original coefficient object is the regular module over ZMod 9.
Every term in the countable tower below is this same module. -/
abbrev V : ModuleCat (ZMod 9) := ModuleCat.of (ZMod 9) (ZMod 9)

/-- The original constant tower X has Xₙ = V for every n : ℕ.
Its actual chosen categorical product is provided by native ModuleCat limits. -/
abbrev X : ℕ → ModuleCat (ZMod 9) := fun _ => V

/-- The original transition on V is scalar multiplication by 3.
It is a morphism of ZMod 9-modules, not a hypothetical quotient model. -/
def bond : V ⟶ V := (3 : ZMod 9) • 𝟙 V

/-- On the regular coefficient module V, the transition sends x to 3x.
This is the literal underlying linear map of the original bond. -/
lemma bond_apply (x : ZMod 9) : bond x = 3 * x := by
  change (3 : ZMod 9) • x = 3 * x
  exact smul_eq_mul _ _

/-- Two consecutive original transitions vanish because 3 · 3 = 0
in ZMod 9. This earns the square-zero condition used by the product inverse. -/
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
the actual nonzero residue class 3 in ZMod 9. -/
lemma bond_not_epi : ¬ Epi bond := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective bond).mp h 1
  have hmul := congrArg (fun y : ZMod 9 => (3 : ZMod 9) * y) hx
  rw [bond_apply, ← mul_assoc] at hmul
  have hzero : (3 : ZMod 9) * 3 = 0 := by decide
  rw [hzero, zero_mul, mul_one] at hmul
  exact (by decide : (0 : ZMod 9) ≠ 3) hmul

/-- The actual shift T on the chosen product P = ∏ X is the native
reindexed map with n-th projection πₙ₊₁ followed by the original bond. -/
def shift : ∏ᶜ X ⟶ ∏ᶜ X := Pi.map' Nat.succ (fun _ => bond)

/-- The original product difference δ is id_P minus the actual shift T.
It retains the multiplication-by-3 transition at every coordinate. -/
def difference : ∏ᶜ X ⟶ ∏ᶜ X := 𝟙 (∏ᶜ X) - shift

/-- The actual shift on P has square zero, earned from bond_comp_bond
through the original product projections. No global exactness premise is used. -/
lemma shift_square_zero : shift ≫ shift = 0 :=
  sequentialProductShift_square_zero X (fun _ => bond) (fun _ => bond_comp_bond)

/-- The earned inverse on P has hom δ = id_P − T and inv id_P + T.
Both inverse identities follow from the actual transition square zero. -/
def differenceIso : ∏ᶜ X ≅ ∏ᶜ X :=
  squareZeroSequentialProductDifferenceIso X (fun _ => bond) (fun _ => bond_comp_bond)

/-- The isomorphism's hom is the original difference operator, rather
than an assumed alternative map on a replacement product. -/
lemma differenceIso_hom : differenceIso.hom = difference := rfl

/-- The inverse has the literal id-plus-shift formula on the original P.
The plus sign is the one proved by the square-zero inverse identities. -/
lemma differenceIso_inv : differenceIso.inv = 𝟙 (∏ᶜ X) + shift := rfl

/-- For n : ℕ, the original difference reads πₙ − πₙ₊₁ ≫ bond.
This is the unchanged first-minus-bond characteristic of the closed product API. -/
@[reassoc]
lemma difference_π (n : ℕ) :
    difference ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ bond := by
  simpa only [differenceIso_hom] using
    squareZeroSequentialProductDifferenceIso_hom_π X (fun _ => bond)
      (fun _ => bond_comp_bond) n

/-- The inverse reads πₙ + πₙ₊₁ ≫ bond for each original coordinate n.
The same transition appears in both characteristics with opposite signs. -/
@[reassoc]
lemma inverse_π (n : ℕ) :
    differenceIso.inv ≫ Pi.π X n = Pi.π X n + Pi.π X (n + 1) ≫ bond :=
  squareZeroSequentialProductDifferenceIso_inv_π X (fun _ => bond)
    (fun _ => bond_comp_bond) n

/-- The actual original difference is invertible despite its non-epi
transition. The native product projection equations identify this δ
with the earned square-zero difference, with no assumed Iso premise. -/
instance difference_isIso : IsIso difference :=
  squareZeroSequentialProductDifference_isIso_of_projection X (fun _ => bond)
    (fun _ => bond_comp_bond) difference difference_π

/-- The actual native product chart encodes the concrete constant-r
sequence in P. Its inverse is the native ModuleCat.piIsoPi inverse. -/
def constant (r : ZMod 9) : ∏ᶜ X :=
  (ModuleCat.piIsoPi X).inv (fun _ => r)

/-- Reading any projection of the encoded constant sequence returns r.
This is the native actual product chart characteristic, not a new model hypothesis. -/
lemma constant_π (r : ZMod 9) (n : ℕ) : Pi.π X n (constant r) = r := by
  have h := congrArg (fun f : ModuleCat.of (ZMod 9) (ℕ → ZMod 9) ⟶ V =>
    f (fun _ => r)) (ModuleCat.piIsoPi_inv_kernel_ι X n)
  simpa only [constant, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.proj_apply] using h

private lemma product_element_ext (x y : ∏ᶜ X)
    (h : ∀ n, Pi.π X n x = Pi.π X n y) : x = y := by
  apply (ModuleCat.piIsoPi X).toLinearEquiv.injective
  funext n
  have hx := congrArg (fun f : ∏ᶜ X ⟶ V => f x)
    (ModuleCat.piIsoPi_hom_ker_subtype X n)
  have hy := congrArg (fun f : ∏ᶜ X ⟶ V => f y)
    (ModuleCat.piIsoPi_hom_ker_subtype X n)
  have hx' : ((ModuleCat.piIsoPi X).hom x) n = Pi.π X n x := by
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.proj_apply] using hx
  have hy' : ((ModuleCat.piIsoPi X).hom y) n = Pi.π X n y := by
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.proj_apply] using hy
  exact hx'.trans ((h n).trans hy'.symm)

/-- Let r : ZMod 9. On the native-chart constant-r element of P, the
actual difference reads r − 3r at every original coordinate n. This is
the coordinate formula before any concrete residue arithmetic is specialized. -/
lemma difference_constant_π (r : ZMod 9) (n : ℕ) :
    Pi.π X n (difference (constant r)) = r - 3 * r := by
  have h := congrArg (fun f : ∏ᶜ X ⟶ V => f (constant r)) (difference_π n)
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
    constant_π, bond_apply] using h

/-- For the same r and P, the inverse reads r + 3r at every coordinate.
The native product chart therefore computes the earned inverse on every
constant sequence, without any inverse or value conclusion as a hypothesis. -/
lemma inverse_constant_π (r : ZMod 9) (n : ℕ) :
    Pi.π X n (differenceIso.inv (constant r)) = r + 3 * r := by
  have h := congrArg (fun f : ∏ᶜ X ⟶ V => f (constant r)) (inverse_π n)
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
    constant_π, bond_apply] using h

/-- For r : ZMod 9, the original difference maps the encoded constant-r
element of P to constant(r − 3r). The whole-product equality follows from
the actual native chart and all original coordinate characteristics. -/
lemma difference_constant (r : ZMod 9) :
    difference (constant r) = constant (r - 3 * r) := by
  apply product_element_ext
  intro n
  rw [difference_constant_π, constant_π]

/-- The earned inverse maps the same constant-r element to
constant(r + 3r). This whole-product formula holds for every original
coefficient r, and specializes to the nonzero control seven below. -/
lemma inverse_constant (r : ZMod 9) :
    differenceIso.inv (constant r) = constant (r + 3 * r) := by
  apply product_element_ext
  intro n
  rw [inverse_constant_π, constant_π]

/-- In the actual categorical product P, the original difference sends
the native-chart constant-one element to the constant-seven element.
Equality is earned from every projection and native chart injectivity. -/
lemma difference_constant_one : difference (constant 1) = constant 7 := by
  have h : (1 : ZMod 9) - 3 * 1 = 7 := by decide
  rw [difference_constant, h]

/-- In the same actual P, the earned inverse sends constant seven back
to constant one. This verifies the stated inverse on a nonzero original
element, preserving both the original transition and its plus sign. -/
lemma inverse_constant_seven : differenceIso.inv (constant 7) = constant 1 := by
  have h : (7 : ZMod 9) + 3 * 7 = 1 := by decide
  rw [inverse_constant, h]

/-- With the same original constant-one input, reversing the difference
sign gives constant four, since 1 + 3 · 1 = 4 in ZMod 9. This differs
from the actual first-minus-shift value constant seven. -/
lemma plus_constant_one : differenceIso.inv (constant 1) = constant 4 := by
  have h : (1 : ZMod 9) + 3 * 1 = 4 := by decide
  rw [inverse_constant, h]

/-- The native chart distinguishes the original transition and sign:
on constant one, omitting the shift reads one, reversing its sign reads
four, and the actual difference reads seven. These three residue values differ. -/
lemma constant_one_detects_transition_and_sign :
    (7 : ZMod 9) ≠ 1 ∧ (7 : ZMod 9) ≠ 4 := by decide

/-- Omitting the original shift would fix constant one, whereas the
actual difference does not. Projection zero reads seven versus one. -/
lemma difference_constant_one_ne_original : difference (constant 1) ≠ constant 1 := by
  intro h
  have hv := congrArg (fun x : ∏ᶜ X => Pi.π X 0 x) h
  rw [difference_constant_one, constant_π, constant_π] at hv
  exact constant_one_detects_transition_and_sign.1 hv

/-- Reversing the shift sign changes the value on constant one from
seven to four. The actual difference and its earned inverse therefore
give distinct original product elements on this same input. -/
lemma difference_constant_one_ne_plus :
    difference (constant 1) ≠ differenceIso.inv (constant 1) := by
  intro h
  have hv := congrArg (fun x : ∏ᶜ X => Pi.π X 0 x) h
  rw [difference_constant_one, plus_constant_one, constant_π, constant_π] at hv
  exact constant_one_detects_transition_and_sign.2 hv

end ZModNineSequentialProductDifference
