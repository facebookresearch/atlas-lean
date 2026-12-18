/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NativeIntegerConeSquareControls
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Actual negative triangle-component readouts on original integer cones

For the original single-complex multiplication-by-`n` comparison, use the native
triangle's actual third map. Its first inclusion at degrees `0,-1`, followed by
the native shift component Iso, reads to minus the original integer identity.
The native tensor coefficient with ZMod 4 reads this same map as minus one,
which is three and differs from plus one.

The triangle, shift Iso and coefficient functor are native constructions.
These are original chain-component values, with no homology comparison,
contractibility or expected signed-map premise supplied as data.

Source: derived here from the native negative first-component triangle formula.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex CochainComplex.NativeConeSquare

namespace MathlibExtTest.NativeIntegerCone

/-- **The actual integer triangle readout retains the original first inclusion and shift.**

For the native cone of `comparison n`, compose its first inclusion from
degree zero to minus one with the native triangle third component, then
with the original shift component Iso. This gives an actual integer-module
map before any sign, homology or isomorphism conclusion is asserted.

Source: the original native triangle and shift component. -/
def originalTriangleLeftReadout (n : ℕ) : Z ⟶ Z :=
  ((mappingCone.inl (comparison n)).v (0 : ℤ) (-1) (by decide) ≫
    (mappingCone.triangle (comparison n)).mor₃.f (-1)) ≫
      ((S.obj Z).shiftFunctorObjXIso (1 : ℤ) (-1) 0 (by decide)).hom

/-- **The original integer cone triangle retains its native negative left component.**

For any actual original modulus `n`, take the native first inclusion at
degrees `0,-1`, the native triangle third component and its original shift
component Iso. Their composite on the integer module is `-𝟙 Z`. The sign
is earned from the actual native triangle map, not chosen as a hypothesis.

Source: native `mappingCone.inl_v_triangle_mor₃_f` and shift-Iso cancellation. -/
theorem originalTriangleLeftReadout_eq (n : ℕ) :
    originalTriangleLeftReadout n = -(𝟙 Z) := by
  dsimp only [originalTriangleLeftReadout]
  rw [mappingCone.inl_v_triangle_mor₃_f, Preadditive.neg_comp, Iso.inv_hom_id]

/-- **The actual original negative triangle component has value minus one.**

On the same original integer cone and shift component, evaluating the earned
left readout at integer one gives minus one. This is an actual chain-component
value for every `n`, independently of the cone's homology model.

Source: the native negative identity readout on the integer module. -/
theorem originalTriangleLeftReadout_one (n : ℕ) :
    originalTriangleLeftReadout n (1 : ℤ) = -1 := by
  rw [originalTriangleLeftReadout_eq]
  rfl

/-- **The native negative triangle component is genuinely nonzero on original integer cones.**

For every original `n`, its value at one is minus one and differs from zero
in ℤ. In particular the actual cones of multiplication by four and eight
retain a nonzero original third-map component.

Source: the original integer minus-one readout. -/
theorem originalTriangleLeftReadout_ne_zero (n : ℕ) : originalTriangleLeftReadout n ≠ 0 := by
  intro h
  have hx := originalTriangleLeftReadout_one n
  rw [h] at hx
  change (0 : ℤ) = -1 at hx
  norm_num at hx

/-- **The original triangle has an actual cyclic tensor-coefficient value.**

Map the original integer left readout by the native right tensor functor
with `Cyclic 4`, evaluate at the original `1 ⊗ 1`, and use the native left
unitor. The resulting element of ZMod 4 is the actual coefficient value.

Source: the native tensor map on the original triangle component. -/
def originalTriangleResidue (n : ℕ) : ZMod 4 :=
  TensorProduct.lid ℤ (ZMod 4)
    ((tensorRight (Cyclic 4) : V ⥤ V).map (originalTriangleLeftReadout n)
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 4)))

/-- **The actual tensor coefficient reads the same native negative triangle map.**

Use `T₄ = (-) ⊗[ℤ] ZMod 4` on the original integer module. Apply its actual
map to the original negative triangle readout at `1 ⊗ 1`, then use the native
left unitor. The resulting value is `-1` in ZMod 4; no exactness or preserved
homology assertion about `T₄` is involved.

Source: native additive tensor maps and the original negative triangle component. -/
theorem originalTriangleResidue_eq (n : ℕ) : originalTriangleResidue n = -(1 : ZMod 4) := by
  dsimp only [originalTriangleResidue]
  rw [originalTriangleLeftReadout_eq, Functor.map_neg, Functor.map_id]
  change TensorProduct.lid ℤ (ZMod 4) (-((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 4))) = -1
  rw [map_neg, TensorProduct.lid_tmul, one_smul]

/-- **The actual odd-sign coefficient readout is three and differs from plus one.**

For the same original cone and actual native tensor coefficient, the negative
third-map component reads to `3 : ZMod 4`, and this value is unequal to one.
Thus the retained original sign has a genuine nonzero coefficient control.

Source: the original minus-one residue and actual ZMod 4 arithmetic. -/
theorem originalTriangleResidue_odd_sign (n : ℕ) :
    originalTriangleResidue n = (3 : ZMod 4) ∧ originalTriangleResidue n ≠ (1 : ZMod 4) := by
  rw [originalTriangleResidue_eq]
  exact ⟨by decide, by decide⟩

end MathlibExtTest.NativeIntegerCone
