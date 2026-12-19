/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.FunctorCategory.NonsurjectiveCoordinateRetractIndexTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.NormNum

/-!
# A nonsurjective coordinate index detects actual nonflat coefficient loss

The native two-object index carries ℤ and ℤ×ℤ and selects only the
larger object. Multiplication by two is an original monic natural map
of this genuinely nonconstant family. ExtendScalars(ℤ→ZMod2) kills it
at both objects, while the image of ℤ still contains the nonzero unit
tensor point. The index retains retract coverage and reflects zero of
the actual mapped family; it cannot repair nonflat coefficient loss.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor TensorProduct

namespace MathlibExtTest.IndexCoordinateNonflatCoefficient

open MathlibExtTest.IndexCoordinateRetractCoverage

/-- **The original family is the native induced module functor.**
The diagram V:J→ModuleCatℤ sends false to ℤ and true to ℤ×ℤ,
and uses every original module morphism in the induced index. It is
nonconstant even though the singleton subindex selects only true.

Source: derived here.
-/
abbrev V : J ⥤ ModuleCat.{0} ℤ := inducedFunctor objects

/-- **The original family transformation is multiplication by two.**
The components are sums of two identity morphisms on V(j). Module-linearity
makes them a natural transformation for every original index arrow,
without replacing the induced index by a discrete one.

Source: derived here.
-/
def originalTwo : V ⟶ V := 𝟙 V + 𝟙 V

/-- **The actual coefficient is extension of integers to ZMod two.**
This functor sends M to ZMod2⊗ℤM and original module maps to their
native tensor base change. No exactness or flatness hypothesis is given.

Source: derived here.
-/
abbrev E : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) :=
  ModuleCat.extendScalars (Int.castRingHom (ZMod 2))

/-- **The actual coefficient-mapped family retains both original index objects.**
W=V⋙E has the two tensor module objects and all mapped original arrows.
Retract coverage of the same singleton index remains structural.

Source: derived here.
-/
abbrev W : J ⥤ ModuleCat.{0} (ZMod 2) := V ⋙ E

/-- **Original multiplication by two is monic at every actual integral family object.**
For false, cancellation is integer cancellation; for true, it holds in
each coordinate. These concrete carrier calculations earn Mono(originalTwo_j)
and use no monicity assumption on its coefficient image.

Source: derived here.
-/
theorem originalTwo_component_mono (j : J) : Mono (originalTwo.app j) := by
  cases j with
  | false =>
      refine ⟨?_⟩
      intro P f g h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx := congrArg (fun u => u x) h
      change f x + f x = g x + g x at hx
      omega
  | true =>
      refine ⟨?_⟩
      intro P f g h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx := congrArg (fun u => u x) h
      change f x + f x = g x + g x at hx
      apply Prod.ext
      · have h₁ := congrArg Prod.fst hx
        change (f x).1 + (f x).1 = (g x).1 + (g x).1 at h₁
        omega
      · have h₂ := congrArg Prod.snd hx
        change (f x).2 + (f x).2 = (g x).2 + (g x).2 at h₂
        omega

/-- **Original integral component cancellation earns monicity of the natural family map.**
For V and originalTwo, native functor-category monicity is pointwise,
and the two actual integral calculations give every required component.

Source: derived here.
-/
theorem originalTwo_mono : Mono originalTwo :=
  (NatTrans.mono_iff_mono_app originalTwo).mpr originalTwo_component_mono

/-- **The nonflat coefficient kills every original scalar-two component.**
For each original j, additivity sends originalTwo_j to two identities.
On the ZMod2-module E(Vj), this is the zero morphism by characteristic
two. No tensor exactness theorem or expected zero image is assumed.

Source: derived here.
-/
theorem mapped_originalTwo_component_zero (j : J) : E.map (originalTwo.app j) = 0 := by
  change E.map (𝟙 (V.obj j) + 𝟙 (V.obj j)) = 0
  rw [E.map_add, E.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  calc
    x + x = (2 : ZMod 2) • x := by simp only [two_smul]
    _ = 0 := by norm_num

/-- **Retract-covered evaluation reflects zero of the actual nonflat mapped family.**
The selected object true has zero mapped scalar-two component. The
actual coordinate cover therefore gives zero of the whole natural map
whiskerRight(originalTwo,E), including the original missed object false.

Source: derived here.
-/
theorem mapped_originalTwo_zero : whiskerRight originalTwo E = 0 := by
  apply (natTrans_zero_iff_retract_covered_components L actual_retract_cover
    (whiskerRight originalTwo E)).mpr
  intro k
  exact mapped_originalTwo_component_zero (L.obj k)

/-- **The original missed index object has an actual tensor-unit point.**
At false, W(false)=ZMod2⊗ℤℤ. The native right tensor unitor inverse
sends 1∈ZMod2 to this original tensor module point.

Source: derived here.
-/
def missedUnitPoint : W.obj (false : J) :=
  (TensorProduct.rid ℤ (ZMod 2)).symm (1 : ZMod 2)

/-- **The actual tensor-unit point at the missed object is nonzero.**
Applying the native right tensor unitor recovers 1∈ZMod2. If the
original tensor point were zero, this would identify one and zero.

Source: derived here.
-/
theorem missedUnitPoint_ne_zero : missedUnitPoint ≠ 0 := by
  intro hz
  have h := congrArg (TensorProduct.rid ℤ (ZMod 2)) hz
  have h₁ : (1 : ZMod 2) = 0 := by
    simpa only [missedUnitPoint, LinearEquiv.apply_symm_apply, map_zero] using h
  norm_num at h₁

/-- **The actual nonzero missed-object point is killed by the mapped original family map.**
The same original scalar-two transformation is monic over the integers,
but its actual coefficient image at false sends missedUnitPoint to zero.
The nonzero point makes this a concrete nonflat loss control.

Source: derived here.
-/
theorem mapped_originalTwo_kills_missedUnitPoint :
    E.map (originalTwo.app (false : J)) missedUnitPoint = 0 := by
  rw [mapped_originalTwo_component_zero]
  rfl

/-- **The nonflat coefficient image is not injective at the missed original object.**
The actual nonzero tensor-unit point and zero have the same image under
E(originalTwo_false). Thus index retract coverage detects the mapped
family, while this concrete coefficient fails to retain original monicity.

Source: derived here.
-/
theorem mapped_originalTwo_missed_not_injective :
    ¬ Function.Injective (E.map (originalTwo.app (false : J))) := by
  intro hi
  apply missedUnitPoint_ne_zero
  apply hi
  rw [mapped_originalTwo_kills_missedUnitPoint, map_zero]

end MathlibExtTest.IndexCoordinateNonflatCoefficient
