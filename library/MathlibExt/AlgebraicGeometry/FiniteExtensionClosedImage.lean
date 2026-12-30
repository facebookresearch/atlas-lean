/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FinitePointNormLines
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The residue field of a finite-extension point

The image point `y` is closed because its residue field is finite over `K`: on an affine open
neighbourhood `U` of any specialization of `y`, the induced morphism `Spec κ(y) ⟶ U` is finite (its
composite with the separated morphism `U ⟶ Spec K` is finite), so its image is closed and contains
that specialization. No finiteness hypothesis on the scheme is needed; the case of a scheme locally
of finite type over `K`, where closedness also follows because a locally finite type morphism to a
Jacobson scheme maps closed points to closed points (Stacks Project, Tag 01TB), is a special case.
The residue field embeds in the presenting field; no algebraic-closure or separability assumption is
needed.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FinitePointNormLines

/-- For a finite extension `E/K` and a point `x : Spec E → X` over `K` of any scheme `X` over `K`,
the closed image of `x`: the residue field `κ(y)` of the image point `y`, a `K`-algebra through
`X → Spec K` and finite over `K`; the closed immersion `Spec κ(y) → X` (`fromSpecResidueField`); the
`K`-embedding `κ(y) → E` induced by `x`; and the factorization of `x` through `Spec κ(y)`. No
finiteness hypothesis on `X` is needed; `X` locally of finite type over `K` is a special case. -/
def closedImage (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (X : Over (Spec (.of K)))
    (x : ExtensionPoint (K := K) (E := E) X) : ClosedImage x := by
  let z := Scheme.SpecToEquivOfField E X.left x.left
  let y := z.1
  let i := X.left.fromSpecResidueField y
  let α := Spec.preimage (i ≫ X.hom)
  let β := z.2
  have hfac : Spec.map β ≫ i = x.left :=
    (Scheme.SpecToEquivOfField E X.left).symm_apply_apply x.left
  have hα : Spec.map α = i ≫ X.hom := Spec.map_preimage _
  have hscalar : α ≫ β = CommRingCat.ofHom (algebraMap K E) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hα, ← Category.assoc, hfac]
    exact Over.w x
  letI : Algebra K (X.left.residueField y) := α.hom.toAlgebra
  let e : X.left.residueField y →ₐ[K] E :=
    { β.hom with commutes' := fun k ↦ congrArg (fun f : CommRingCat.of K ⟶ .of E ↦ f k) hscalar }
  letI hfd : FiniteDimensional K (X.left.residueField y) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  have hfin : IsFinite (i ≫ X.hom) := by
    rw [← hα, IsFinite.SpecMap_iff]
    exact hfd
  have hy : IsClosed ({y} : Set X.left) := by
    rw [← closure_subset_iff_isClosed]
    intro w hw
    have hyw : y ⤳ w := specializes_iff_mem_closure.mpr hw
    obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) trivial
    have hyU : y ∈ U := hyw.mem_open U.2 hwU
    have hrange : Set.range i ⊆ Set.range U.ι := by
      rw [Scheme.range_fromSpecResidueField, U.range_ι]
      simpa using hyU
    let i' := IsOpenImmersion.lift U.ι i hrange
    have hfac' : i' ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
    have : IsAffine U := hU
    have : IsFinite (i' ≫ U.ι ≫ X.hom) := by
      rw [← Category.assoc, hfac']
      exact hfin
    have : IsFinite i' := IsFinite.of_comp i' (U.ι ≫ X.hom)
    have hcl := i'.isClosedMap.isClosed_range
    obtain ⟨w', rfl⟩ : w ∈ Set.range U.ι := by rw [U.range_ι]; exact hwU
    let p : Spec (X.left.residueField y) := IsLocalRing.closedPoint _
    have hyp : U.ι (i' p) = y := by
      rw [← Scheme.Hom.comp_apply, hfac', Scheme.fromSpecResidueField_apply]
    have hsp : i' p ⤳ w' := by
      rw [← U.ι.isOpenEmbedding.isInducing.specializes_iff, hyp]
      exact hyw
    obtain ⟨q, hq⟩ := hsp.mem_closed hcl ⟨p, rfl⟩
    rw [← hq, ← Scheme.Hom.comp_apply, hfac', Scheme.fromSpecResidueField_apply]
    rfl
  letI : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hy
  exact { residue := X.left.residueField y
          point := { map := Over.homMk i hα.symm, closed := ‹IsClosedImmersion i› }
          embedding := e
          factorization := hfac }

end MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage
