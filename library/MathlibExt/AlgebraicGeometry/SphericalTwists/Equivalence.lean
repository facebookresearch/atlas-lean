/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.EvaluationTwist
public import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComparison

/-!
# The spherical twist is an equivalence

On a proper, smooth and noetherian scheme over a field whose structure sheaf is spherical, the twist
by the structure sheaf (`MathlibExt.AlgebraicGeometry.SphericalTwists.twist`) is naturally
isomorphic to the shifted derived direct image of a kernel functor (`twistIso`), and its restriction
to the bounded coherent objects is an equivalence.

## References

* Seidel--Thomas, *Braid group actions on derived categories of coherent sheaves*,
  arXiv:math/0001043, Definition 2.14 and Proposition 2.10.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open scoped ZeroObject

universe u

namespace MathlibExt.AlgebraicGeometry.EvaluationTwist

open FourierMukai SphericalTwists BoundedCoherent CoherentClosure TwistTriangle KernelFunctor
  KernelComparison SectionMap ProductBaseChange

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}]
  {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom] [Smooth X.hom]
  [IsNoetherian X.left]

attribute [local instance] commShiftRF

/-- **The spherical twist as a derived direct image of a kernel.** Assume that derived pullbacks,
direct images and tensor products exist. Let `X` be a proper and smooth scheme over a field, `p₁`
and `p₂` the projections of its product with itself and `Δ` the diagonal. The Fourier–Mukai
transform with kernel the cone of `𝒪 ⟶ Δ_* 𝒪_X` (`twist`) is naturally isomorphic to
`M ↦ Rp₂_* (ker (p₁^* M ⟶ Δ_* M))⟦1⟧`. -/
def twistIso : twist X ≅ TT₀ (r₁ X) (RF := RF X) :=
  Functor.isoWhiskerRight (kernelIso (p₁ X) (dg X) (dg₁ X)) (RF X) ≪≫
    Functor.isoWhiskerLeft (kerF (r₁ X)).mapDerivedCategory ((RF X).commShiftIso (1 : ℤ))

omit [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}]
  [IsProper X.hom] [Smooth X.hom] in
/-- **Bounded coherent objects form a triangulated subcategory.** For a noetherian scheme `X` over a
field, the class of the bounded coherent objects of the derived category of module sheaves contains
a zero object and is closed under shifts and under extensions in distinguished triangles. -/
lemma isTriangulated_boundedCoherent : (boundedCoherent X.left).IsTriangulated :=
  { exists_zero := ⟨_, isZero_zero _,
      boundedCoherent_ext₂ (rot_of_distTriang _ (contractible_distinguished _)) (mem_E X 0)
        (boundedCoherent_shift (mem_E X 0) 1)⟩
    isStableUnderShiftBy := fun a => ⟨fun _ hM => boundedCoherent_shift hM a⟩
    ext₂' := (ObjectProperty.IsTriangulatedClosed₂.mk' fun _ hT h₁ h₃ =>
      boundedCoherent_ext₂ hT h₁ h₃).ext₂' }

-- The equivalence over an arbitrary field.
theorem isEquivalence_twistOn {d : ℤ} (S : SphericalStructure k X d)
    (h : ∀ M : (boundedCoherent X.left).FullSubcategory,
      boundedCoherent X.left ((twist X).obj M.obj)) :
    (twistOn X h).IsEquivalence := by
  let _ := linX X
  let J := boundedCoherent X.left
  have h1 : J.IsTriangulated := isTriangulated_boundedCoherent X
  let S' := sphericalTwistData X S
  let e : J.ι ⋙ twist X ≅ S'.T := Functor.isoWhiskerLeft J.ι (twistIso X)
  have h2 : ∀ M : J.FullSubcategory, J (S'.T.obj M) := fun M => J.prop_of_iso (e.app M) (h M)
  have h3 := S'.isEquivalence_lift h2
  let e' : J.lift S'.T h2 ≅ twistOn X h :=
    NatIso.ofComponents (fun M => J.isoMk (e.symm.app M)) fun f => by
      ext
      exact e.inv.naturality f
  exact Functor.isEquivalence_of_iso e'

end

end MathlibExt.AlgebraicGeometry.EvaluationTwist

namespace WantedExt.AlgebraicGeometry.SphericalTwistsWanted

open MathlibExt.AlgebraicGeometry.BoundedCoherent
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.SphericalTwists
open MathlibExt.AlgebraicGeometry.EvaluationTwist

attribute [local instance] HasDerivedCategory.standard

/-- **The spherical twist by the structure sheaf is an equivalence.** Assume that derived pullbacks,
direct images and tensor products exist (`HasDerivedPullbacks`, `HasDerivedPushforwards`,
`HasDerivedTensors`), let $k$ be an algebraically closed field of characteristic zero, $X$ a proper,
smooth and Noetherian $k$-scheme and `S` a structure making $\mathcal O_X$ $d$-spherical
(`SphericalStructure`). If the Fourier–Mukai transform with kernel the cone of
$\mathcal O_{X × X} → Δ_*\mathcal O_X$ preserves bounded coherent complexes (`h`), its restriction
to the bounded coherent complexes is an equivalence (Seidel–Thomas, Proposition 2.10). -/
public theorem spherical_twist_isEquivalence
    [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}] [HasDerivedTensors.{u}]
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (.of k))) [IsProper X.hom] [Smooth X.hom] [IsNoetherian X.left]
    (d : ℤ) (S : SphericalStructure k X d)
    (h : ∀ M : (boundedCoherent X.left).FullSubcategory,
      boundedCoherent X.left ((twist X).obj M.obj)) :
    (twistOn X h).IsEquivalence :=
  isEquivalence_twistOn X S h

end WantedExt.AlgebraicGeometry.SphericalTwistsWanted

