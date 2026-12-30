/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.ChangeOfLift
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Local coordinates

Refine the basis of lifted opens by principal opens of standard smoothness.
On these charts, étale base change gives the basis of differentials.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open _root_.AlgebraicGeometry CategoryTheory PrimeFieldDeRham KaehlerDifferential

variable {p d : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}

attribute [local instance] sectionAlgebra

abbrev Poly (p d : ℕ) := MvPolynomial (Fin d) (ZMod p)

def LiftedBasis.charts (S : LiftedBasis p X) (d : ℕ) : Set X.left.Opens :=
  {U | U ∈ S.opens ∧ Nonempty U ∧ ∃ g : Poly p d →ₐ[ZMod p] sections X U, g.Etale}

/-- For a scheme smooth of relative dimension d over the prime field, nonempty opens
in the lifted basis with d étale coordinates form a basis. Combine
`RingHom.locally_iff_isLocalization` and
`Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial` on the lifted basis. -/
theorem LiftedBasis.chart_basis (S : LiftedBasis p X) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] : TopologicalSpace.Opens.IsBasis (S.charts d) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.basis hx
  have hv := S.affine V hV
  have hs := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension d) X.hom
    inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hv⟩ le_top
  rw [RingHom.locally_iff_isLocalization RingHom.isStandardSmoothOfRelativeDimension_respectsIso]
    at hs
  obtain ⟨s, hs, loc⟩ := hs
  apply iSup_basicOpen_of_span_eq_top at hs
  have h : x ∈ (⨆ i ∈ s, X.left.basicOpen i) := hs.symm ▸ hxV
  obtain ⟨r, hr, hxr⟩ : ∃ r ∈ s, x ∈ X.left.basicOpen r := by simpa using h
  let T := X.left.basicOpen r
  refine ⟨T, ⟨S.basic V hV r, ⟨⟨x, hxr⟩⟩, ?_⟩, hxr, (X.left.basicOpen_le r).trans hVU⟩
  have : IsLocalization.Away r Γ(X.left, X.left.basicOpen r) := hv.isLocalization_basicOpen r
  have e := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).symm.commRingCatIsoToRingEquiv
    (loc r hr Γ(X.left, X.left.basicOpen r))
  have : Algebra.IsStandardSmoothOfRelativeDimension d (ZMod p) (sections X T) := by
    change RingHom.IsStandardSmoothOfRelativeDimension d (algebraMap (ZMod p) (sections X T))
    convert e using 1
    exact Subsingleton.elim _ _
  exact Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial d _ _

variable {A : Type} [CommRing A] [Algebra (ZMod p) A]

theorem parameter_basis (g : Poly p d →ₐ[ZMod p] A) (hg : g.Etale) :
    ∃ b : Module.Basis (Fin d) A Ω[A⁄ZMod p],
      ∀ i, b i = D (ZMod p) A (g (MvPolynomial.X i)) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) (Poly p d) A := .of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.Etale (Poly p d) A := hg
  let e := tensorKaehlerEquivOfFormallyEtale (ZMod p) (Poly p d) A
  refine ⟨((mvPolynomialBasis (ZMod p) (Fin d)).baseChange A).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  exact e.eq_symm_apply.mp
    (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap (ZMod p) (Poly p d) A
      (MvPolynomial.X i)).symm

end MathlibExt.AlgebraicGeometry.DeligneIllusie
