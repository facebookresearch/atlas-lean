/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.Atlas
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# The ideal of the acyclically stabilized cone

In coordinates adapted to the two free summands, the old basis maps to
constants and the new basis gives independent variables. Test the two maps
on algebra-valued points of their codomains to identify the kernels.
-/

noncomputable section

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.POTVirtualPullback
open MvPolynomial

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {B R A D : Type} [CommRing B] [CommRing R] [CommRing A] [CommRing D]
  [Algebra B R] [Algebra B A] [Algebra B D] {c : ℕ}

private abbrev constants (B R : Type) [CommRing B] [CommRing R] [Algebra B R] (c : ℕ) :=
  IsScalarTower.toAlgHom B R (MvPolynomial (Fin c) R)

private theorem extend_iff (f : R →ₐ[B] A) (g : MvPolynomial (Fin c) R →ₐ[B] D) :
    (∃ u : MvPolynomial (Fin c) A →ₐ[B] D, u.comp (mapAlgHom f) = g) ↔
      ∃ v : A →ₐ[B] D, v.comp f = g.comp (constants B R c) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.comp (constants B A c), ?_⟩
    apply AlgHom.ext
    intro x
    change u (C (f x)) = u (MvPolynomial.map f.toRingHom (C x))
    rw [map_C]; rfl
  · rintro ⟨v, hv⟩
    let u : MvPolynomial (Fin c) A →ₐ[B] D :=
      { eval₂Hom v.toRingHom (fun i => g (X i)) with
        commutes' := fun b => by
          change eval₂Hom v.toRingHom (fun i => g (X i)) (algebraMap B _ b) = _
          rw [IsScalarTower.algebraMap_apply B A (MvPolynomial (Fin c) A),
            MvPolynomial.algebraMap_eq, eval₂Hom_C]
          exact v.commutes b }
    refine ⟨u, MvPolynomial.algHom_ext' ?_ ?_⟩
    · apply AlgHom.ext
      intro x
      change eval₂Hom v.toRingHom _ (MvPolynomial.map f.toRingHom (C x)) = _
      rw [map_C, eval₂Hom_C]
      exact DFunLike.congr_fun hv x
    · intro i
      change eval₂Hom v.toRingHom _ (MvPolynomial.map f.toRingHom (X i)) = _
      rw [map_X, eval₂Hom_X']

private theorem same_kernel {T : Type} [CommRing T] [Algebra B T] (f : R →ₐ[B] A) (g : R →ₐ[B] T)
    (h : ∀ (C : Type) [CommRing C] [Algebra B C] (l : R →ₐ[B] C),
      (∃ u : A →ₐ[B] C, u.comp f = l) ↔ ∃ v : T →ₐ[B] C, v.comp g = l) :
    RingHom.ker f.toRingHom = RingHom.ker g.toRingHom := by
  obtain ⟨u, hu⟩ := (h T g).mpr ⟨AlgHom.id B T, rfl⟩
  obtain ⟨v, hv⟩ := (h A f).mp ⟨AlgHom.id B A, rfl⟩
  ext x
  change f x = 0 ↔ g x = 0
  constructor
  · intro hx; rw [← hu, AlgHom.comp_apply, hx, map_zero]
  · intro hx; rw [← hv, AlgHom.comp_apply, hx, map_zero]

private theorem kernel_chart {S T : Type} [CommRing S] [CommRing T] [Algebra B S] [Algebra B T]
    (f : R →ₐ[B] A) (g : S →ₐ[B] T) (e : S ≃ₐ[B] MvPolynomial (Fin c) R)
    (h : ∀ (U : Type) [CommRing U] [Algebra B U] (l : MvPolynomial (Fin c) R →ₐ[B] U),
      (∃ u : T →ₐ[B] U, u.comp (g.comp e.symm.toAlgHom) = l) ↔
        ∃ v : A →ₐ[B] U, v.comp f = l.comp (constants B R c)) :
    (RingHom.ker f.toRingHom).map C = (RingHom.ker g.toRingHom).map e.toRingEquiv.toRingHom := by
  refine Eq.trans ?_ (Ideal.map_comap_of_equiv (I := RingHom.ker g.toRingHom) e.toRingEquiv).symm
  refine (MvPolynomial.ker_map (σ := Fin c) f.toRingHom).symm.trans ?_
  apply same_kernel (mapAlgHom (σ := Fin c) f) (g.comp e.symm.toAlgHom)
  intro U _ _ l
  rw [extend_iff, h U l]

variable [Algebra ℂ B] {P : Algebra.Extension.{0} ℂ B} {F G : ConePresentation P}
  {μ : (Fin c → B) →ₗ[B] P.Cotangent}

private theorem split (a : AcyclicStabilization F G c μ) :
    ∃ e : bundleRing G ≃ₐ[B] MvPolynomial (Fin c) (bundleRing F),
      ∀ x, e (SymmetricAlgebra.ι B _ (a.negativeIso.symm (x, 0))) =
        C (SymmetricAlgebra.ι B _ x) := by
  let b := Pi.basisFun B (Fin F.negativeRank)
  let b' := (Pi.basisFun B (Fin c)).prod b
  let g := b'.map ((LinearEquiv.prodComm B _ _).trans a.negativeIso.symm)
  let e := (SymmetricAlgebra.equivMvPolynomial g).trans
    ((sumAlgEquiv B (Fin c) (Fin F.negativeRank)).trans
      (mapAlgEquiv (Fin c) (SymmetricAlgebra.equivMvPolynomial b).symm))
  refine ⟨e, ?_⟩
  let lhs := e.toLinearMap ∘ₗ SymmetricAlgebra.ι B _ ∘ₗ a.negativeIso.symm.toLinearMap ∘ₗ
    LinearMap.inl B _ _
  let rhs := (constants B (bundleRing F) c).toLinearMap ∘ₗ SymmetricAlgebra.ι B _
  suffices eq : lhs = rhs from fun x => LinearMap.congr_fun eq x
  apply b.ext
  intro i
  have eg : g (Sum.inr i) = a.negativeIso.symm (b i, 0) := by
    rw [show g = b'.map ((LinearEquiv.prodComm B _ _).trans a.negativeIso.symm) from rfl,
      Module.Basis.map_apply, LinearEquiv.trans_apply]
    congr 1
    exact Prod.ext (Module.Basis.prod_apply_inr_snd (Pi.basisFun B (Fin c)) b i)
      (Module.Basis.prod_apply_inr_fst (Pi.basisFun B (Fin c)) b i)
  change e (SymmetricAlgebra.ι B _ (a.negativeIso.symm (b i, 0))) =
    C (SymmetricAlgebra.ι B _ (b i))
  rw [← eg]
  simp only [e, AlgEquiv.trans_apply, SymmetricAlgebra.equivMvPolynomial_ι_apply,
    sumAlgEquiv_X_inr, mapAlgEquiv_apply, map_C]
  exact congrArg C (SymmetricAlgebra.equivMvPolynomial_symm_X b i)

private theorem restrict_iff
    (poly : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (a : AcyclicStabilization F G c μ)
    (e : bundleRing G ≃ₐ[B] MvPolynomial (Fin c) (bundleRing F))
    (he : ∀ x, e (SymmetricAlgebra.ι B _ (a.negativeIso.symm (x, 0))) =
        C (SymmetricAlgebra.ι B _ x))
    (l : MvPolynomial (Fin c) (bundleRing F) →ₐ[B] D) :
    (∃ u : atlasAlgebra G →ₐ[B] D, u.comp ((atlasHom G).comp e.symm.toAlgHom) = l) ↔
      ∃ v : atlasAlgebra F →ₐ[B] D,
        v.comp (atlasHom F) = l.comp (constants B (bundleRing F) c) := by
  let m := (l.comp e.toAlgHom).toLinearMap ∘ₗ SymmetricAlgebra.ι B _
  have h := atlas_iff poly a m
  constructor
  · rintro ⟨u, hu⟩
    have ex : coordinates G D ⟨u⟩ = m := by
      apply LinearMap.ext
      intro x
      change u (atlasHom G (SymmetricAlgebra.ι B _ x)) = l (e (SymmetricAlgebra.ι B _ x))
      rw [← hu, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.symm_apply_apply]
    obtain ⟨y, hy⟩ := h.mp ⟨_, ex⟩
    refine ⟨y.map, SymmetricAlgebra.algHom_ext ?_⟩
    apply LinearMap.ext
    intro x
    change coordinates F D y x = l (C (SymmetricAlgebra.ι B _ x))
    rw [hy, ← he]
    rfl
  · rintro ⟨v, hv⟩
    have ey : coordinates F D ⟨v⟩ = m ∘ₗ a.negativeIso.symm.toLinearMap ∘ₗ LinearMap.inl B _ _ := by
      apply LinearMap.ext
      intro x
      change (v.comp (atlasHom F)) (SymmetricAlgebra.ι B _ x) =
        l (e (SymmetricAlgebra.ι B _ (a.negativeIso.symm (x, 0))))
      rw [hv, he]
      rfl
    obtain ⟨x, hx⟩ := h.mpr ⟨_, ey⟩
    have ex : x.map.comp (atlasHom G) = l.comp e.toAlgHom := SymmetricAlgebra.algHom_ext hx
    refine ⟨x.map, ?_⟩
    apply AlgHom.ext
    intro z
    change (x.map.comp (atlasHom G)) (e.symm z) = l z
    rw [ex, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

/-- For cone presentations related by acyclic stabilization of rank `c` over a complex
algebra with finite polynomial presentation, there is an algebra
isomorphism from the stabilized bundle ring to the old bundle ring with `c` polynomial
variables, carrying the cone ideal to the extension of the old ideal.
The atlas comparison uses `cone_translation_stability` over arbitrary test algebras. -/
public theorem cone_chart
    (poly : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (a : AcyclicStabilization F G c μ) :
    ∃ e : bundleRing G ≃ₐ[B] MvPolynomial (Fin c) (bundleRing F),
      (coneIdeal F).map C = (coneIdeal G).map e.toRingEquiv.toRingHom := by
  obtain ⟨e, he⟩ := split a
  refine ⟨e, ?_⟩
  have E := kernel_chart (B := B) (R := bundleRing F) (A := atlasAlgebra F)
    (S := bundleRing G) (T := atlasAlgebra G) (c := c) (atlasHom F) (atlasHom G) e
  refine E ?_
  intro U _ _ l
  exact restrict_iff poly a e he l

end MathlibExt.AlgebraicGeometry.POTCylinder
