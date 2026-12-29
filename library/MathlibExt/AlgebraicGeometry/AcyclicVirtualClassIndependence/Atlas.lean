/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AffinePOTVirtualClassConeTranslationStability

/-!
# Atlas coordinates after stabilization

For a cone presentation over a complex algebra with a finite polynomial presentation,
use `cone_translation_stability` to translate the coordinates of a normal-cone point.
After acyclic stabilization the new summand has arbitrary values.
-/

noncomputable section

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted (cone_translation_stability)

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {B : Type} [CommRing B] [Algebra ℂ B] {P : Algebra.Extension.{0} ℂ B}
  {F G : ConePresentation P} {c : ℕ} {μ : (Fin c → B) →ₗ[B] P.Cotangent}
  {D : Type} [CommRing D] [Algebra B D]

private def value (F : ConePresentation P) (h : normalAlgebra P →ₐ[B] D)
    (t : (Fin F.zeroRank → B) →ₗ[B] D) : (Fin F.negativeRank → B) →ₗ[B] D :=
  h.toLinearMap ∘ₗ normalCotangent P ∘ₗ F.negativeMap + t ∘ₗ F.differential

private theorem decompose (x : AtlasPoint F D) :
    ∃ h t, coordinates F D x = value F h t := by
  let h := x.map.comp (Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F)
  let b := x.map.comp (Algebra.TensorProduct.includeRight :
    SymmetricAlgebra B (LinearMap.ker F.zeroMap) →ₐ[B] atlasAlgebra F)
  refine ⟨h, b.toLinearMap ∘ₗ SymmetricAlgebra.ι B _ ∘ₗ excessProjection F, ?_⟩
  apply LinearMap.ext
  intro u
  change x.map (atlasHom F (SymmetricAlgebra.ι B _ u)) = _
  simp [atlasHom, value, h, b]

private theorem realize
    (poly : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (h : normalAlgebra P →ₐ[B] D)
    (t : (Fin F.zeroRank → B) →ₗ[B] D) :
    ∃ x : AtlasPoint F D, coordinates F D x = value F h t := by
  let b : SymmetricAlgebra B (LinearMap.ker F.zeroMap) →ₐ[B] D := SymmetricAlgebra.lift 0
  let y : AtlasPoint F D := ⟨Algebra.TensorProduct.lift h b (fun _ _ => Commute.all _ _)⟩
  obtain ⟨n, hn⟩ := poly
  obtain ⟨x, hx⟩ := cone_translation_stability P F ⟨Fin n, hn⟩ D y t
  refine ⟨x, ?_⟩
  rw [hx]
  apply congrArg (· + t ∘ₗ F.differential)
  apply LinearMap.ext
  intro u
  change y.map (atlasHom F (SymmetricAlgebra.ι B _ u)) = _
  simp [atlasHom, y, b]

private theorem block (a : AcyclicStabilization F G c μ) (h : normalAlgebra P →ₐ[B] D)
    (t : (Fin F.zeroRank → B) →ₗ[B] D) (w : (Fin c → B) →ₗ[B] D) :
    value G h (t.coprod w ∘ₗ a.zeroIso.toLinearMap) =
      (value F h t).coprod (h.toLinearMap ∘ₗ normalCotangent P ∘ₗ μ + w) ∘ₗ
        a.negativeIso.toLinearMap := by
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun a.differential x
  unfold value
  rw [a.negativeMap]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearEquiv.coe_coe, LinearMap.prod_apply] at he ⊢
  rw [he]
  simp only [map_add, LinearMap.coprod_apply, LinearMap.add_apply, LinearMap.comp_apply]
  abel

/-- For an acyclic stabilization of cone presentations over a complex algebra `B` with
finite polynomial presentation, a `B`-linear form valued in any commutative `B`-algebra
is realized in the stabilized atlas precisely when
its restriction to the old negative summand is realized in the old atlas.
The proof uses `cone_translation_stability` to realize the extra values. -/
public theorem atlas_iff
    (poly : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (a : AcyclicStabilization F G c μ) (l : (Fin G.negativeRank → B) →ₗ[B] D) :
    (∃ x : AtlasPoint G D, coordinates G D x = l) ↔
      ∃ y : AtlasPoint F D, coordinates F D y =
        l ∘ₗ a.negativeIso.symm.toLinearMap ∘ₗ LinearMap.inl B _ _ := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h, v, hv⟩ := decompose x
    let z := v ∘ₗ a.zeroIso.symm.toLinearMap
    let t := z ∘ₗ LinearMap.inl B _ _
    let w := z ∘ₗ LinearMap.inr B _ _
    have e : v = t.coprod w ∘ₗ a.zeroIso.toLinearMap := by
      rw [show t.coprod w = z from LinearMap.coprod_comp_inl_inr z]
      apply LinearMap.ext
      intro u
      simp [z]
    obtain ⟨y, hy⟩ := realize (F := F) poly h t
    refine ⟨y, ?_⟩
    rw [hy, hv, e, block a]
    apply LinearMap.ext
    intro u
    simp [LinearMap.coprod_apply]
  · rintro ⟨y, hy⟩
    obtain ⟨h, t, ht⟩ := decompose y
    let z := l ∘ₗ a.negativeIso.symm.toLinearMap
    let w := z ∘ₗ LinearMap.inr B _ _
    have hz : (value F h t).coprod w = z := by
      rw [← ht, hy, ← LinearMap.comp_assoc]
      exact LinearMap.coprod_comp_inl_inr z
    obtain ⟨x, hx⟩ := realize (F := G) poly h (t.coprod
      (w - (h.toLinearMap ∘ₗ normalCotangent P ∘ₗ μ)) ∘ₗ a.zeroIso.toLinearMap)
    refine ⟨x, ?_⟩
    rw [hx, block a, add_sub_cancel, hz]
    apply LinearMap.ext
    intro u
    simp [z]

end MathlibExt.AlgebraicGeometry.POTCylinder
