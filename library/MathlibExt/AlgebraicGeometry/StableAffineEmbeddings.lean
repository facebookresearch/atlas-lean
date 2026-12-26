/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Stable equivalence of affine embeddings

Two closed embeddings of an affine scheme become equivalent under an automorphism
when put in complementary coordinate blocks of the same affine space.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.AffineSpace

universe u

variable {S : Scheme.{u}} {ι κ : Type u}

private noncomputable def coordinateTranslation (p : ι → κ)
    (v : κ → Γ(𝔸(ι; S), ⊤)) : 𝔸(κ; S) ⟶ 𝔸(κ; S) :=
  homOfVector (𝔸(κ; S) ↘ S) (fun j ↦ coord S j + (reindex p S).appTop (v j))

private lemma comp_coordinateTranslation {X : Scheme.{u}} (f : X ⟶ 𝔸(κ; S)) (p : ι → κ)
    (v : κ → Γ(𝔸(ι; S), ⊤)) :
    f ≫ coordinateTranslation p v = homOfVector (f ≫ 𝔸(κ; S) ↘ S)
      (fun j ↦ f.appTop (coord S j) + (f ≫ reindex p S).appTop (v j)) := by
  apply hom_ext
  · simp [coordinateTranslation]
  · intro j
    simp [coordinateTranslation, Scheme.Hom.comp_appTop, -Scheme.Hom.comp_app]

private lemma coordinateTranslation_reindex (p : ι → κ) (v : κ → Γ(𝔸(ι; S), ⊤))
    (hv : ∀ i, v (p i) = 0) : coordinateTranslation p v ≫ reindex p S = reindex p S := by
  apply hom_ext
  · simp [coordinateTranslation]
  · intro i
    simp [coordinateTranslation, Scheme.Hom.comp_appTop, -Scheme.Hom.comp_app, hv]

private lemma coordinateTranslation_comp_neg (p : ι → κ) (v : κ → Γ(𝔸(ι; S), ⊤))
    (hv : ∀ i, v (p i) = 0) : coordinateTranslation p v ≫ coordinateTranslation p (-v) = 𝟙 _ := by
  rw [comp_coordinateTranslation, coordinateTranslation_reindex p v hv]
  apply hom_ext
  · simp [coordinateTranslation]
  · intro j
    simp [coordinateTranslation]

private noncomputable def coordinateTranslationIso (p : ι → κ) (v : κ → Γ(𝔸(ι; S), ⊤))
    (hv : ∀ i, v (p i) = 0) : 𝔸(κ; S) ≅ 𝔸(κ; S) where
  hom := coordinateTranslation p v
  inv := coordinateTranslation p (-v)
  hom_inv_id := coordinateTranslation_comp_neg p v hv
  inv_hom_id := by
    simpa only [neg_neg] using coordinateTranslation_comp_neg p (-v) (by simp [hv])

/-- Let `X` be an affine scheme over a field `k`, with closed `k`-immersions `i₁` and `i₂`
into affine spaces of dimensions `n` and `m`. There is an automorphism of affine `(n + m)`-space
sending the embedding with coordinates `(i₁, 0)` to the one with coordinates `(0, i₂)`.
Affineness of `X` also follows from either closed immersion.

Source: [J. Kollár, *Resolution of singularities – Seattle lecture*
(Lemma 39, p. 27)][kollar2005seattle] (not read; unverified). -/
theorem exists_iso_stabilized_closed_embeddings
    {k : Type u} [Field k] {X : Scheme.{u}} [_hX : IsAffine X] [X.Over (Spec (.of k))]
    {n m : ℕ} (i₁ : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
    (i₂ : X ⟶ 𝔸(ULift.{u} (Fin m); Spec (.of k)))
    [i₁.IsOver (Spec (.of k))] [i₂.IsOver (Spec (.of k))]
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] :
    let S := Spec (.of k)
    let A := 𝔸(ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m); S)
    ∃ φ : A ≅ A,
      homOfVector (X ↘ S) (Sum.elim (i₁.appTop ∘ coord S) 0) ≫ φ.hom =
        homOfVector (X ↘ S) (Sum.elim 0 (i₂.appTop ∘ coord S)) := by
  intro S A
  let c₁ := i₁.appTop ∘ coord S
  let c₂ := i₂.appTop ∘ coord S
  let l : X ⟶ A := homOfVector (X ↘ S) (Sum.elim c₁ 0)
  let r : X ⟶ A := homOfVector (X ↘ S) (Sum.elim 0 c₂)
  let b : X ⟶ A := homOfVector (X ↘ S) (Sum.elim c₁ c₂)
  choose w₁ hw₁ using fun j ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine i₂).2 (c₁ j)
  choose w₂ hw₂ using fun j ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine i₁).2 (c₂ j)
  let v₁ := Sum.elim w₁ (0 : ULift.{u} (Fin m) → Γ(𝔸(ULift.{u} (Fin m); S), ⊤))
  let v₂ := Sum.elim (0 : ULift.{u} (Fin n) → Γ(𝔸(ULift.{u} (Fin n); S), ⊤)) w₂
  let e₁ : A ≅ A := coordinateTranslationIso Sum.inr v₁ (by simp [v₁])
  let e₂ : A ≅ A := coordinateTranslationIso Sum.inl v₂ (by simp [v₂])
  have hl : l ≫ reindex Sum.inl S = i₁ := by
    apply hom_ext
    · simp [l]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord]
      exact homOfVector_appTop_coord (X ↘ S) (Sum.elim (β := ULift.{u} (Fin m)) c₁ 0) (.inl j)
  have hr : r ≫ reindex Sum.inr S = i₂ := by
    apply hom_ext
    · simp [r]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord]
      exact homOfVector_appTop_coord (X ↘ S) (Sum.elim (α := ULift.{u} (Fin n)) 0 c₂) (.inr j)
  have hleft : l ≫ e₂.hom = b := by
    change l ≫ coordinateTranslation Sum.inl v₂ = b
    rw [comp_coordinateTranslation, hl]
    apply hom_ext
    · simp [l, b]
    · intro j
      cases j <;> simp [l, b, v₂, hw₂]
  have hright : r ≫ e₁.hom = b := by
    change r ≫ coordinateTranslation Sum.inr v₁ = b
    rw [comp_coordinateTranslation, hr]
    apply hom_ext
    · simp [r, b]
    · intro j
      cases j <;> simp [r, b, v₁, hw₁]
  refine ⟨e₂ ≪≫ e₁.symm, ?_⟩
  change l ≫ e₂.hom ≫ e₁.inv = r
  rw [← Category.assoc, hleft, ← hright, Category.assoc, e₁.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.AffineSpace
