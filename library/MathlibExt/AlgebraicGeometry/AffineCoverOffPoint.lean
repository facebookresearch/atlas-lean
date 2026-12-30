/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Noetherian

import Mathlib.Tactic

/-!
# Affine covers near a fibre of a universally closed morphism

Let `f : X ⟶ S` be a universally closed morphism of schemes with `X` Noetherian, and `U` an open
subset of `X` that contains every point of the fibre over a point `t` of `S`, except at most one.
Then the inverse image of a small affine neighbourhood of `t` has a finite affine cover whose
members meet each other inside `U`.

## Main results

* `AlgebraicGeometry.exists_affine_cover_of_subsingleton_fibre_diff`
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Let `f : X ⟶ S` be a universally closed morphism of schemes with `X` Noetherian, `t` a point of
an open subset `V₀` of `S`, and `U b` a family of open subsets that cover `X`. Suppose that at most
one point of the fibre over `t` is not in `U b₀`. Then `t` has an affine open neighbourhood `V ≤ V₀`
whose inverse image is the union of a finite family `W` of affine open subsets such that each `W i`
is contained in some `U b` and `W i ⊓ W j ≤ U b₀` for `i ≠ j`. -/
theorem exists_affine_cover_of_subsingleton_fibre_diff [UniversallyClosed f] [IsNoetherian X]
    {t : S} {V₀ : S.Opens} (ht : t ∈ V₀) {B : Type*} (U : B → X.Opens) (hU : ∀ x, ∃ b, x ∈ U b)
    (b₀ : B) (h : {x : X | f x = t ∧ x ∉ U b₀}.Subsingleton) :
    ∃ (V : S.Opens) (ι : Type u) (W : ι → X.Opens), Finite ι ∧ t ∈ V ∧ V ≤ V₀ ∧ IsAffineOpen V ∧
      ⨆ i, W i = f ⁻¹ᵁ V ∧ (∀ i, IsAffineOpen (W i)) ∧ (∀ i, ∃ b, W i ≤ U b) ∧
      ∀ i j, i ≠ j → W i ⊓ W j ≤ U b₀ := by
  obtain ⟨V₁, hV₁, htV₁, hV₁₀⟩ := exists_isAffineOpen_mem_and_subset ht
  -- an affine open subset that contains the missing point of the fibre
  obtain ⟨W₀, hW₀, hW₀V₁, ⟨b₁, hb₁⟩, hW₀t⟩ : ∃ W₀ : X.Opens, IsAffineOpen W₀ ∧ W₀ ≤ f ⁻¹ᵁ V₁ ∧
      (∃ b, W₀ ≤ U b) ∧ ∀ x, f x = t → x ∉ U b₀ → x ∈ W₀ := by
    by_cases hne : ∃ x, f x = t ∧ x ∉ U b₀
    · obtain ⟨x, hx, hx'⟩ := hne
      obtain ⟨b, hb⟩ := hU x
      have hxV : x ∈ f ⁻¹ᵁ V₁ ⊓ U b := ⟨by change f x ∈ V₁; rwa [hx], hb⟩
      obtain ⟨W₀, hW₀, hxW₀, hle⟩ := exists_isAffineOpen_mem_and_subset hxV
      exact ⟨W₀, hW₀, fun y hy ↦ (hle hy).1, ⟨b, fun y hy ↦ (hle hy).2⟩,
        fun y hy hy' ↦ h ⟨hx, hx'⟩ ⟨hy, hy'⟩ ▸ hxW₀⟩
    · exact ⟨⊥, isAffineOpen_bot X, bot_le, ⟨b₀, bot_le⟩, fun x hx hx' ↦ absurd ⟨x, hx, hx'⟩ hne⟩
  -- the points outside `U b₀` and `W₀` do not map to `t`
  let K : Set X := ((U b₀ ⊔ W₀ : X.Opens) : Set X)ᶜ
  have hK : IsClosed (f '' K) := f.isClosedMap _ (U b₀ ⊔ W₀).isOpen.isClosed_compl
  let V₂ : S.Opens := ⟨(f '' K)ᶜ, hK.isOpen_compl⟩
  have htV₂ : t ∈ V₂ := by
    rintro ⟨x, hx, hxt⟩
    by_cases hx' : x ∈ U b₀
    · exact hx (Or.inl hx')
    · exact hx (Or.inr (hW₀t x hxt hx'))
  obtain ⟨g, hg, htg⟩ := hV₁.exists_basicOpen_le ⟨t, htV₂⟩ htV₁
  let V : S.Opens := S.basicOpen g
  have hVV₁ : V ≤ V₁ := S.basicOpen_le g
  have hcov : f ⁻¹ᵁ V ≤ U b₀ ⊔ W₀ := fun x hx ↦ by
    by_contra hx'
    exact hg hx ⟨x, hx', rfl⟩
  let W₁ : X.Opens := W₀ ⊓ f ⁻¹ᵁ V
  have hW₁ : IsAffineOpen W₁ := by
    have h1 := hW₀.basicOpen (f.appLE V₁ W₀ hW₀V₁ g)
    rwa [Scheme.basicOpen_appLE] at h1
  -- cover the part of the inverse image of `V` in `U b₀`
  obtain ⟨I, hI, hIU⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := U b₀ ⊓ f ⁻¹ᵁ V)).mp
    (NoetherianSpace.isCompact _)
  have := hI.to_subtype
  have hIU' : ∀ i : I, (i.1 : X.Opens) ≤ U b₀ ⊓ f ⁻¹ᵁ V := fun i ↦
    hIU ▸ le_iSup₂_of_le i.1 i.2 le_rfl
  let W : Option I → X.Opens := fun o ↦ o.elim W₁ fun i ↦ i.1
  refine ⟨V, Option I, W, inferInstance, htg, hVV₁.trans hV₁₀, hV₁.basicOpen g, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (iSup_le ?_) fun x hx ↦ ?_
    · rintro (_ | i)
      · exact inf_le_right
      · exact (hIU' i).trans inf_le_right
    · obtain hx' | hx' := hcov hx
      · have h1 : x ∈ ⨆ i ∈ I, (i : X.Opens) := hIU ▸ ⟨hx', hx⟩
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h1
        obtain ⟨hi, hxi⟩ := Opens.mem_iSup.mp hi
        exact Opens.mem_iSup.mpr ⟨some ⟨i, hi⟩, hxi⟩
      · exact Opens.mem_iSup.mpr ⟨none, hx', hx⟩
  · rintro (_ | i)
    · exact hW₁
    · exact i.1.2
  · rintro (_ | i)
    · exact ⟨b₁, inf_le_left.trans hb₁⟩
    · exact ⟨b₀, (hIU' i).trans inf_le_left⟩
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact inf_le_right.trans ((hIU' j).trans inf_le_left)
    · exact inf_le_left.trans ((hIU' i).trans inf_le_left)
    · exact inf_le_left.trans ((hIU' i).trans inf_le_left)

end AlgebraicGeometry
