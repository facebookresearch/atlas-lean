/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.InertiaCorrespondence

/-!
# Subgroups of local type

Transfer rigidity of a topological group at a natural number `ℓ` (`IsTransferRigid`) is a property
of its homomorphisms to `ℤ/ℓ` with open kernel. A group is of local type at `ℓ` (`IsLocalType`) when
all its elements are pro-`ℓ`, it is transfer rigid at `ℓ`, and it has a surjective homomorphism to
`ℤ/ℓ × ℤ/ℓ` with open kernel. Being of local type is preserved by topological group isomorphisms.
The proof of Uchida's theorem uses these properties to find decomposition groups inside the absolute
Galois group of a global function field.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

section Group

variable {T T' : Type*} [Group T] [TopologicalSpace T] [Group T'] [TopologicalSpace T']

/-- Transfer rigidity of `T` at `ℓ`: for every homomorphism `χ : T → ℤ/ℓ` with open kernel, every
`g` with `χ g ≠ 1`, every homomorphism `ψ : ker χ → ℤ/ℓ` with open kernel and every `t ∈ ker χ`,
`∏ i < ℓ, ψ (g ^ i * t * (g ^ i)⁻¹) = 1`, with `ℤ/ℓ` written multiplicatively. -/
def IsTransferRigid (ℓ : ℕ) (T : Type*) [Group T] [TopologicalSpace T] : Prop :=
  ∀ χ : T →* Multiplicative (ZMod ℓ), IsOpen (χ.ker : Set T) → ∀ g : T, χ g ≠ 1 →
    ∀ ψ : χ.ker →* Multiplicative (ZMod ℓ), IsOpen (ψ.ker : Set χ.ker) →
      ∀ t : χ.ker, ∏ i ∈ Finset.range ℓ,
        ψ ⟨g ^ i * t * (g ^ i)⁻¹, χ.normal_ker.conj_mem _ t.2 _⟩ = 1

/-- `T` is of local type at `ℓ`: every element of `T` is pro-`ℓ`, `T` is transfer rigid at `ℓ`, and
some surjective homomorphism `T → ℤ/ℓ × ℤ/ℓ` has an open kernel. -/
structure IsLocalType (ℓ : ℕ) (T : Type*) [Group T] [TopologicalSpace T] : Prop where
  proPow : ∀ x : T, IsProPowElement ℓ x
  transferRigid : IsTransferRigid ℓ T
  twoChars : ∃ χ : T →* Multiplicative (ZMod ℓ × ZMod ℓ), IsOpen (χ.ker : Set T) ∧
    Function.Surjective χ

-- Being of local type is preserved by topological group isomorphisms.
theorem IsLocalType.of_mulEquiv {ℓ : ℕ} (e : T ≃* T') (he : IsHomeomorph e)
    (h : IsLocalType ℓ T) : IsLocalType ℓ T' := by
  have hs : Continuous (⇑e.symm) := by
    have : (⇑(he.homeomorph e).symm : T' → T) = ⇑e.symm := by
      funext x
      apply e.injective
      rw [MulEquiv.apply_symm_apply]
      exact (he.homeomorph e).apply_symm_apply x
    rw [← this]
    exact (he.homeomorph e).symm.continuous
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simpa using (h.proPow (e.symm x)).map e.toMonoidHom he.continuous
  · intro χ' hχ' g' hg' ψ' hψ' t'
    set χ : T →* Multiplicative (ZMod ℓ) := χ'.comp e.toMonoidHom
    have hχ : IsOpen (χ.ker : Set T) := hχ'.preimage he.continuous
    let f : χ.ker →* χ'.ker :=
      { toFun := fun x => ⟨e x, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp x.2)⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hf : Continuous f :=
      continuous_induced_rng.2 (he.continuous.comp continuous_subtype_val)
    set ψ : χ.ker →* Multiplicative (ZMod ℓ) := ψ'.comp f
    have hψ : IsOpen (ψ.ker : Set χ.ker) := hψ'.preimage hf
    have ht : e.symm t' ∈ χ.ker := by
      rw [MonoidHom.mem_ker]
      change χ' (e (e.symm t')) = 1
      rw [MulEquiv.apply_symm_apply]
      exact MonoidHom.mem_ker.mp t'.2
    have hg : χ (e.symm g') ≠ 1 := by
      change χ' (e (e.symm g')) ≠ 1
      rwa [MulEquiv.apply_symm_apply]
    have key := h.transferRigid χ hχ (e.symm g') hg ψ hψ ⟨e.symm t', ht⟩
    rw [← key]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [ψ, MonoidHom.coe_comp, Function.comp_apply]
    congr 1
    ext
    simp [f]
  · obtain ⟨χ, hχ, hsurj⟩ := h.twoChars
    refine ⟨χ.comp e.symm.toMonoidHom, hχ.preimage hs, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨e x, by simp⟩

end Group

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
