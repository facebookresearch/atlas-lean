/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Splitting the symmetric group at a transposition

For `n ≥ 2` and any transposition `τ` in `Equiv.Perm (Fin n)`, the alternating group
`A = alternatingGroup (Fin n)` is normal in `Equiv.Perm (Fin n)`, the two-element subgroup
`T = {1, τ}` satisfies `A * T = univ` and `A ⊓ T = ⊥`, and the map `(σ, t) ↦ σ * t` is a
group isomorphism from the semidirect product `A ⋊[φ] T` (under conjugation) onto
`Equiv.Perm (Fin n)`.
-/

open scoped Pointwise

namespace WantedExt.GroupTheory.AlternatingSwapSplittingWanted

/-- **Splitting the symmetric group at a transposition.**
Let `n ≥ 2` and let `τ` be a transposition in `Equiv.Perm (Fin n)`. The alternating group `A` is
normal in `Equiv.Perm (Fin n)`, and the subgroup `T = {1, τ}` satisfies `A * T = Set.univ` and
`A ⊓ T = ⊥`. For the conjugation action `φ t σ = t * σ * t⁻¹` of `T` on `A`, the map
`(σ, t) ↦ σ * t` is a group isomorphism from `A ⋊[φ] T` to `Equiv.Perm (Fin n)`.

Source: K. Conrad, *Semidirect products* (Theorem 4.1 and Example 4.2, p. 7;
Example 11.3, p. 23) (not read; unverified). -/
public theorem alternatingGroup_semidirectProduct_of_isSwap
    (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    2 ≤ n → τ.IsSwap →
    let A := alternatingGroup (Fin n)
    A.Normal ∧ ∃ T : Subgroup (Equiv.Perm (Fin n)),
      (T : Set _) = {1, τ} ∧ (↑A * ↑T : Set (Equiv.Perm (Fin n))) = Set.univ ∧
        A ⊓ T = ⊥ ∧
      ∃ φ : T →* MulAut A, (∀ (t : T) (σ : A), (φ t σ).val = MulAut.conj t.val σ.val) ∧
        ∃ e : A ⋊[φ] T ≃* Equiv.Perm (Fin n),
          ∀ (σ : A) (t : T), e ⟨σ, t⟩ = σ.val * t.val := by
  intro _ hτ
  let A := alternatingGroup (Fin n)
  have hA_norm : A.Normal := inferInstance
  have hτ_sq : τ * τ = 1 := by
    rcases hτ with ⟨a, b, _, rfl⟩
    exact Equiv.swap_mul_self a b
  have hτ_inv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hτ_sq
  have hτ_sign : Equiv.Perm.sign τ = -1 := hτ.sign_eq
  let T : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {1, τ}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul y)
        · exact Or.inr (mul_one x)
        · exact Or.inl hτ_sq
      inv_mem' := by
        rintro x (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr hτ_inv }
  have hT_coe : (T : Set (Equiv.Perm (Fin n))) = {1, τ} := rfl
  have hAT_mul : (↑A * ↑T : Set (Equiv.Perm (Fin n))) = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
    · exact ⟨g, hg, 1, T.one_mem, mul_one g⟩
    · refine ⟨g * τ, ?_, τ, Or.inr rfl, ?_⟩
      · change Equiv.Perm.sign (g * τ) = 1
        rw [map_mul, hg, hτ_sign]
        simp
      · rw [mul_assoc, hτ_sq, mul_one]
  have hAT_inf : A ⊓ T = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hgA, hgT⟩
    rcases hgT with rfl | rfl
    · exact rfl
    · exfalso
      have h1 : Equiv.Perm.sign g = 1 := hgA
      rw [hτ_sign] at h1
      exact absurd h1 (by decide)
  let φ : T →* MulAut A :=
    { toFun := fun t =>
        { toFun := fun σ =>
            ⟨MulAut.conj t.val σ.val, hA_norm.conj_mem σ.val σ.property t.val⟩
          invFun := fun σ =>
            ⟨MulAut.conj t.val⁻¹ σ.val, hA_norm.conj_mem σ.val σ.property t.val⁻¹⟩
          left_inv := fun σ => Subtype.ext (by simp [MulAut.conj_apply, mul_assoc])
          right_inv := fun σ => Subtype.ext (by simp [MulAut.conj_apply, mul_assoc])
          map_mul' := fun σ₁ σ₂ => Subtype.ext (by simp [MulAut.conj_apply, mul_assoc]) }
      map_one' := MulEquiv.ext fun σ => Subtype.ext (by simp)
      map_mul' := fun t₁ t₂ => MulEquiv.ext fun σ => Subtype.ext (by
        simp [MulAut.conj_apply, mul_assoc]) }
  have hφ : ∀ (t : T) (σ : A), (φ t σ).val = MulAut.conj t.val σ.val := fun _ _ => rfl
  let f : A ⋊[φ] T →* Equiv.Perm (Fin n) :=
    SemidirectProduct.lift A.subtype T.subtype fun t => MonoidHom.ext fun σ => by
      simp [hφ, MulAut.conj_apply]
  have hf_apply : ∀ (σ : A) (t : T), f ⟨σ, t⟩ = σ.val * t.val := fun σ t => by
    have : (⟨σ, t⟩ : A ⋊[φ] T) = SemidirectProduct.inl σ * SemidirectProduct.inr t := by
      ext <;> simp
    rw [this, map_mul]
    simp [f]
  have hf_inj : Function.Injective f := by
    rintro ⟨σ₁, t₁⟩ ⟨σ₂, t₂⟩ h
    rw [hf_apply, hf_apply] at h
    have hmem : σ₂.val⁻¹ * σ₁.val ∈ A ⊓ T := by
      refine ⟨A.mul_mem (A.inv_mem σ₂.property) σ₁.property, ?_⟩
      have heq : σ₂.val⁻¹ * σ₁.val = t₂.val * t₁.val⁻¹ := by
        calc σ₂.val⁻¹ * σ₁.val
            = σ₂.val⁻¹ * (σ₁.val * t₁.val) * t₁.val⁻¹ := by simp [mul_assoc]
          _ = σ₂.val⁻¹ * (σ₂.val * t₂.val) * t₁.val⁻¹ := by rw [h]
          _ = t₂.val * t₁.val⁻¹ := by simp
      rw [heq]
      exact T.mul_mem t₂.property (T.inv_mem t₁.property)
    rw [hAT_inf, Subgroup.mem_bot] at hmem
    have hσ : σ₁ = σ₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
    subst hσ
    have ht : t₁ = t₂ := Subtype.ext (mul_left_cancel h)
    subst ht
    rfl
  have hf_surj : Function.Surjective f := by
    intro g
    have hg : g ∈ (↑A * ↑T : Set (Equiv.Perm (Fin n))) := by rw [hAT_mul]; trivial
    rcases Set.mem_mul.mp hg with ⟨a, ha, t, ht, rfl⟩
    exact ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, hf_apply ⟨a, ha⟩ ⟨t, ht⟩⟩
  let e : A ⋊[φ] T ≃* Equiv.Perm (Fin n) := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact ⟨hA_norm, T, hT_coe, hAT_mul, hAT_inf, φ, hφ, e, fun σ t => hf_apply σ t⟩

end WantedExt.GroupTheory.AlternatingSwapSplittingWanted
