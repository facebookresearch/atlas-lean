/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PermExotic
import Mathlib.Tactic.Group

/-!
# Endomorphisms of the commutator subgroup of the braid group

## Main statements

* `GHom.trivial_of_pure`: on at least five strands, the braids of exponent sum zero have no
  nontrivial homomorphism to a pure braid group.
* `GHom.exists_aut`: on at least five strands, a nontrivial endomorphism of the group of braids of
  exponent sum zero is the restriction of an automorphism of the braid group.
* `commutator_endomorphism_bijective`: on at least five strands, a nontrivial endomorphism of the
  commutator subgroup of the braid group is bijective.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

/-! ### Homomorphisms to free groups and to pure braid groups -/

/- On at least five strands, the braids of exponent sum zero have no nontrivial homomorphism to a
free group. -/
theorem GHom.trivial_of_free {m : ℕ} (hm : 4 ≤ m) {F : Type*} [Group F] [IsFreeGroup F]
    {χ : Br m → F} (hχ : GHom m χ) : ∀ g ∈ Ga m, χ g = 1 := by
  classical
  -- the image is a free group
  let R : Subgroup F :=
    { carrier := {u | ∃ g ∈ Ga m, χ g = u}
      one_mem' := ⟨1, one_mem _, hχ.one⟩
      mul_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g * g', mul_mem hg hg', hχ.mul hg hg'⟩
      inv_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g⁻¹, inv_mem hg, hχ.inv hg⟩ }
  have hR : IsFreeGroup R := Subgroup.isFreeGroupOfIsFreeGroup R
  -- its generators all have exponent sum one
  let f : R →* Multiplicative ℤ := IsFreeGroup.lift fun _ => Multiplicative.ofAdd 1
  let κ : Br m → Multiplicative ℤ := fun g => if hg : g ∈ Ga m then f ⟨χ g, g, hg, rfl⟩ else 1
  have hκ : GHom m κ := ⟨fun {g g'} hg hg' => by
    simp only [κ]
    rw [dite_eq_left hg, dite_eq_left hg', dite_eq_left (mul_mem hg hg'), ← map_mul]
    congr 1
    exact Subtype.ext (hχ.mul hg hg')⟩
  have h1 := hκ.trivial_of_commute hm (fun _ _ _ _ => Commute.all _ _)
  have h2 : ∀ u : R, f u = 1 := by
    rintro ⟨_, g, hg, rfl⟩
    have h3 := h1 g hg
    simp only [κ] at h3
    rwa [dite_eq_left hg] at h3
  have hE : IsEmpty (IsFreeGroup.Generators R) := ⟨fun x => by
    have h3 := h2 (IsFreeGroup.of x)
    simp only [f, IsFreeGroup.lift_of] at h3
    exact absurd (Multiplicative.ofAdd.injective h3) one_ne_zero⟩
  have hS : Subsingleton R := (IsFreeGroup.toFreeGroup R).toEquiv.subsingleton
  intro g hg
  exact congrArg Subtype.val (Subsingleton.elim (⟨χ g, g, hg, rfl⟩ : R) 1)

/- On at least five strands, the braids of exponent sum zero have no nontrivial homomorphism to pure
braids. -/
theorem GHom.trivial_of_pure {m : ℕ} (hm : 4 ≤ m) : ∀ {j : ℕ} {χ : Br m → Br j}, GHom m χ →
    (∀ g ∈ Ga m, χ g ∈ Pu j) → ∀ g ∈ Ga m, χ g = 1
  | 0, _, _, _ => fun _ _ => eq_one_of_zero _
  | j + 1, χ, hχ, hP => by
    classical
    have h1 : GHom m (fun g => del j 0 (χ g)) :=
      ⟨fun hg hg' => by rw [hχ.mul hg hg', del_mul_pure (hP _ hg)]⟩
    have h2 := h1.trivial_of_pure hm fun g hg => del_mem (Nat.zero_le _) (hP g hg)
    have hF := Uk_isFree (m := j) (j := 0) (Nat.zero_le _)
    let κ : Br m → Uk j 0 := fun g => if hg : g ∈ Ga m then ⟨χ g, hP g hg, h2 g hg⟩ else 1
    have hκ : GHom m κ := ⟨fun {g g'} hg hg' => by
      simp only [κ]
      rw [dite_eq_left hg, dite_eq_left hg', dite_eq_left (mul_mem hg hg')]
      exact Subtype.ext (hχ.mul hg hg')⟩
    intro g hg
    have h3 := hκ.trivial_of_free hm g hg
    simp only [κ] at h3
    rw [dite_eq_left hg] at h3
    exact congrArg Subtype.val h3

/-! ### The classification -/

theorem nu_eq_of_nuF {m : ℕ} {g g' : Br m} (h : nuF m g = nuF m g') : nu m g = nu m g' := by
  rw [nu_eq_strand, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

/- **Classification.** A nontrivial endomorphism of the group of braids of exponent sum zero, on at
least five strands, is the restriction of an automorphism of the braid group. -/
theorem GHom.exists_aut {m : ℕ} (hm : 4 ≤ m) {φ : Br m → Br m} (hφ : GHom m φ)
    (hG : ∀ g ∈ Ga m, φ g ∈ Ga m) (hnt : ¬ ∀ g ∈ Ga m, φ g = 1) :
    ∃ θ : Br m ≃* Br m, (∀ x ∈ Ga m, φ x = θ x) ∧ ∀ x, θ x ∈ Ga m ↔ x ∈ Ga m := by
  have hh : GHom m (fun g => nuF m (φ g)) := ⟨fun hg hg' => by rw [hφ.mul hg hg', map_mul]⟩
  have hnt' : ¬ ∀ g ∈ Ga m, nuF m (φ g) = 1 := fun h =>
    hnt (hφ.trivial_of_pure hm fun g hg => nuF_eq_one.1 (h g hg))
  have hcard : Nat.card (Fin (m + 1)) = m + 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases hh.standard_or_exotic hm hcard hnt' with ⟨f, hf⟩ | ⟨rfl, hA⟩
  · obtain ⟨b, hb⟩ := nuF_surjective m f⁻¹
    have hψ : GEnd m (fun g => b * φ g * b⁻¹) := by
      refine ⟨⟨fun hg hg' => ?_⟩, fun {g} hg => nu_eq_of_nuF ?_,
        fun hg => (conj_mem_Ga b).2 (hG _ hg)⟩
      · rw [hφ.mul hg hg']; group
      · rw [map_mul, map_mul, map_inv, hb, inv_inv]
        ext j
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf g hg]
        simp
    obtain ⟨θ, h1, h2⟩ := hψ.exists_aut hm
    refine ⟨θ.trans (MulAut.conj b⁻¹), fun x hx => ?_, fun x => ?_⟩
    · rw [MulEquiv.trans_apply, ← h1 x hx, MulAut.conj_apply]; group
    · rw [MulEquiv.trans_apply, MulAut.conj_apply, conj_mem_Ga, h2]
  · refine (hφ.not_exotic hG (fun g hg hg' => ?_) fun x hx h => ?_).elim
    · exact nuF_eq_one.1
        (hh.trivial_on_pure hm (sq_eq_one_aux 5 hm _ (by rw [hcard]) _ hh).1 g hg hg')
    · exact hA ⟨x, Nat.lt_succ_of_le hx⟩ (Fin.ext ((nuF_val _ _).trans h))

/- **Endomorphisms of the braid commutator subgroup.** On at least five strands, every nontrivial
endomorphism of the commutator subgroup of the braid group is bijective. -/
theorem commutator_endomorphism_bijective {m : ℕ} (hm : 4 ≤ m)
    (φ : commutator (Br m) →* commutator (Br m)) (hφ : φ ≠ 1) : Function.Bijective φ := by
  classical
  have hmem : ∀ {g}, g ∈ Ga m ↔ g ∈ commutator (Br m) := fun {g} => by rw [commutator_eq_Ga hm]
  let χ : Br m → Br m := fun g => if hg : g ∈ commutator (Br m) then φ ⟨g, hg⟩ else 1
  have hχe : ∀ g (hg : g ∈ commutator (Br m)), χ g = φ ⟨g, hg⟩ := fun g hg => dite_eq_left hg
  have hχ : GHom m χ := ⟨fun {g g'} hg hg' => by
    rw [hχe _ (hmem.1 hg), hχe _ (hmem.1 hg'), hχe _ (hmem.1 (mul_mem hg hg')), ← Subgroup.coe_mul,
      ← map_mul]
    rfl⟩
  obtain ⟨θ, h1, h2⟩ := hχ.exists_aut hm
    (fun g hg => by rw [hχe _ (hmem.1 hg)]; exact hmem.2 (φ _).2)
    (fun h => hφ (MonoidHom.ext fun x => Subtype.ext (by
      rw [← hχe x x.2, h x (hmem.2 x.2)]; rfl)))
  have h3 : ∀ x : commutator (Br m), (φ x : Br m) = θ x := fun x => by
    rw [← h1 x (hmem.2 x.2), hχe x x.2]
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply θ.injective
    rw [← h3, ← h3, hxy]
  · intro y
    have h4 : θ.symm y ∈ commutator (Br m) := by
      rw [← hmem, ← h2, θ.apply_symm_apply]; exact hmem.2 y.2
    exact ⟨⟨_, h4⟩, Subtype.ext (by rw [h3]; exact θ.apply_symm_apply _)⟩

end MathlibExt.GroupTheory.BraidGroup
