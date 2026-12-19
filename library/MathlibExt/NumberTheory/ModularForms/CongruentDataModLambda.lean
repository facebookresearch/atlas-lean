/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationModLambda

/-!
# Eigenforms modulo `λ` with congruent eigenvalues have the same representations modulo `λ`

* `MetaMathlibExt.DeligneSerre67.congruent_data_properties`: Deligne–Serre's reduction §6.8, for
  two data over local subrings `O ⊆ O'` of `ℂ` with `𝔪' ∩ O = 𝔪`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

open CongruentForms

-- The absolute Galois group of `ℚ`, with its Krull topology.
local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

variable {O : Subring ℂ} [IsLocalRing O] {N ℓ : ℕ}

-- A datum over `O` is a datum over a larger `O'` with `𝔪' ∩ O = 𝔪`.
theorem isDatum_map {O' : Subring ℂ} [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) {k : ℕ} {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) (k : ℤ)} {a : ℕ → IsLocalRing.ResidueField O}
    (hD : IsDatum O N ℓ k ε f a) :
    have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
    IsDatum O' N ℓ k ε f (IsLocalRing.ResidueField.map (Subring.inclusion hO) ∘ a) := by
  have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
  obtain ⟨hk, hε, hf, hint, ⟨n, hn⟩, heig⟩ := hD
  refine ⟨hk, fun d ↦ hO (hε d), hf, fun n ↦ hO (hint n), ⟨n, fun ⟨m, hm', hmc⟩ ↦ hn ?_⟩,
    fun p hp hpN n ↦ ?_⟩
  · refine ⟨⟨qCoeff f n, hint n⟩, ?_, rfl⟩
    rw [← hm, Ideal.mem_comap]
    convert hm' using 1
    exact Subtype.ext hmc.symm
  · obtain ⟨y, z, hy, hz, hyz⟩ := heig p hp hpN n
    refine ⟨Subring.inclusion hO y, Subring.inclusion hO z, hy, hz, ?_⟩
    rw [← IsLocalRing.ResidueField.map_residue, ← IsLocalRing.ResidueField.map_residue, hyz,
      map_mul, Function.comp_apply]

-- For a character `ε` with values in `O`, the field `k_f` over a larger `O'` with `𝔪' ∩ O = 𝔪` is
-- the image of the one over `O`.
theorem kf_map {O' : Subring ℂ} [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) {ε : DirichletCharacter ℂ N} (hε : ∀ d, ε d ∈ O)
    {a : ℕ → IsLocalRing.ResidueField O} :
    have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
    (kf O N ℓ ε a).map (IsLocalRing.ResidueField.map (Subring.inclusion hO)) =
      kf O' N ℓ ε (IsLocalRing.ResidueField.map (Subring.inclusion hO) ∘ a) := by
  have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
  simp only [kf]
  rw [RingHom.map_field_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨x, ⟨p, hp, hpN, rfl | ⟨y, hy, rfl⟩⟩, rfl⟩
    · exact ⟨p, hp, hpN, Or.inl rfl⟩
    · exact ⟨p, hp, hpN, Or.inr ⟨Subring.inclusion hO y, hy,
        (IsLocalRing.ResidueField.map_residue _ _).symm⟩⟩
  · rintro ⟨p, hp, hpN, rfl | ⟨y, hy, rfl⟩⟩
    · exact ⟨a p, ⟨p, hp, hpN, Or.inl rfl⟩, rfl⟩
    · refine ⟨IsLocalRing.residue O ⟨ε (p : ZMod N), hε _⟩,
        ⟨p, hp, hpN, Or.inr ⟨_, rfl, rfl⟩⟩, ?_⟩
      rw [IsLocalRing.ResidueField.map_residue]
      congr 1
      exact Subtype.ext hy.symm

-- For a character `ε` with values in `O`, attachedness over `O` is attachedness over a larger `O'`
-- with `𝔪' ∩ O = 𝔪`, through the embedding of residue fields.
theorem isAttached_map_iff {O' : Subring ℂ} [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) {k : ℕ} {ε : DirichletCharacter ℂ N} (hε : ∀ d, ε d ∈ O)
    {a : ℕ → IsLocalRing.ResidueField O} {F : Type*} [Field F] (ρ : GQ →* GL (Fin 2) F)
    (ι : F →+* IsLocalRing.ResidueField O) :
    have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
    IsAttached O N ℓ k ε a ρ ι ↔ IsAttached O' N ℓ k ε
      (IsLocalRing.ResidueField.map (Subring.inclusion hO) ∘ a) ρ
      ((IsLocalRing.ResidueField.map (Subring.inclusion hO)).comp ι) := by
  have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
  set R := IsLocalRing.ResidueField.map (Subring.inclusion hO)
  have hR : Function.Injective R := R.injective
  have hkf : (kf O' N ℓ ε (R ∘ a) : Set _) = R '' kf O N ℓ ε a := by
    rw [← kf_map hO hm hε, Subfield.coe_map]
  unfold IsAttached
  refine and_congr ?_ (and_congr_right' (and_congr_right' (forall_congr' fun p ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun 𝔭 ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ and_congr_right' (forall_congr' fun σ ↦ forall_congr' fun _ ↦ ?_))))
  · rw [RingHom.coe_comp, Set.range_comp, hkf]
    exact (Set.image_injective.mpr hR).eq_iff.symm
  · rw [RingHom.comp_apply, Function.comp_apply, hR.eq_iff]
    refine and_congr_right' ⟨fun ⟨y, hy, hdet⟩ ↦ ⟨Subring.inclusion hO y, hy, ?_⟩,
      fun ⟨y, hy, hdet⟩ ↦ ⟨⟨_, mem_e hε p⟩, rfl, ?_⟩⟩
    · rw [RingHom.comp_apply, hdet, IsLocalRing.ResidueField.map_residue]
    · apply hR
      rw [IsLocalRing.ResidueField.map_residue, ← RingHom.comp_apply, hdet]
      congr 1
      exact Subtype.ext hy

/-- **Eigenforms modulo `λ` with congruent eigenvalues have the same representations modulo `λ`**
(Deligne–Serre, §6.8). Let `N` be a natural number (`N ≥ 1` in the source; the theorem does not
assume it) and let `ℓ` be a prime. A datum `(O, k, ε, f, (a_p))` in the local-ring sense
(`IsDatum`) consists of a local subring `O ⊂ ℂ` with maximal ideal `𝔪`, an integer
`k ≥ 1`, a Dirichlet character `ε` mod `N` with values in `O`, a modular form `f` of type
`(k, ε)` on `Γ₀(N)` with coefficients in `O` and `f ≢ 0 (mod 𝔪)`, and `a_p` in the residue field
`k_λ` with
`f|T_p ≡ a_p f (mod 𝔪)` for every prime `p ∤ Nℓ` (formula (1.6.1)). Let `k_f ⊆ k_λ` be the subfield
generated by the `a_p` and the reductions of the `ε(p)`, `p ∤ Nℓ` (`kf`). A representation
`ρ : Gal(ℚ̄/ℚ) → GL₂(F)`, with `ι : F → k_λ` identifying `F` with `k_f`, is attached to the datum
(`IsAttached`) if it is semisimple, continuous for the discrete topology of `F` (its kernel is
open), unramified outside `Nℓ`, and for every prime `p ∤ Nℓ` its arithmetic Frobenius elements have
trace `a_p` and determinant the reduction of `ε(p) p^(k-1)`, with unramified and Frobenius as in
`ModularForm.exists_galoisRep_trace_det_frob_of_weight_one`. For a number field `K` containing the
coefficients of `f` and the values of `ε`, a finite place `λ` of `K` above `ℓ` and `O` the
valuation ring of `λ`, these are the data and representations of Théorème 6.7; for a general local
subring the coefficients of `f` need not lie in a number field.

Assume `ℓ ∈ 𝔪`, a hypothesis of the theorem separate from the datum. Let `(O, k, ε, f, (a_p))` and
`(O', k', ε', f', (a'_p))` be two data with `O ⊆ O'` and `𝔪' ∩ O = 𝔪` (so `k_λ ⊆ k_λ'` through
`R`).
1. If `R(a_p) = a'_p` and `ε(p) p^(k-1) ≡ ε'(p) p^(k'-1) (mod 𝔪')` for every prime `p ∤ Nℓ`, then
   `k_f = k_f'` inside `k_λ'`, and `ρ` is attached to the first datum (through `ι`) if and only if
   it is attached to the second (through `R ∘ ι`).
2. If `ε = ε'` and `k ≡ k' (mod ℓ - 1)`, then `ε(p) p^(k-1) ≡ ε'(p) p^(k'-1) (mod 𝔪')` for every
   prime `p ∤ Nℓ`.
3. If `ε(p) p^(k-1) ≡ ε'(p) p^(k'-1) (mod 𝔪')` for every prime `p ∤ Nℓ`, then every modular form
   `f''` of type `(k', ε')` with `f ≡ f'' (mod 𝔪')` gives a datum `(O', k', ε', f'', (R(a_p)))`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §6.8, p. 522, with Théorème 6.7, pp. 521–522. -/
theorem congruent_data_properties (hℓp : ℓ.Prime) (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O)
    {O' : Subring ℂ} [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O)
    {k k' : ℕ} {ε ε' : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) (k : ℤ)}
    {f' : ModularForm (Gamma1 N) (k' : ℤ)} {a : ℕ → IsLocalRing.ResidueField O}
    {a' : ℕ → IsLocalRing.ResidueField O'} (hD : IsDatum O N ℓ k ε f a)
    (hD' : IsDatum O' N ℓ k' ε' f' a') :
    have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
    ((∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        IsLocalRing.ResidueField.map (Subring.inclusion hO) (a p) = a' p) →
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        InMax O' (ε (p : ZMod N) * (p : ℂ) ^ (k - 1) - ε' (p : ZMod N) * (p : ℂ) ^ (k' - 1))) →
      (kf O N ℓ ε a).map (IsLocalRing.ResidueField.map (Subring.inclusion hO)) =
        kf O' N ℓ ε' a' ∧
      ∀ {F : Type*} [Field F] (ρ : GQ →* GL (Fin 2) F) (ι : F →+* IsLocalRing.ResidueField O),
        IsAttached O N ℓ k ε a ρ ι ↔ IsAttached O' N ℓ k' ε' a' ρ
          ((IsLocalRing.ResidueField.map (Subring.inclusion hO)).comp ι)) ∧
    (ε = ε' → k ≡ k' [MOD ℓ - 1] → ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      InMax O' (ε (p : ZMod N) * (p : ℂ) ^ (k - 1) - ε' (p : ZMod N) * (p : ℂ) ^ (k' - 1))) ∧
    ((∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        InMax O' (ε (p : ZMod N) * (p : ℂ) ^ (k - 1) - ε' (p : ZMod N) * (p : ℂ) ^ (k' - 1))) →
      ∀ f'' : ModularForm (Gamma1 N) (k' : ℤ), ModularForm.HasNebentypus ε' f'' →
        (∀ n, InMax O' (qCoeff f n - qCoeff f'' n)) →
        IsDatum O' N ℓ k' ε' f''
          (IsLocalRing.ResidueField.map (Subring.inclusion hO) ∘ a)) := by
  have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
  have hDm := isDatum_map hO hm hD
  have hℓ' : (ℓ : O') ∈ IsLocalRing.maximalIdeal O' := by
    rw [← hm, Ideal.mem_comap, map_natCast] at hℓ
    exact hℓ
  refine ⟨fun ha he ↦ ?_, fun hεε hkk p hp hpN ↦ ?_, fun he f'' hf'' hcong ↦ ?_⟩
  · obtain ⟨hkf, hatt⟩ := kf_eq_and_isAttached_iff hℓ' hDm.2.1 hD'.2.1 ha he
    refine ⟨?_, fun ρ ι ↦ (isAttached_map_iff hO hm hD.2.1 ρ ι).trans (hatt ρ _)⟩
    rw [← hkf]
    exact kf_map hO hm hD.2.1
  · subst hεε
    exact inMax_e_sub_e hℓp hℓ' hD.1 hD'.1 hkk hDm.2.1 hp hpN
  · exact isDatum_of_congruent hDm hD'.1 hD'.2.1 hf'' hcong he

end MetaMathlibExt.DeligneSerre67
