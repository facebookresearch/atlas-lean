/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Norm

/-!
# Subfields and stabilizers of primes
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset IntermediateField
open scoped Pointwise

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [NumberField K]
  [NumberField L] [NumberField M]

abbrev Split (L : Type) [Field L] [NumberField L] [Algebra K L] (v : PrimeAt K) : Prop :=
  #(fibre L v) = finrank K L

theorem split_iff [IsGalois K L] (w : PrimeAt L) :
    Split L (below K w) ↔ MulAction.stabilizer Gal(L/K) w.asIdeal = ⊥ := by
  have he := fibre_stabilizer (K := K) w
  rw [← Subgroup.card_eq_one]
  constructor
  · intro hs
    unfold Split at hs
    rw [hs] at he
    exact Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L)) (by rwa [mul_one])
  · intro hs
    rwa [hs, mul_one] at he

theorem split_ram [IsGalois K L] (w : PrimeAt L) (hs : Split L (below K w)) : ram K w = 1 := by
  rw [ram, ram_eq_card, Subgroup.card_eq_one]
  exact eq_bot_iff.mpr ((Ideal.inertia_le_stabilizer _).trans ((split_iff w).mp hs).le)

theorem dyadic_over (K : Type) [Field K] [NumberField K] [Algebra K L] (w : PrimeAt L)
    (h : Dyadic w) : Dyadic (below K w) := by
  by_contra hn
  unfold Dyadic at h
  rw [val_two K, not_dyadic hn, one_pow] at h
  exact lt_irrefl _ h

theorem dyadic_up [IsGalois K L] (hd : DyadicSplit K)
    (hs : ∀ v : PrimeAt K, Dyadic v → Split L v) : DyadicSplit L := by
  intro w hw
  have h := dyadic_over K w hw
  have hy := hs _ h
  rw [val_two K, split_ram w hy, pow_one, norm_res_of_split _ _ rfl hy]
  exact hd _ h

theorem exists_quadratic [IsGalois K L] (hp : IsPGroup 2 Gal(L/K)) (h : finrank K L ≠ 1) :
    ∃ M : IntermediateField K L, finrank K M = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  rw [IsGalois.card_aut_eq_finrank] at hn
  cases n with
  | zero => exact (h hn).elim
  | succ n =>
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(L/K)) 2 (n := n)
      (by rw [IsGalois.card_aut_eq_finrank, hn]; exact pow_dvd_pow 2 (Nat.le_succ n))
    refine ⟨fixedField H, ?_⟩
    have he := finrank_mul_finrank K (fixedField H) L
    rw [finrank_fixedField_eq_card, hH, hn, pow_succ'] at he
    exact Nat.eq_of_mul_eq_mul_right (by positivity) he

section Extension

variable [Algebra K M] [Algebra M L] [IsScalarTower K M L]

omit [NumberField L] in
theorem below_below (K M : Type) [Field K] [Field M]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (w : PrimeAt L) :
    below K (below M w) = below K w := HeightOneSpectrum.ext (Ideal.under_under _)

omit [NumberField K] [NumberField M] [NumberField L] in
theorem incl_incl (x : Kˣ) : incl M L (incl K M x) = incl K L x := by
  exact _root_.Units.ext (IsScalarTower.algebraMap_apply K M L (x : K)).symm

theorem ram_trans (w : PrimeAt L) : ram K w = ram M w * ram K (below M w) := by
  obtain ⟨x, hx⟩ := exists_ord_eq (below K w) 1
  have he := congrArg (ord w) (incl_incl (L := L) (M := M) x)
  rw [ord_incl, ord_incl, ord_incl, below_below, hx, mul_one, mul_one] at he
  exact_mod_cast he.symm

theorem ram_left (he : ∀ w : PrimeAt L, ram K w = 1) (v : PrimeAt M) : ram K v = 1 := by
  obtain ⟨w, rfl⟩ := exists_fibre L v
  exact Nat.eq_one_of_mul_eq_one_left ((ram_trans (K := K) (M := M) w).symm.trans (he w))

theorem ram_right (he : ∀ w : PrimeAt L, ram K w = 1) (w : PrimeAt L) : ram M w = 1 :=
  Nat.eq_one_of_mul_eq_one_right ((ram_trans (K := K) (M := M) w).symm.trans (he w))

abbrev subAut (K M L : Type) [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
    [Algebra M L] [IsScalarTower K M L] : Gal(L/M) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K

omit [NumberField K] [NumberField M] [NumberField L] in
theorem subAut_inj : Function.Injective (subAut K M L) := AlgEquiv.restrictScalarsHom_injective K

omit [NumberField K] [NumberField M] [NumberField L] in
theorem subAut_stab (g : Gal(L/M)) (w : PrimeAt L) :
    subAut K M L g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal ↔
      g ∈ MulAction.stabilizer Gal(L/M) w.asIdeal := Iff.rfl

variable [IsGalois K L] [IsGalois M L]

theorem split_right (w : PrimeAt L) (hs : Split L (below K w)) : Split L (below M w) := by
  rw [split_iff] at hs ⊢
  refine eq_bot_iff.mpr fun g hg => ?_
  have hh := (subAut_stab (K := K) g w).mpr hg
  rw [hs, Subgroup.mem_bot] at hh
  exact subAut_inj (K := K) (M := M) (L := L) (hh.trans (map_one _).symm)

variable [IsGalois K M]

abbrev resAut (K M L : Type) [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
    [Algebra M L] [IsScalarTower K M L] [IsGalois K M] : Gal(L/K) →* Gal(M/K) :=
  AlgEquiv.restrictNormalHom M

omit [NumberField K] [NumberField M] [NumberField L] [IsGalois K L] [IsGalois M L] in
theorem resAut_incl (g : Gal(L/K)) (x : Mˣ) :
    act g (incl M L x) = incl M L (act (resAut K M L g) x) :=
  _root_.Units.ext (g.restrictNormal_commutes M (x : M)).symm

omit [NumberField K] [NumberField M] [NumberField L] [IsGalois K L] [IsGalois M L] in
theorem resAut_ker (g : Gal(L/K)) : resAut K M L g = 1 ↔ g ∈ (subAut K M L).range := by
  constructor
  · intro h
    refine ⟨{ g.toRingEquiv with commutes' := fun x => ?_ }, ?_⟩
    · change g (algebraMap M L x) = _
      rw [← g.restrictNormal_commutes M x]
      change algebraMap M L ((resAut K M L g) x) = _
      rw [h]; rfl
    · ext; rfl
  · rintro ⟨τ, rfl⟩
    apply AlgEquiv.ext
    intro x
    apply (algebraMap M L).injective
    rw [AlgEquiv.one_apply]
    exact ((subAut K M L τ).restrictNormal_commutes M x).trans (τ.commutes x)

omit [IsGalois M L] [IsGalois K L] [NumberField K] [NumberField M] [NumberField L] in
theorem below_translate_res (g : Gal(L/K)) (w : PrimeAt L) :
    below M (translate g w) = translate (resAut K M L g) (below M w) := by
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 M) (𝓞 L) x ∈ g • w.asIdeal ↔
    x ∈ (resAut K M L g) • (below M w).asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv]
  have he : g⁻¹ • (algebraMap (𝓞 M) (𝓞 L) x) =
      algebraMap (𝓞 M) (𝓞 L) (resAut K M L g⁻¹ • x) :=
    RingOfIntegers.ext (g⁻¹.restrictNormal_commutes M (x : M)).symm
  rw [he]; rfl

omit [NumberField K] in
theorem lift_stab (w : PrimeAt L) (τ : Gal(M/K))
    (ht : τ ∈ MulAction.stabilizer Gal(M/K) (below M w).asIdeal) :
    ∃ g : Gal(L/K), g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal ∧ resAut K M L g = τ := by
  obtain ⟨g, hg⟩ := (show Function.Surjective (resAut K M L) from
    AlgEquiv.restrictNormalHom_surjective L) τ
  have he : below M (translate g w) = below M w := by
    rw [below_translate_res, hg]
    exact HeightOneSpectrum.ext ht
  obtain ⟨u, hu⟩ := exists_translate he
  refine ⟨subAut K M L u * g, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, mul_smul]
    exact congrArg HeightOneSpectrum.asIdeal hu
  · rw [map_mul, (resAut_ker _).mpr ⟨u, rfl⟩, one_mul, hg]

theorem split_left (w : PrimeAt L) (hs : Split L (below K w)) : Split M (below K w) := by
  rw [split_iff] at hs
  rw [← below_below K M, split_iff]
  refine eq_bot_iff.mpr fun τ hτ => ?_
  obtain ⟨g, hg, rfl⟩ := lift_stab w τ hτ
  rw [hs, Subgroup.mem_bot] at hg
  rw [hg, map_one]; exact one_mem _

end Extension

end NumberField.QuadraticTower.Internal
