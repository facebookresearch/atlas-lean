/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalGlobal
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Transfer rigidity gives rigid elements

Let `ℓ` be a prime invertible in the field. If a subgroup `T` of an absolute Galois group is
transfer rigid at `ℓ` and fixes a primitive `ℓ`-th root of unity, then every element `x` of its
fixed field that is not an `ℓ`-th power there satisfies `1 - x = x ^ i * h ^ ℓ` for some `i` and
some `h` of the fixed field.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open Polynomial

section Kummer

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ℓ : ℕ} [NeZero ℓ] {ζ : L}

-- For `ℓ ≠ 0` and a primitive `ℓ`-th root of unity `ζ`, the character `k ↦ ζ ^ k` of `ZMod ℓ` is
-- injective.
theorem zmodChar_injective (hζ : IsPrimitiveRoot ζ ℓ) :
    Function.Injective (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom := by
  intro a b h
  have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
  exact Multiplicative.toAdd.injective (ZMod.val_injective _ this)

private theorem exists_zmodChar_eq (hζ : IsPrimitiveRoot ζ ℓ) {ξ : L} (hξ : ξ ^ ℓ = 1) :
    ∃ k, (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom k = ξ := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact ⟨Multiplicative.ofAdd (i : ZMod ℓ), AddChar.zmodChar_apply' hζ.pow_eq_one i⟩

private theorem apply_zmodChar (hζ : IsPrimitiveRoot ζ ℓ) {σ : L ≃ₐ[K] L} (hσ : σ ζ = ζ)
    (k : Multiplicative (ZMod ℓ)) :
    σ ((AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom k) =
      (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom k := by
  rw [AddChar.toMonoidHom_apply, AddChar.zmodChar_apply, map_pow, hσ]

variable {S : Type*} [Group S] (ι : S →* (L ≃ₐ[K] L))

omit [NeZero ℓ] in
private theorem ratio_pow_eq_one {α : L} (hα : α ≠ 0) (hSα : ∀ s, ι s (α ^ ℓ) = α ^ ℓ) (s : S) :
    (ι s α / α) ^ ℓ = 1 := by
  rw [div_pow, ← map_pow, hSα, div_self (pow_ne_zero _ hα)]

/-- For `ℓ ≠ 0`, a primitive `ℓ`-th root of unity `ζ` and `α ≠ 0` such that every `ι s` fixes `ζ`
and `α ^ ℓ`: the Kummer character `s ↦ k` with `ι s α = ζ ^ k * α`. -/
noncomputable def kummerChar (hζ : IsPrimitiveRoot ζ ℓ) (hSζ : ∀ s, ι s ζ = ζ) {α : L}
    (hα : α ≠ 0) (hSα : ∀ s, ι s (α ^ ℓ) = α ^ ℓ) : S →* Multiplicative (ZMod ℓ) where
  toFun s := Function.invFun (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (ι s α / α)
  map_one' := by
    apply zmodChar_injective hζ
    rw [Function.invFun_eq (exists_zmodChar_eq hζ (ratio_pow_eq_one ι hα hSα 1)), map_one,
      map_one, AlgEquiv.one_apply, div_self hα]
  map_mul' s t := by
    apply zmodChar_injective hζ
    have h1 := Function.invFun_eq (exists_zmodChar_eq hζ (ratio_pow_eq_one ι hα hSα (s * t)))
    have h2 := Function.invFun_eq (exists_zmodChar_eq hζ (ratio_pow_eq_one ι hα hSα s))
    have h3 := Function.invFun_eq (exists_zmodChar_eq hζ (ratio_pow_eq_one ι hα hSα t))
    rw [(AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom.map_mul, h1, h2, h3, map_mul ι]
    refine ratio_mul hα _ _ ?_
    obtain ⟨k, hk⟩ := exists_zmodChar_eq hζ (ratio_pow_eq_one ι hα hSα t)
    rw [← hk]
    exact apply_zmodChar hζ (hSζ s) k

-- The power of `ζ` given by the Kummer character is the Kummer ratio.
theorem zmodChar_kummerChar (hζ : IsPrimitiveRoot ζ ℓ) (hSζ : ∀ s, ι s ζ = ζ) {α : L}
    (hα : α ≠ 0) (hSα : ∀ s, ι s (α ^ ℓ) = α ^ ℓ) (s : S) :
    (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (kummerChar ι hζ hSζ hα hSα s) =
      ι s α / α :=
  Function.invFun_eq (exists_zmodChar_eq hζ (ratio_pow_eq_one ι hα hSα s))

-- The action on an `ℓ`-th root through the Kummer character.
theorem apply_eq_zmodChar_kummerChar_mul (hζ : IsPrimitiveRoot ζ ℓ) (hSζ : ∀ s, ι s ζ = ζ)
    {α : L} (hα : α ≠ 0) (hSα : ∀ s, ι s (α ^ ℓ) = α ^ ℓ) (s : S) :
    ι s α = (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom
      (kummerChar ι hζ hSζ hα hSα s) * α := by
  rw [zmodChar_kummerChar, div_mul_cancel₀ _ hα]

-- The Kummer character takes value `1` at `s` exactly when `ι s` fixes `α`.
theorem kummerChar_eq_one_iff (hζ : IsPrimitiveRoot ζ ℓ) (hSζ : ∀ s, ι s ζ = ζ) {α : L}
    (hα : α ≠ 0) (hSα : ∀ s, ι s (α ^ ℓ) = α ^ ℓ) (s : S) :
    kummerChar ι hζ hSζ hα hSα s = 1 ↔ ι s α = α := by
  rw [← (zmodChar_injective hζ).eq_iff, zmodChar_kummerChar, map_one, div_eq_one_iff_eq hα]

-- For an algebraic extension `L/K` and continuous `ι`, the Kummer character has open kernel.
theorem isOpen_ker_kummerChar [TopologicalSpace S] [Algebra.IsAlgebraic K L]
    (hι : Continuous ι) (hζ : IsPrimitiveRoot ζ ℓ) (hSζ : ∀ s, ι s ζ = ζ) {α : L}
    (hα : α ≠ 0) (hSα : ∀ s, ι s (α ^ ℓ) = α ^ ℓ) :
    IsOpen ((kummerChar ι hζ hSζ hα hSα).ker : Set S) := by
  have hstab := stabilizer_isOpen_of_isIntegral (K := K) α
  have : ((kummerChar ι hζ hSζ hα hSα).ker : Set S) =
      ι ⁻¹' (MulAction.stabilizer (L ≃ₐ[K] L) α : Set (L ≃ₐ[K] L)) := by
    ext s
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def]
    exact kummerChar_eq_one_iff ι hζ hSζ hα hSα s
  rw [this]
  exact hstab.preimage hι

end Kummer

section Group

-- For a prime `ℓ` and a homomorphism `χ : S → ℤ/ℓ`, a homomorphism `S → ℤ/ℓ` that is trivial on the
-- kernel of `χ` and at some `g` with `χ g ≠ 1` is trivial.
theorem eq_one_of_ker_le {S : Type*} [Group S] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ ψ : S →* Multiplicative (ZMod ℓ)) {g : S} (hg : χ g ≠ 1) (hψ : χ.ker ≤ ψ.ker)
    (hψg : ψ g = 1) (t : S) : ψ t = 1 := by
  set c := Multiplicative.toAdd (χ g) with hcdef
  have hc : c ≠ 0 := fun h => hg (Multiplicative.toAdd.injective (by rw [← hcdef, h]; rfl))
  set n := (Multiplicative.toAdd (χ t) / c).val with hn
  have h1 : t * (g ^ n)⁻¹ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, ← hcdef, nsmul_eq_mul, hn,
      ZMod.natCast_zmod_val, div_mul_cancel₀ _ hc, add_neg_cancel]
  have := hψ h1
  rwa [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hψg, one_pow, inv_one, mul_one] at this

-- For `ℓ` prime, every element of `Multiplicative (ZMod ℓ)` is a power of any nontrivial one.
private theorem exists_pow_eq_of_ne_one {ℓ : ℕ} [Fact ℓ.Prime] {a : Multiplicative (ZMod ℓ)}
    (ha : a ≠ 1) (b : Multiplicative (ZMod ℓ)) : ∃ k : ℕ, a ^ k = b := by
  have hc : Multiplicative.toAdd a ≠ 0 := fun h => ha (Multiplicative.toAdd.injective h)
  refine ⟨(Multiplicative.toAdd b / Multiplicative.toAdd a).val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hc]

end Group

section Rigid

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosed K']
  [Algebra.IsAlgebraic K K']

-- Let `ℓ` be a prime invertible in `K'` and `T` a subgroup, transfer rigid at `ℓ`, that fixes `x`
-- and a primitive `ℓ`-th root of unity. If `x` is not the `ℓ`-th power of an element fixed by `T`,
-- then `1 - x = x ^ i * h ^ ℓ` for some `i` and some `h` fixed by `T`.
theorem exists_one_sub_eq_mul_pow_of_isTransferRigid {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K') ≠ 0) (T : Subgroup Gal(K'/K)) (hT : IsTransferRigid ℓ T) {ζ : K'}
    (hζ : IsPrimitiveRoot ζ ℓ) (hTζ : ∀ t ∈ T, t ζ = ζ) {x : K'} (hTx : ∀ t ∈ T, t x = x)
    (hx : ∀ y : K', (∀ t ∈ T, t y = y) → y ^ ℓ ≠ x) :
    ∃ i : ℕ, ∃ h : K', (∀ t ∈ T, t h = h) ∧ 1 - x = x ^ i * h ^ ℓ := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hx0 : x ≠ 0 := fun h => hx 0 (fun t _ => map_zero t) (by rw [h, zero_pow hℓ.ne_zero])
  have hx1 : x ≠ 1 := fun h => hx 1 (fun t _ => map_one t) (by rw [h, one_pow])
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq x ℓ
  have hα0 : α ≠ 0 := by rintro rfl; exact hx0 (by rw [← hα, zero_pow hℓ.ne_zero])
  have hα1 : (1 : K') - α ≠ 0 := by
    intro h
    apply hx1
    rw [← hα, ← sub_eq_zero.mp h, one_pow]
  let ι : T →* Gal(K'/K) := T.subtype
  have hιζ : ∀ s : T, ι s ζ = ζ := fun s => hTζ s s.2
  have hια : ∀ s : T, ι s (α ^ ℓ) = α ^ ℓ := fun s => by rw [hα]; exact hTx s s.2
  set χ := kummerChar ι hζ hιζ hα0 hια with hχ
  have hχo : IsOpen (χ.ker : Set T) :=
    isOpen_ker_kummerChar ι continuous_subtype_val hζ hιζ hα0 hια
  obtain ⟨g, hg⟩ : ∃ g : T, χ g ≠ 1 := by
    by_contra! h
    exact hx α (fun t ht => (kummerChar_eq_one_iff ι hζ hιζ hα0 hια ⟨t, ht⟩).mp (h _)) hα
  obtain ⟨δ, hδ⟩ := IsSepClosed.exists_pow_nat_eq (1 - α) ℓ
  have hδ0 : δ ≠ 0 := by rintro rfl; exact hα1 (by rw [← hδ, zero_pow hℓ.ne_zero])
  let ι' : χ.ker →* Gal(K'/K) := ι.comp χ.ker.subtype
  have hι'ζ : ∀ s : χ.ker, ι' s ζ = ζ := fun s => hιζ s
  have hι'δ : ∀ s : χ.ker, ι' s (δ ^ ℓ) = δ ^ ℓ := fun s => by
    have hs : ι s α = α := (kummerChar_eq_one_iff ι hζ hιζ hα0 hια s).mp s.2
    rw [hδ, map_sub, map_one]
    change (1 : K') - ι (s : T) α = 1 - α
    rw [hs]
  set ψ := kummerChar ι' hζ hι'ζ hδ0 hι'δ with hψ
  have hψo : IsOpen (ψ.ker : Set χ.ker) :=
    isOpen_ker_kummerChar ι' (by exact continuous_subtype_val.comp continuous_subtype_val) hζ
      hι'ζ hδ0 hι'δ
  have key := hT χ hχo g hg ψ hψo
  set γ : Gal(K'/K) := (ι g)⁻¹ with hγ
  have hγpow : ∀ i : ℕ, γ ^ i = ι (g⁻¹ ^ i) := fun i => by rw [hγ, map_pow, map_inv]
  have hγζ : ∀ i : ℕ, (γ ^ i) ζ = ζ := fun i => by rw [hγpow]; exact hιζ _
  set ε : K' := ∏ i ∈ Finset.range ℓ, (γ ^ i) δ with hε
  have hA : ∀ s : χ.ker, ι (s : T) ε = ε := by
    intro s
    have hk := key s
    rw [hε, map_prod]
    have : ∀ i ∈ Finset.range ℓ, ι (s : T) ((γ ^ i) δ) =
        (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom
          (ψ ⟨g ^ i * s * (g ^ i)⁻¹, χ.normal_ker.conj_mem _ s.2 _⟩) * (γ ^ i) δ := by
      intro i _
      have e1 : ι (s : T) * γ ^ i = γ ^ i * ι (g ^ i * (s : T) * (g ^ i)⁻¹) := by
        rw [hγ, map_mul, map_mul, map_inv, map_pow, inv_pow]
        group
      have e2 := apply_eq_zmodChar_kummerChar_mul ι' hζ hι'ζ hδ0 hι'δ
        ⟨g ^ i * s * (g ^ i)⁻¹, χ.normal_ker.conj_mem _ s.2 _⟩
      change ι (g ^ i * (s : T) * (g ^ i)⁻¹) δ = _ at e2
      rw [← AlgEquiv.mul_apply, e1, AlgEquiv.mul_apply, e2, map_mul,
        apply_zmodChar hζ (hγζ i)]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← map_prod, hk, map_one, one_mul]
  have hB : ε ^ ℓ = 1 - x := by
    set c := χ g⁻¹ with hcdef
    have hc : c ≠ 1 := by
      intro h
      apply hg
      rw [hcdef, map_inv] at h
      exact inv_eq_one.mp h
    have hcv : (Multiplicative.toAdd c).val ≠ 0 := by
      intro h
      apply hc
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      exact (ZMod.val_eq_zero _).mp h
    have hcop : (Multiplicative.toAdd c).val.Coprime ℓ :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hd =>
        hcv (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)))
    have hζ' : IsPrimitiveRoot ((AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom c) ℓ :=
      hζ.pow_of_coprime _ hcop
    have hpow : ∀ i : ℕ, (γ ^ i) α =
        (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom c ^ i * α := by
      intro i
      rw [hγpow, apply_eq_zmodChar_kummerChar_mul ι hζ hιζ hα0 hια, map_pow, map_pow, ← hχ,
        ← hcdef]
    rw [hε, ← Finset.prod_pow]
    have : ∀ i ∈ Finset.range ℓ, ((γ ^ i) δ) ^ ℓ =
        1 - (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom c ^ i * α := by
      intro i _
      rw [← map_pow, hδ, map_sub, map_one, hpow]
    rw [Finset.prod_congr rfl this]
    have := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ' hℓ.pos hα)
    simpa [Polynomial.eval_prod] using this.symm
  have hε0 : ε ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr (Ne.symm hx1)
    rw [← hB, h, zero_pow hℓ.ne_zero]
  have hιε : ∀ s : T, ι s (ε ^ ℓ) = ε ^ ℓ := fun s => by
    rw [hB, map_sub, map_one]
    change (1 : K') - (s : Gal(K'/K)) x = 1 - x
    rw [hTx s s.2]
  set χε := kummerChar ι hζ hιζ hε0 hιε with hχε
  have hD : χ.ker ≤ χε.ker := fun s hs =>
    (kummerChar_eq_one_iff ι hζ hιζ hε0 hιε s).mpr (hA ⟨s, hs⟩)
  obtain ⟨k, hk⟩ := exists_pow_eq_of_ne_one hg (χε g)
  have hψ' : ∀ t : T, χε t = χ t ^ k := by
    intro t
    have := eq_one_of_ker_le χ (χε * (χ ^ k)⁻¹) hg (fun s hs => by
      rw [MonoidHom.mem_ker] at hs ⊢
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, hs, one_pow, inv_one,
        mul_one]
      exact hD (MonoidHom.mem_ker.mpr hs)) (by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, hk, mul_inv_cancel])
      t
    rwa [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, mul_inv_eq_one] at this
  refine ⟨k, ε / α ^ k, fun t ht => ?_, ?_⟩
  · have h1 := apply_eq_zmodChar_kummerChar_mul ι hζ hιζ hε0 hιε ⟨t, ht⟩
    have h2 := apply_eq_zmodChar_kummerChar_mul ι hζ hιζ hα0 hια ⟨t, ht⟩
    change t ε = _ at h1
    change t α = _ at h2
    rw [map_div₀, map_pow, h1, h2, ← hχ, ← hχε, hψ', map_pow, mul_pow]
    have hz : (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (χ ⟨t, ht⟩) ^ k ≠ 0 :=
      pow_ne_zero _ (by
        rw [AddChar.toMonoidHom_apply, AddChar.zmodChar_apply]
        exact pow_ne_zero _ (hζ.ne_zero hℓ.ne_zero))
    field_simp
  · rw [div_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hα, hB]
    field_simp

end Rigid

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
