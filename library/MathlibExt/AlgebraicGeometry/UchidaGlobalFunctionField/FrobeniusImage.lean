/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.CyclotomicMatching

/-!
# The action of a decomposition group on roots of unity

Let `A` be a nontrivial valuation subring of the separable closure of a global function field
`K` and `Q` the size of the residue field of `A ∩ K`. For each primitive root of unity `ζ` of
order invertible at `A`, every element of the decomposition group of `A` maps `ζ` to some
`ζ ^ (Q ^ i)`, and some element maps `ζ` to `ζ ^ Q`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

open scoped Pointwise

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

private theorem mem_decompositionSubgroup_of_forall {L E : Type*} [Field L] [Field E]
    [Algebra L E] {B : ValuationSubring E} {σ : E ≃ₐ[L] E} (h : ∀ y, σ y ∈ B ↔ y ∈ B) :
    σ ∈ B.decompositionSubgroup L := by
  change σ • B = B
  ext y
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have := h (σ⁻¹ y)
  rw [show σ (σ⁻¹ y) = y by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]] at this
  exact this.symm

-- Let `Q` be the order of the residue field of `A ∩ K`, for a nontrivial `A`; it is a positive
-- power of the characteristic. For `m` invertible in `K'` and a primitive `m`-th root of unity `ζ`,
-- every element of the decomposition group of `A` maps `ζ` to some `ζ ^ (Q ^ i)`, and some element
-- maps `ζ` to `ζ ^ Q`.
theorem exists_frobenius_pow (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) :
    ∃ Q : ℕ, Q = Nat.card (IsLocalRing.ResidueField (A.comap (algebraMap K K'))) ∧
      (∃ f : ℕ, 0 < f ∧ Q = ringChar F ^ f) ∧ ∀ {m : ℕ}, (m : K') ≠ 0 → ∀ {ζ : K'},
      IsPrimitiveRoot ζ m → (∀ h ∈ A.decompositionSubgroup K, ∃ i : ℕ, h ζ = ζ ^ (Q ^ i)) ∧
        ∃ h ∈ A.decompositionSubgroup K, h ζ = ζ ^ Q := by
  classical
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := K)
  have hBv : A.comap (algebraMap K K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set v := placeOfValuationSubring (F := F) (A.comap (algebraMap K K')) hBv with hv
  have : Module.Finite F v.ResidueField := IsCurveOver.finiteResidueField v
  have : Finite v.ResidueField := Module.finite_of_finite F
  set Q := Nat.card v.ResidueField with hQ
  refine ⟨Q, rfl, ?_, fun {m} hm {ζ} hζ => ?_⟩
  · set p := ringChar F
    have hp : p.Prime := CharP.char_is_prime F p
    have : Fact p.Prime := ⟨hp⟩
    have : CharP v.ResidueField p :=
      charP_of_injective_algebraMap (algebraMap F v.ResidueField).injective p
    have : Fintype v.ResidueField := Fintype.ofFinite _
    obtain ⟨n, -, hn⟩ := FiniteField.card v.ResidueField p
    exact ⟨n, n.pos, by rw [hQ, Nat.card_eq_fintype_card, hn]⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have : NeZero m := ⟨hm0⟩
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K) F A hm
  have : NeZero (m : K') := ⟨hm⟩
  have hmKK : (m : K) ≠ 0 := fun h => hm (by rw [← map_natCast (algebraMap K K'), h, map_zero])
  -- the cyclotomic field `N`
  set P : Polynomial K := Polynomial.X ^ m - Polynomial.C 1 with hP
  have hPsep : P.Separable := Polynomial.separable_X_pow_sub_C 1 hmKK one_ne_zero
  have hsplit : (P.map (algebraMap K K')).Splits := IsSepClosed.splits_codomain P hPsep
  set N : IntermediateField K K' := IntermediateField.adjoin K (P.rootSet K') with hN
  have : Polynomial.IsSplittingField K N P :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional K N := Polynomial.IsSplittingField.finiteDimensional N P
  have : Normal K N := Normal.of_isSplittingField P
  have : Algebra.IsSeparable K N := Algebra.isSeparable_tower_bot_of_isSeparable K N K'
  have : IsGalois K N := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hroots : ∀ y : K', y ∈ P.rootSet K' ↔ y ^ m = 1 := by
    intro y
    rw [Polynomial.mem_rootSet_of_ne hPsep.ne_zero, hP, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, map_one, sub_eq_zero]
  have hμN : ∀ y : K', y ^ m = 1 → y ∈ N := fun y hy =>
    IntermediateField.subset_adjoin K _ ((hroots y).mpr hy)
  set ζ' : N := ⟨ζ, hμN ζ hζ.pow_eq_one⟩ with hζ'
  have hζ'm : ζ' ^ m = 1 := Subtype.ext (by simpa [hζ'] using hζ.pow_eq_one)
  -- `N` as a global function field and the place `W = A ∩ N`
  let : Algebra (RatFunc F) N := ((algebraMap K N).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K N := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F N := Module.Finite.trans K N
  let : Algebra F N := ((algebraMap (RatFunc F) N).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K N (algebraMap (RatFunc F) K (algebraMap F (RatFunc F) x)) =
      algebraMap (RatFunc F) N (algebraMap F (RatFunc F) x)
    rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := N)
  have hBW : A.comap (algebraMap N K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set W := placeOfValuationSubring (F := F) (A.comap (algebraMap N K')) hBW with hW
  have hWv : W.restrict K = v := by
    apply Place.ext
    ext x
    rfl
  have : Module.Finite F W.ResidueField := IsCurveOver.finiteResidueField W
  have : Finite W.ResidueField := Module.finite_of_finite F
  have : Module.Finite F (W.restrict K).ResidueField := IsCurveOver.finiteResidueField _
  have : Finite (W.restrict K).ResidueField := Module.finite_of_finite F
  have : Fintype (W.restrict K).ResidueField := Fintype.ofFinite _
  have hQ' : Fintype.card (W.restrict K).ResidueField = Q := by
    rw [Fintype.card_eq_nat_card, hQ]
    exact congrArg (fun u : Place F K => Nat.card u.ResidueField) hWv
  have hmW : (m : N) ∉ W.toValuationSubring.nonunits := by
    intro h
    apply hmA
    have := (mem_nonunits_comap_iff (algebraMap N K') A (m : N)).mp h
    simpa using this
  have hζW : ζ' ∈ W.toValuationSubring := mem_valuationSubring_of_pow_eq_one _ hm0 hζ'm
  set ρ := IsLocalRing.residue W.toValuationSubring ⟨ζ', hζW⟩ with hρ
  -- residues determine `m`-th roots of unity
  have hres : ∀ y : N, y ^ m = 1 → ∀ (hy : y ∈ W.toValuationSubring),
      IsLocalRing.residue W.toValuationSubring ⟨y, hy⟩ = ρ → y = ζ' := by
    intro y hy hyW hr
    have := eq_of_pow_eq_one_of_residue_eq hm0 hmW (show (⟨y, hyW⟩ : W.toValuationSubring) ^ m = 1
      from Subtype.ext (by simpa using hy)) (show (⟨ζ', hζW⟩ : W.toValuationSubring) ^ m = 1
      from Subtype.ext (by simpa using hζ'm)) hr
    exact congrArg Subtype.val this
  -- the decomposition group of `W` acts on the residue field over `k_v`
  set D := W.toValuationSubring.decompositionSubgroup K with hD
  let φ : D → (W.ResidueField ≃ₐ[(W.restrict K).ResidueField] W.ResidueField) := fun σ =>
    AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv D W.ResidueField σ) fun c => by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      change σ • algebraMap _ W.ResidueField (IsLocalRing.residue _ a) =
        algebraMap _ W.ResidueField (IsLocalRing.residue _ a)
      rw [Place.algebraMap_residueField_eq, Place.restrictResidueMap_residue,
        ← IsLocalRing.ResidueField.residue_smul]
      congr 1
      apply Subtype.ext
      change (σ : N ≃ₐ[K] N) (Place.restrictInclusion K W a : N) = Place.restrictInclusion K W a
      rw [Place.coe_restrictInclusion]
      exact (σ : N ≃ₐ[K] N).commutes _
  have hφ : ∀ (σ : D) (y : N) (hy : y ∈ W.toValuationSubring),
      φ σ (IsLocalRing.residue W.toValuationSubring ⟨y, hy⟩) =
        IsLocalRing.residue W.toValuationSubring ⟨(σ : N ≃ₐ[K] N) y,
          (W.toValuationSubring.subMulAction K).smul_mem σ hy⟩ := by
    intro σ y hy
    change σ • IsLocalRing.residue W.toValuationSubring ⟨y, hy⟩ = _
    rw [← IsLocalRing.ResidueField.residue_smul]
    rfl
  -- every `φ σ` is a power of Frobenius
  have hfrob : ∀ σ : D, ∃ i : ℕ, (σ : N ≃ₐ[K] N) ζ' = ζ' ^ (Q ^ i) := by
    intro σ
    obtain ⟨⟨i, _⟩, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (K := (W.restrict K).ResidueField) (L := W.ResidueField)).2 (φ σ)
    refine ⟨i, ?_⟩
    have hmem : (σ : N ≃ₐ[K] N) ζ' ∈ W.toValuationSubring :=
      (W.toValuationSubring.subMulAction K).smul_mem σ hζW
    have h1 : IsLocalRing.residue W.toValuationSubring ⟨(σ : N ≃ₐ[K] N) ζ', hmem⟩ =
        ρ ^ (Q ^ i) := by
      rw [← hφ σ ζ' hζW, ← hρ, ← hi, AlgEquiv.coe_pow,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hQ']
    have hpow : ((σ : N ≃ₐ[K] N) ζ') ^ m = 1 := by rw [← map_pow, hζ'm, map_one]
    have hζm : (⟨ζ', hζW⟩ : W.toValuationSubring) ^ m = 1 := Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      exact hζ'm)
    have h2 := eq_of_pow_eq_one_of_residue_eq hm0 hmW (ζ := ⟨_, hmem⟩)
      (ξ := ⟨ζ', hζW⟩ ^ (Q ^ i)) (Subtype.ext (by
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        exact hpow))
      (by rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow])
      (by rw [h1, map_pow])
    simpa using congrArg Subtype.val h2
  -- `φ` is injective and `D` has at least `f` elements, so some `σ` acts as Frobenius
  have hφinj : Function.Injective φ := by
    intro σ₁ σ₂ h12
    have key : ∀ σ : D, φ σ = 1 → σ = 1 := by
      intro σ hσ
      have hσζ : (σ : N ≃ₐ[K] N) ζ' = ζ' := by
        have hmem : (σ : N ≃ₐ[K] N) ζ' ∈ W.toValuationSubring :=
          (W.toValuationSubring.subMulAction K).smul_mem σ hζW
        refine hres _ (by rw [← map_pow, hζ'm, map_one]) hmem ?_
        rw [← hφ σ ζ' hζW, hσ, AlgEquiv.one_apply]
      apply Subtype.ext
      have hcomp : N.val.comp (σ : N ≃ₐ[K] N).toAlgHom =
          N.val.comp (1 : N ≃ₐ[K] N).toAlgHom := by
        refine IntermediateField.adjoin_algHom_ext K fun y hy => ?_
        have hy' := (hroots y).mp hy
        have hyN : y ∈ N := IntermediateField.subset_adjoin K _ hy
        obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hy'
        have hyeq : (⟨y, hyN⟩ : N) = ζ' ^ j := Subtype.ext (by simp [hζ', ← hj])
        change (((σ : N ≃ₐ[K] N) ⟨y, hyN⟩ : N) : K') = ((⟨y, hyN⟩ : N) : K')
        rw [hyeq, map_pow, hσζ]
      ext x
      exact congrArg (fun ψ : N →ₐ[K] K' => ψ x) hcomp
    have hmul : ∀ σ τ : D, φ (σ * τ) = φ σ * φ τ := fun σ τ => by
      ext x
      change (σ * τ) • x = σ • τ • x
      rw [mul_smul]
    have hinv : φ (σ₁⁻¹ * σ₂) = 1 := by
      rw [hmul, ← h12]
      ext x
      change σ₁⁻¹ • σ₁ • x = x
      rw [← mul_smul, inv_mul_cancel, one_smul]
    have := key _ hinv
    rw [inv_mul_eq_one] at this
    exact this
  have : Fintype W.ResidueField := Fintype.ofFinite _
  have hcard := card_stabilizer_eq_ramificationIndex_mul_inertiaDeg (F₀ := F) (K := K) W
  have he := W.ramificationIndex_pos (F := K)
  have hGal : Nat.card (W.ResidueField ≃ₐ[(W.restrict K).ResidueField] W.ResidueField) =
      W.inertiaDeg K := by
    rw [← Nat.card_eq_of_bijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (K := (W.restrict K).ResidueField) (L := W.ResidueField)), Nat.card_eq_fintype_card,
      Fintype.card_fin]
    rfl
  have hsurj : Function.Surjective φ := by
    have : Finite D := Finite.of_injective _ hφinj
    have : Fintype D := Fintype.ofFinite _
    have : Fintype (W.ResidueField ≃ₐ[(W.restrict K).ResidueField] W.ResidueField) :=
      Fintype.ofFinite _
    refine ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφinj, ?_⟩).2
    apply le_antisymm (Fintype.card_le_of_injective φ hφinj)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hGal]
    change W.inertiaDeg K ≤ Nat.card (MulAction.stabilizer (N ≃ₐ[K] N) W.toValuationSubring)
    rw [hcard]
    exact Nat.le_mul_of_pos_left _ he
  obtain ⟨σ, hσ⟩ := hsurj (FiniteField.frobeniusAlgEquivOfAlgebraic
    (W.restrict K).ResidueField W.ResidueField)
  have hσζ : (σ : N ≃ₐ[K] N) ζ' = ζ' ^ Q := by
    have hmem : (σ : N ≃ₐ[K] N) ζ' ∈ W.toValuationSubring :=
      (W.toValuationSubring.subMulAction K).smul_mem σ hζW
    have hpow : ((σ : N ≃ₐ[K] N) ζ') ^ m = 1 := by rw [← map_pow, hζ'm, map_one]
    have h1 : IsLocalRing.residue W.toValuationSubring ⟨(σ : N ≃ₐ[K] N) ζ', hmem⟩ = ρ ^ Q := by
      rw [← hφ σ ζ' hζW, ← hρ, hσ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hQ']
    have hζm : (⟨ζ', hζW⟩ : W.toValuationSubring) ^ m = 1 := Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      exact hζ'm)
    have h2 := eq_of_pow_eq_one_of_residue_eq hm0 hmW (ζ := ⟨_, hmem⟩)
      (ξ := ⟨ζ', hζW⟩ ^ Q) (Subtype.ext (by
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        exact hpow))
      (by rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow])
      (by rw [h1, map_pow])
    simpa using congrArg Subtype.val h2
  constructor
  · intro h hh
    -- restrict `h` to `N`
    set σh : N ≃ₐ[K] N := (h : K' ≃ₐ[K] K').restrictNormal N with hσh
    have hσhN : ∀ x : N, ((σh x : N) : K') = h x := fun x =>
      AlgEquiv.restrictNormal_commutes h N x
    have hσhD : σh ∈ D := mem_decompositionSubgroup_of_forall fun y => by
      change ((σh y : N) : K') ∈ A ↔ (y : K') ∈ A
      rw [hσhN]
      exact (A.subMulAction K).smul_mem_iff' (⟨h, hh⟩ : A.decompositionSubgroup K)
    obtain ⟨i, hi⟩ := hfrob ⟨σh, hσhD⟩
    refine ⟨i, ?_⟩
    have := congrArg Subtype.val hi
    rw [hσhN] at this
    simpa [hζ'] using this
  · obtain ⟨t, htD, ht⟩ := exists_lift_mem_decompositionSubgroup F A hA N (σ : N ≃ₐ[K] N)
      fun x => (W.toValuationSubring.subMulAction K).smul_mem_iff' σ
    refine ⟨t, htD, ?_⟩
    have := ht ζ'
    rw [hσζ] at this
    simpa [hζ'] using this

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
