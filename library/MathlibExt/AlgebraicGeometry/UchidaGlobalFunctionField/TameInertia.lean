/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.FundamentalIdentityFiber
public import MathlibExt.AlgebraicGeometry.Curve.DivisorClassGroup
public import MathlibExt.RingTheory.Valuation.GaloisConjugacy
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalStructure
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Transitivity
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.WildInertia

/-!
# Tame ramification at a place of the separable closure of a global function field

Let `N/K` be a finite Galois extension of fields, with `K` the function field of a curve over a
field `F₀`. The decomposition group of a place `w` of `N` over `F₀` has order `e(w) f(w)`. As a
consequence, let `A` be a nontrivial valuation subring of the separable closure `K'` of a global
function field `K`, `M ≠ 0` a unit of `A` and `ϖ` an `M`-th root of a uniformizer of `A ∩ K`: every
`M`-th root of unity is the ratio `τ ϖ / ϖ` for some `τ` in the decomposition group of `A` that
fixes the `M`-th roots of unity.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve IntermediateField
open scoped Pointwise

section Conjugation

variable {F₀ K N : Type*} [Field F₀] [Field K] [Field N] [Algebra F₀ K] [Algebra F₀ N]
  [Algebra K N] [IsScalarTower F₀ K N]

private theorem smul_valuationSubring_restrictScalars (σ : N ≃ₐ[K] N) (B : ValuationSubring N) :
    (σ.restrictScalars F₀) • B = σ • B := by
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

private theorem restrict_smul_restrictScalars [Algebra.IsIntegral K N] (σ : N ≃ₐ[K] N)
    (w : Place F₀ N) : ((σ.restrictScalars F₀) • w).restrict K = w.restrict K := by
  apply Place.ext
  ext x
  rw [Place.restrict_toValuationSubring, Place.restrict_toValuationSubring,
    ValuationSubring.mem_comap, ValuationSubring.mem_comap, Place.smul_toValuationSubring,
    smul_valuationSubring_restrictScalars, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change σ⁻¹ (algebraMap K N x) ∈ _ ↔ _
  rw [AlgEquiv.commutes]

private theorem ramificationIndex_smul_restrictScalars (σ : N ≃ₐ[K] N) (w : Place F₀ N) :
    ((σ.restrictScalars F₀) • w).ramificationIndex K = w.ramificationIndex K := by
  have key : ∀ f : K,
      ((σ.restrictScalars F₀) • w).ord (algebraMap K N f) = w.ord (algebraMap K N f) := by
    intro f
    have := Place.ord_smul (σ.restrictScalars F₀) w (algebraMap K N f)
    rwa [AlgEquiv.restrictScalars_apply, AlgEquiv.commutes] at this
  unfold Place.ramificationIndex
  simp only [key]

private theorem inertiaDeg_smul_restrictScalars [Algebra.IsIntegral K N] [IsCurveOver F₀ K]
    (σ : N ≃ₐ[K] N) (w : Place F₀ N) :
    ((σ.restrictScalars F₀) • w).inertiaDeg K = w.inertiaDeg K := by
  have h1 := Place.deg_restrict_mul_inertiaDeg (F := K) ((σ.restrictScalars F₀) • w)
  have h2 := Place.deg_restrict_mul_inertiaDeg (F := K) w
  rw [restrict_smul_restrictScalars, Place.deg_smul, ← h2] at h1
  have hpos : 0 < (w.restrict K).deg := IsCurveOver.one_le_deg _
  exact Nat.eq_of_mul_eq_mul_left hpos h1

-- For a finite Galois extension `N/K`, with `K` the function field of a curve over `F₀`, the
-- stabiliser in `Gal(N/K)` of a place `w` of `N` over `F₀` has order `e(w) f(w)`.
theorem card_stabilizer_eq_ramificationIndex_mul_inertiaDeg [FiniteDimensional K N]
    [IsGalois K N] [IsCurveOver F₀ K] (w : Place F₀ N) :
    Nat.card (MulAction.stabilizer (N ≃ₐ[K] N) w.toValuationSubring) =
      w.ramificationIndex K * w.inertiaDeg K := by
  classical
  set v := w.restrict K with hv
  have hfund := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (K := F₀) (F := K) (F' := N) v
  have hw_mem : w ∈ v.fiberOver N := (Place.mem_fiberOver v).mpr rfl
  have htrans : ∀ u ∈ v.fiberOver N, ∃ σ : N ≃ₐ[K] N, u = (σ.restrictScalars F₀) • w := by
    intro u hu
    have hu' := (Place.mem_fiberOver v).mp hu
    obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_comap_eq_of_isGalois v.toValuationSubring
      w.toValuationSubring u.toValuationSubring (fun x => by rw [hv]; rfl)
      (fun x => by rw [← hu']; rfl)
    refine ⟨σ⁻¹, Place.ext ?_⟩
    rw [Place.smul_toValuationSubring, smul_valuationSubring_restrictScalars, hσ]
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    rfl
  have hconst : ∀ u ∈ v.fiberOver N, (u.ramificationIndex K : ℤ) * (u.inertiaDeg K : ℤ) =
      (w.ramificationIndex K : ℤ) * (w.inertiaDeg K : ℤ) := by
    intro u hu
    obtain ⟨σ, rfl⟩ := htrans u hu
    rw [ramificationIndex_smul_restrictScalars, inertiaDeg_smul_restrictScalars]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hfund
  have horbit : (MulAction.orbit (N ≃ₐ[K] N) w.toValuationSubring).ncard =
      (v.fiberOver N).card := by
    have e : MulAction.orbit (N ≃ₐ[K] N) w.toValuationSubring =
        (fun u : Place F₀ N => u.toValuationSubring) '' (v.fiberOver N : Set (Place F₀ N)) := by
      ext B
      constructor
      · rintro ⟨σ, rfl⟩
        refine ⟨(σ.restrictScalars F₀) • w, ?_, ?_⟩
        · rw [Finset.mem_coe, Place.mem_fiberOver, restrict_smul_restrictScalars]
        · change ((σ.restrictScalars F₀) • w).toValuationSubring = σ • w.toValuationSubring
          rw [Place.smul_toValuationSubring, smul_valuationSubring_restrictScalars]
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨σ, rfl⟩ := htrans u hu
        exact ⟨σ, by
          change σ • w.toValuationSubring = ((σ.restrictScalars F₀) • w).toValuationSubring
          rw [Place.smul_toValuationSubring, smul_valuationSubring_restrictScalars]⟩
    rw [e, Set.ncard_image_of_injective _ (fun u u' h => Place.ext h), Set.ncard_coe_finset]
  have hstab := Subgroup.card_mul_index (MulAction.stabilizer (N ≃ₐ[K] N) w.toValuationSubring)
  rw [MulAction.index_stabilizer, horbit, IsGalois.card_aut_eq_finrank] at hstab
  have hpos : 0 < (v.fiberOver N).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
  have h2 : ((Nat.card (MulAction.stabilizer (N ≃ₐ[K] N) w.toValuationSubring) : ℤ)) *
      (v.fiberOver N).card = (v.fiberOver N).card *
        ((w.ramificationIndex K : ℤ) * (w.inertiaDeg K : ℤ)) := by
    rw [hfund]
    exact_mod_cast hstab
  have h3 : ((Nat.card (MulAction.stabilizer (N ≃ₐ[K] N) w.toValuationSubring) : ℤ)) =
      (w.ramificationIndex K : ℤ) * (w.inertiaDeg K : ℤ) := by
    have hc : ((v.fiberOver N).card : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_comm] at h2
    exact mul_left_cancel₀ hc h2
  exact_mod_cast h3

-- Orbits of roots of unity under a decomposition group. For a place `w` of `N` over `F₀`, `M ≠ 0` a
-- unit at `w` and `ζ` an `M`-th root of unity of `N`, the stabiliser of `ζ` in the decomposition
-- group of `w` over `K` has index at most the residue degree of `w` over `K`.
private theorem index_stabilizer_le_inertiaDeg [Algebra.IsIntegral K N] [IsCurveOver F₀ N]
    (w : Place F₀ N) {M : ℕ} (hM : M ≠ 0) (hMw : (M : N) ∉ w.toValuationSubring.nonunits)
    {ζ : N} (hζ : ζ ^ M = 1) :
    (MulAction.stabilizer (w.toValuationSubring.decompositionSubgroup K) ζ).index ≤
      w.inertiaDeg K := by
  classical
  set B := w.toValuationSubring with hB
  set D := B.decompositionSubgroup K with hD
  have : Module.Finite F₀ w.ResidueField := IsCurveOver.finiteResidueField w
  have : Module.Finite (w.restrict K).ResidueField w.ResidueField :=
    Module.Finite.of_restrictScalars_finite F₀ _ _
  have hmemB : ∀ x : N, x ^ M = 1 → x ∈ B := fun x hx =>
    mem_valuationSubring_of_pow_eq_one B hM hx
  set zbar : w.ResidueField := IsLocalRing.residue B ⟨ζ, hmemB ζ hζ⟩ with hzbar
  have hint : IsIntegral (w.restrict K).ResidueField zbar := Algebra.IsIntegral.isIntegral zbar
  set P := minpoly (w.restrict K).ResidueField zbar with hP
  have hP0 : P ≠ 0 := minpoly.ne_zero hint
  have hfix : ∀ (σ : D) (c : (w.restrict K).ResidueField),
      σ • (algebraMap _ w.ResidueField c) = algebraMap _ w.ResidueField c := by
    intro σ c
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    rw [Place.algebraMap_residueField_eq, Place.restrictResidueMap_residue,
      ← IsLocalRing.ResidueField.residue_smul]
    congr 1
    apply Subtype.ext
    change (σ : N ≃ₐ[K] N) (algebraMap K N (a : K)) = algebraMap K N (a : K)
    exact AlgEquiv.commutes _ _
  have hσpow : ∀ (σ : D), ((σ : N ≃ₐ[K] N) ζ) ^ M = 1 := fun σ => by
    rw [← map_pow, hζ, map_one]
  have hroot : ∀ σ : D, IsLocalRing.residue B ⟨(σ : N ≃ₐ[K] N) ζ, hmemB _ (hσpow σ)⟩ ∈
      P.rootSet w.ResidueField := by
    intro σ
    let f : w.ResidueField →ₐ[(w.restrict K).ResidueField] w.ResidueField :=
      { MulSemiringAction.toRingHom D w.ResidueField σ with commutes' := hfix σ }
    have hres : IsLocalRing.residue B ⟨(σ : N ≃ₐ[K] N) ζ, hmemB _ (hσpow σ)⟩ = f zbar := by
      change _ = σ • zbar
      rw [hzbar, ← IsLocalRing.ResidueField.residue_smul]
      rfl
    rw [Polynomial.mem_rootSet_of_ne hP0, hres, Polynomial.aeval_algHom_apply, minpoly.aeval,
      map_zero]
  rw [MulAction.index_stabilizer]
  set g : N → w.ResidueField := fun x =>
    if hx : x ^ M = 1 then IsLocalRing.residue B ⟨x, hmemB x hx⟩ else 0 with hg
  have hmaps : Set.MapsTo g (MulAction.orbit D ζ) (P.rootSet w.ResidueField) := by
    rintro _ ⟨σ, rfl⟩
    have hx : ((σ : N ≃ₐ[K] N) ζ) ^ M = 1 := hσpow σ
    change g ((σ : N ≃ₐ[K] N) ζ) ∈ _
    rw [hg]
    simp only [hx, ↓reduceDIte]
    exact hroot σ
  have hinj : Set.InjOn g (MulAction.orbit D ζ) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨σ', rfl⟩ h
    have hx : ((σ : N ≃ₐ[K] N) ζ) ^ M = 1 := hσpow σ
    have hx' : ((σ' : N ≃ₐ[K] N) ζ) ^ M = 1 := hσpow σ'
    change g ((σ : N ≃ₐ[K] N) ζ) = g ((σ' : N ≃ₐ[K] N) ζ) at h
    rw [hg] at h
    simp only [hx, hx', ↓reduceDIte] at h
    have := eq_of_pow_eq_one_of_residue_eq hM hMw (ζ := ⟨_, hmemB _ hx⟩) (ξ := ⟨_, hmemB _ hx'⟩)
      (Subtype.ext (by simpa using hx)) (Subtype.ext (by simpa using hx')) h
    exact congrArg Subtype.val this
  have hfin : (P.rootSet w.ResidueField).Finite := (P.rootSet w.ResidueField).toFinite
  calc (MulAction.orbit D ζ).ncard ≤ (P.rootSet w.ResidueField).ncard :=
        Set.ncard_le_ncard_of_injOn g hmaps hinj hfin
    _ ≤ P.natDegree := by
        rw [Polynomial.rootSet, Set.ncard_coe_finset]
        refine (Multiset.toFinset_card_le _).trans ?_
        exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le)
    _ ≤ w.inertiaDeg K := minpoly.natDegree_le zbar

end Conjugation

section GlobalFunctionField

-- Let `M ≠ 0` be a unit of a nontrivial `A` and `ϖ ^ M` a uniformizer of `A ∩ K`. For every `M`-th
-- root of unity `ζ`, some element of the decomposition group of `A` fixes all `M`-th roots of unity
-- and maps `ϖ` to `ζ * ϖ`.
theorem exists_mem_decompositionSubgroup_apply_eq_mul_of_irreducible {F K K' : Type*}
    [Field F] [Finite F] [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K]
    [Algebra K K'] [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {M : ℕ}
    (hM : M ≠ 0) (hMA : (M : K') ∉ A.nonunits) (π₀ : A.comap (algebraMap K K'))
    (hπ₀ : Irreducible π₀) {ϖ : K'} (hϖ : ϖ ^ M = algebraMap K K' π₀) :
    ∀ ζ : K', ζ ^ M = 1 → ∃ τ ∈ A.decompositionSubgroup K,
      (∀ η : K', η ^ M = 1 → τ η = η) ∧ τ ϖ = ζ * ϖ := by
  classical
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := K)
  have hBv : A.comap (algebraMap K K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set v := placeOfValuationSubring (F := F) (A.comap (algebraMap K K')) hBv with hv
  set π : K := (π₀ : K) with hπ
  have hπ0 : π ≠ 0 := by simpa [hπ, ne_eq, ZeroMemClass.coe_eq_zero] using hπ₀.ne_zero
  have hvπ : v.ord π = 1 := v.ord_coe_irreducible hπ₀
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hMK : (M : K') ≠ 0 := by
    intro h
    apply hMA
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  have : NeZero (M : K') := ⟨hMK⟩
  have : NeZero M := ⟨hM⟩
  have hMKK : (M : K) ≠ 0 := fun h => hMK (by rw [← map_natCast (algebraMap K K'), h, map_zero])
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow hM] at hϖ
    exact hπ0 ((map_eq_zero_iff _ (algebraMap K K').injective).mp hϖ.symm)
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' M
  intro ζ hζ
  -- the splitting field `N` of `X ^ M - π`
  set P : Polynomial K := Polynomial.X ^ M - Polynomial.C π with hP
  have hPsep : P.Separable := Polynomial.separable_X_pow_sub_C π hMKK hπ0
  have hsplit : (P.map (algebraMap K K')).Splits := IsSepClosed.splits_codomain P hPsep
  set N : IntermediateField K K' := IntermediateField.adjoin K (P.rootSet K') with hN
  have : Polynomial.IsSplittingField K N P :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional K N := Polynomial.IsSplittingField.finiteDimensional N P
  have : Normal K N := Normal.of_isSplittingField P
  have : Algebra.IsSeparable K N := Algebra.isSeparable_tower_bot_of_isSeparable K N K'
  have : IsGalois K N := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hP0 : P ≠ 0 := hPsep.ne_zero
  have hroots : ∀ y : K', y ∈ P.rootSet K' ↔ y ^ M = algebraMap K K' π := by
    intro y
    rw [Polynomial.mem_rootSet_of_ne hP0, hP, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, sub_eq_zero]
  have hϖN : ϖ ∈ N := IntermediateField.subset_adjoin K _ ((hroots ϖ).mpr hϖ)
  have hζϖN : ζ₀ * ϖ ∈ N := IntermediateField.subset_adjoin K _
    ((hroots _).mpr (by rw [mul_pow, hζ₀.pow_eq_one, one_mul, hϖ]))
  have hζ₀N : ζ₀ ∈ N := by
    have := div_mem hζϖN hϖN
    rwa [mul_div_cancel_right₀ _ hϖ0] at this
  have hμN : ∀ η : K', η ^ M = 1 → η ∈ N := by
    intro η hη
    obtain ⟨j, -, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one hη
    exact pow_mem hζ₀N j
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
  -- `e(W) ≥ M`
  set ϖ' : N := ⟨ϖ, hϖN⟩ with hϖ'
  have hϖ'0 : ϖ' ≠ 0 := fun h => hϖ0 (congrArg Subtype.val h)
  have hϖ'pow : ϖ' ^ M = algebraMap K N π := Subtype.ext (by simpa [hϖ'] using hϖ)
  have hord : (W.ramificationIndex K : ℤ) = M * W.ord ϖ' := by
    have h1 := W.ord_restrict (F := K) π
    rw [hWv, hvπ, mul_one, ← hϖ'pow, ← zpow_natCast, W.ord_zpow] at h1
    exact h1.symm
  have he_pos := W.ramificationIndex_pos (F := K)
  have heM : M ≤ W.ramificationIndex K := by
    have h2 : (0 : ℤ) < M * W.ord ϖ' := by rw [← hord]; exact_mod_cast he_pos
    have h3 : 0 < W.ord ϖ' := pos_of_mul_pos_right h2 (by positivity)
    have h4 : (M : ℤ) ≤ M * W.ord ϖ' := le_mul_of_one_le_right (by positivity) h3
    rw [← hord] at h4
    exact_mod_cast h4
  -- the stabiliser `H` of `ζ₀` in the decomposition group of `W`
  set D := W.toValuationSubring.decompositionSubgroup K with hD
  have hcard := card_stabilizer_eq_ramificationIndex_mul_inertiaDeg (F₀ := F) (K := K) W
  set ζ₀' : N := ⟨ζ₀, hζ₀N⟩ with hζ₀'
  have hζ₀'pow : ζ₀' ^ M = 1 := Subtype.ext (by simpa [hζ₀'] using hζ₀.pow_eq_one)
  have hMW : (M : N) ∉ W.toValuationSubring.nonunits := by
    intro h
    apply hMA
    have := (mem_nonunits_comap_iff (algebraMap N K') A (M : N)).mp h
    simpa using this
  set H := MulAction.stabilizer D ζ₀' with hH
  have hindex := index_stabilizer_le_inertiaDeg (F₀ := F) (K := K) W hM hMW hζ₀'pow
  have hf_pos : 0 < W.inertiaDeg K := by
    have h1 := Place.deg_restrict_mul_inertiaDeg (F := K) W
    have h2 := IsCurveOver.one_le_deg W
    rcases Nat.eq_zero_or_pos (W.inertiaDeg K) with h | h
    · rw [h, mul_zero] at h1; omega
    · exact h
  have hHcard : M ≤ Nat.card H := by
    have h1 := Subgroup.card_mul_index H
    rw [hcard] at h1
    by_contra hlt
    push Not at hlt
    have h2 : Nat.card H * H.index < M * W.inertiaDeg K :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hindex) (Nat.mul_lt_mul_of_pos_right hlt hf_pos)
    have h3 : M * W.inertiaDeg K ≤ W.ramificationIndex K * W.inertiaDeg K :=
      Nat.mul_le_mul_right _ heM
    omega
  -- an element of `Gal(N/K)` fixing `ϖ'` and `ζ₀'` is trivial
  have hgen : ∀ σ : N ≃ₐ[K] N, σ ϖ' = ϖ' → σ ζ₀' = ζ₀' → σ = 1 := by
    intro σ h1 h2
    have hcomp : N.val.comp σ.toAlgHom = N.val.comp (1 : N ≃ₐ[K] N).toAlgHom := by
      refine IntermediateField.adjoin_algHom_ext K fun y hy => ?_
      have hy' := (hroots y).mp hy
      have hyN : y ∈ N := IntermediateField.subset_adjoin K _ hy
      have hyϖ : (y / ϖ) ^ M = 1 := by rw [div_pow, hy', ← hϖ, div_self (pow_ne_zero _ hϖ0)]
      obtain ⟨j, -, hj⟩ := hζ₀.eq_pow_of_pow_eq_one hyϖ
      have hyeq : (⟨y, hyN⟩ : N) = ζ₀' ^ j * ϖ' :=
        Subtype.ext (by
          change y = ζ₀ ^ j * ϖ
          rw [hj, div_mul_cancel₀ _ hϖ0])
      change ((σ ⟨y, hyN⟩ : N) : K') = ((⟨y, hyN⟩ : N) : K')
      rw [hyeq, map_mul, map_pow, h1, h2]
    ext x
    exact congrArg (fun φ : N →ₐ[K] K' => φ x) hcomp
  -- the ratio map on `H`
  have hratio : ∀ σ : H, ((σ : D) : N ≃ₐ[K] N) ϖ' / ϖ' ∈ Polynomial.nthRootsFinset M (1 : N) := by
    intro σ
    rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hM), div_pow, ← map_pow, hϖ'pow,
      AlgEquiv.commutes, div_self (by rw [← hϖ'pow]; exact pow_ne_zero _ hϖ'0)]
  let r : H → Polynomial.nthRootsFinset M (1 : N) := fun σ => ⟨_, hratio σ⟩
  have hrinj : Function.Injective r := by
    intro σ₁ σ₂ h
    have h1 : ((σ₁ : D) : N ≃ₐ[K] N) ϖ' = ((σ₂ : D) : N ≃ₐ[K] N) ϖ' :=
      (div_left_inj₀ hϖ'0).mp (congrArg Subtype.val h)
    have hfix1 : ((σ₁ : D) : N ≃ₐ[K] N) ζ₀' = ζ₀' := σ₁.2
    have hfix2 : ((σ₂ : D) : N ≃ₐ[K] N) ζ₀' = ζ₀' := σ₂.2
    have h3 := hgen (((σ₂ : D) : N ≃ₐ[K] N)⁻¹ * ((σ₁ : D) : N ≃ₐ[K] N))
      (by rw [AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
      (by rw [AlgEquiv.mul_apply, hfix1, ← hfix2, ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply, hfix2])
    apply Subtype.ext
    apply Subtype.ext
    exact (inv_mul_eq_one.mp h3).symm
  have hζ₀'prim : IsPrimitiveRoot ζ₀' M :=
    IsPrimitiveRoot.of_map_of_injective (f := N.val) hζ₀ N.val.injective
  have hcardR := hζ₀'prim.card_nthRootsFinset
  have : Fintype H := Fintype.ofFinite H
  have hsurj : Function.Surjective r := by
    have hle : Fintype.card H ≤ Fintype.card (Polynomial.nthRootsFinset M (1 : N)) :=
      Fintype.card_le_of_injective r hrinj
    rw [Fintype.card_coe, hcardR] at hle
    have hge : M ≤ Fintype.card H := by rw [← Nat.card_eq_fintype_card]; exact hHcard
    refine ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hrinj, ?_⟩).2
    rw [Fintype.card_coe, hcardR]
    omega
  -- `ζ` as a ratio
  set ζ' : N := ⟨ζ, hμN ζ hζ⟩ with hζ'def
  have hζ'R : ζ' ∈ Polynomial.nthRootsFinset M (1 : N) := by
    rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hM)]
    exact Subtype.ext (by simpa [hζ'def] using hζ)
  obtain ⟨σ, hσ⟩ := hsurj ⟨ζ', hζ'R⟩
  set σ₀ : N ≃ₐ[K] N := ((σ : D) : N ≃ₐ[K] N) with hσ₀
  have hσ₀D : σ₀ ∈ D := (σ : D).2
  have hσ₀ζ : σ₀ ζ₀' = ζ₀' := σ.2
  have hσ₀ϖ : σ₀ ϖ' = ζ' * ϖ' := by
    have h1 : σ₀ ϖ' / ϖ' = ζ' := congrArg Subtype.val hσ
    rw [← h1, div_mul_cancel₀ _ hϖ'0]
  -- lift `σ₀` to the decomposition group of `A`
  set τ₀ : K' ≃ₐ[K] K' := σ₀.liftNormal K' with hτ₀def
  have hτ₀ : ∀ x : N, τ₀ (x : K') = ((σ₀ x : N) : K') := fun x =>
    AlgEquiv.liftNormal_commutes σ₀ K' x
  have hcomap : (τ₀ • A).comap (algebraMap N K') = A.comap (algebraMap N K') := by
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : τ₀⁻¹ (x : K') = ((σ₀⁻¹ x : N) : K') := by
      apply τ₀.injective
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hτ₀, ← AlgEquiv.mul_apply,
        mul_inv_cancel, AlgEquiv.one_apply]
    change τ₀⁻¹ (x : K') ∈ A ↔ (x : K') ∈ A
    rw [hinv]
    exact (W.toValuationSubring.subMulAction K).smul_mem_iff' (⟨σ₀, hσ₀D⟩ : D)⁻¹
  have : IsDiscreteValuationRing ((τ₀ • A).comap (algebraMap N K')) := by
    rw [hcomap]
    exact (inferInstance : IsDiscreteValuationRing W.toValuationSubring)
  have : IsSepClosure N K' :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K N K'⟩
  obtain ⟨h', hh'⟩ := exists_smul_eq_of_comap_eq (E := N) (τ₀ • A) A hcomap
  have hh'N : ∀ x : N, h' (x : K') = x := fun x => h'.commutes x
  refine ⟨h'.restrictScalars K * τ₀, ?_, ?_, ?_⟩
  · change (h'.restrictScalars K * τ₀) • A = A
    have e : ∀ B : ValuationSubring K', (h'.restrictScalars K) • B = h' • B := fun B => by
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    rw [mul_smul, e, hh']
  · intro η hη
    have hηN := hμN η hη
    obtain ⟨j, -, hj⟩ := hζ₀.eq_pow_of_pow_eq_one hη
    have hηeq : (⟨η, hηN⟩ : N) = ζ₀' ^ j := Subtype.ext (by simp [hζ₀', ← hj])
    change h' (τ₀ ((⟨η, hηN⟩ : N) : K')) = η
    rw [hτ₀, hh'N, hηeq, map_pow, hσ₀ζ]
    simp [hζ₀', hj]
  · change h' (τ₀ ((ϖ' : N) : K')) = ζ * ϖ
    rw [hτ₀, hh'N, hσ₀ϖ]
    rfl

-- Let `M ≠ 0` be a unit of a nontrivial `A`. There is a `ϖ ≠ 0` with `ϖ ^ M` in `K` such that, for
-- every `M`-th root of unity `ζ`, some element of the decomposition group of `A` fixes all `M`-th
-- roots of unity and maps `ϖ` to `ζ * ϖ`.
theorem exists_mem_decompositionSubgroup_apply_eq_mul {F K K' : Type*} [Field F] [Finite F]
    [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K']
    [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {M : ℕ} (hM : M ≠ 0)
    (hMA : (M : K') ∉ A.nonunits) :
    ∃ (c : K) (ϖ : K'), ϖ ≠ 0 ∧ ϖ ^ M = algebraMap K K' c ∧
      ∀ ζ : K', ζ ^ M = 1 → ∃ τ ∈ A.decompositionSubgroup K,
        (∀ η : K', η ^ M = 1 → τ η = η) ∧ τ ϖ = ζ * ϖ := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  have hBv : A.comap (algebraMap K K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible
    (placeOfValuationSubring (F := F) (A.comap (algebraMap K K')) hBv).toValuationSubring
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hMK : (M : K') ≠ 0 := by
    intro h
    apply hMA
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  have : NeZero (M : K') := ⟨hMK⟩
  obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K K' π₀) M
  have hπ0 : (π₀ : K) ≠ 0 := by simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ₀.ne_zero
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow hM] at hϖ
    exact hπ0 ((map_eq_zero_iff _ (algebraMap K K').injective).mp hϖ.symm)
  exact ⟨π₀, ϖ, hϖ0, hϖ,
    exists_mem_decompositionSubgroup_apply_eq_mul_of_irreducible (F := F) A hA hM hMA π₀ hπ₀ hϖ⟩

end GlobalFunctionField

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
