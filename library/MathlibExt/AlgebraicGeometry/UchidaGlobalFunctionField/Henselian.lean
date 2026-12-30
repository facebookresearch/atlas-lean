/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.FixedFieldValuation
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerValuation
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalType
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Transitivity
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.PlacesOfClosure
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import MathlibExt.RingTheory.Valuation.CommonExtension

/-!
# Subgroups of local type lie in decomposition groups

Let `K` be a global function field with separable closure `K'` and `ℓ` a prime different from its
characteristic. If `1 + x` is an `ℓ`-th power for every nonzero `x` of the maximal ideal of a
valuation subring `A` of the fixed field of a closed pro-`ℓ` subgroup `T` of `Gal(K'/K)`, then `T`
lies in the decomposition group of every extension of `A` to `K'`. Hence, for `ℓ > 3`, a closed
subgroup of local type lies in the decomposition group of a nontrivial valuation subring, and a
topological isomorphism of the absolute Galois groups of two global function fields maps the
decomposition group of every nontrivial valuation subring into the decomposition group of a
nontrivial valuation subring.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

private theorem exists_char_of_ne_top {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]
    (hG : ∀ g : G, IsProPowElement ℓ g) (D : Subgroup G) (hDc : IsClosed (D : Set G))
    (hD : D ≠ ⊤) :
    ∃ ψ : G →* Multiplicative (ZMod ℓ), IsOpen (ψ.ker : Set G) ∧ D ≤ ψ.ker ∧ ∃ g, ψ g ≠ 1 := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ ∉ D := by
    by_contra h
    push Not at h
    exact hD (eq_top_iff.mpr fun g _ => h g)
  have hU : IsOpen {t : G | g₀ * t ∉ D} := hDc.isOpen_compl.preimage (continuous_const_mul g₀)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using hg₀)
  have hQ : IsPGroup ℓ (G ⧸ N.toSubgroup) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H t =>
      obtain ⟨k, hk⟩ := hG t N.toSubgroup N.isOpen
      exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  have : Group.IsNilpotent (G ⧸ N.toSubgroup) := hQ.isNilpotent
  set S := D.map (QuotientGroup.mk' N.toSubgroup)
  have hS : S ≠ ⊤ := by
    intro h
    obtain ⟨d, hd, hdg⟩ := Subgroup.mem_map.mp (h ▸ Subgroup.mem_top (g₀ : G ⧸ N.toSubgroup))
    have hn : g₀⁻¹ * d ∈ N.toSubgroup := by
      have := QuotientGroup.eq.mp hdg
      simpa using N.toSubgroup.inv_mem this
    exact hN hn (by simpa using hd)
  obtain ⟨M, hMc, hSM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom S).resolve_left hS
  have hMn : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hMc
  have hcard : Nat.card ((G ⧸ N.toSubgroup) ⧸ M) = ℓ := by
    rw [← Subgroup.index_eq_card]
    exact hQ.isCoatom_iff_index_eq_prime.mp hMc
  let e := mulEquivOfPrimeCardEq hcard
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod ℓ))
  let ψ : G →* Multiplicative (ZMod ℓ) :=
    e.toMonoidHom.comp ((QuotientGroup.mk' M).comp (QuotientGroup.mk' N.toSubgroup))
  have hψ : ∀ t, ψ t = 1 ↔ (t : G ⧸ N.toSubgroup) ∈ M := fun t => by
    change e _ = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨ψ, Subgroup.isOpen_mono (fun t ht => ?_) N.isOpen, fun d hd => ?_, ?_⟩
  · rw [MonoidHom.mem_ker, hψ, (QuotientGroup.eq_one_iff t).mpr ht]
    exact M.one_mem
  · rw [MonoidHom.mem_ker, hψ]
    exact hSM ⟨d, hd, rfl⟩
  · obtain ⟨q, hq⟩ : ∃ q, q ∉ M := by
      by_contra h
      push Not at h
      exact hMc.1 (eq_top_iff.mpr fun q _ => h q)
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨t, fun h1 => hq ((hψ t).mp h1)⟩

section Field

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

open IntermediateField
open scoped Pointwise

private theorem isClosed_setOf_smul_eq (C₁ C₂ : ValuationSubring K') :
    IsClosed {u : Gal(K'/K) | u • C₁ = C₂} := by
  have h : {u : Gal(K'/K) | u • C₁ = C₂} =
      ⋂ x : K', {u : Gal(K'/K) | (u⁻¹ x ∈ C₁ ↔ x ∈ C₂)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, SetLike.ext_iff,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  rw [h]
  refine isClosed_iInter fun x => ?_
  have hinv : Continuous (fun g : Gal(K'/K) => g⁻¹) := continuous_inv
  by_cases hx : x ∈ C₂
  · simp only [hx, iff_true]
    exact (isClosed_setOf_apply_mem x (C₁ : Set K')).preimage hinv
  · simp only [hx, iff_false]
    exact (isClosed_setOf_apply_mem x (C₁ : Set K')ᶜ).preimage hinv

-- Two valuation subrings of `K'`, the first nontrivial, with the same elements in an intermediate
-- field `L` are conjugate by an automorphism that fixes `L`.
theorem exists_fixing_smul_eq (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (L : IntermediateField K K')
    (C₁ C₂ : ValuationSubring K') (hC₁ : C₁ ≠ ⊤) (h : ∀ z ∈ L, z ∈ C₁ ↔ z ∈ C₂) :
    ∃ u : Gal(K'/K), (∀ z ∈ L, u z = z) ∧ u • C₁ = C₂ := by
  classical
  let Z : Finset L → Set Gal(K'/K) := fun S =>
    {u | (∀ s ∈ S, u (s : K') = s) ∧ u • C₁ = C₂}
  have hZc : ∀ S, IsClosed (Z S) := fun S => by
    have : Z S = (⋂ s ∈ S, {u : Gal(K'/K) | u (s : K') ∈ ({(s : K')} : Set K')}) ∩
        {u | u • C₁ = C₂} := by
      ext u
      simp [Z]
    rw [this]
    exact (isClosed_biInter fun s _ => isClosed_setOf_apply_mem _ _).inter
      (isClosed_setOf_smul_eq C₁ C₂)
  have hZne : ∀ S, (Z S).Nonempty := fun S => by
    set M := IntermediateField.adjoin K ((S.image Subtype.val : Finset K') : Set K')
    have hML : M ≤ L := IntermediateField.adjoin_le_iff.mpr fun z hz => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
      exact s.2
    have : FiniteDimensional K M :=
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
    let : Algebra (RatFunc F) M := ((algebraMap K M).comp (algebraMap (RatFunc F) K)).toAlgebra
    have : IsScalarTower (RatFunc F) K M := IsScalarTower.of_algebraMap_eq' rfl
    have : FunctionField F M := Module.Finite.trans K M
    let : Algebra F M := ((algebraMap (RatFunc F) M).comp (algebraMap F (RatFunc F))).toAlgebra
    have : IsScalarTower F (RatFunc F) M := IsScalarTower.of_algebraMap_eq' rfl
    have hC₁M : C₁.comap (algebraMap M K') ≠ ⊤ := comap_ne_top_of_ne_top C₁ hC₁
    have : IsDiscreteValuationRing (C₁.comap (algebraMap M K')) :=
      (inferInstance : IsDiscreteValuationRing
        (placeOfValuationSubring (F := F) _ hC₁M).toValuationSubring)
    have : IsSepClosure M K' :=
      ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K M K'⟩
    have hcomap : C₁.comap (algebraMap M K') = C₂.comap (algebraMap M K') := by
      ext z
      simp only [ValuationSubring.mem_comap]
      exact h _ (hML z.2)
    obtain ⟨u, hu⟩ := exists_smul_eq_of_comap_eq (E := M) C₁ C₂ hcomap
    refine ⟨u.restrictScalars K, fun s hs => ?_, ?_⟩
    · have hsM : (s : K') ∈ M :=
        IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
      exact u.commutes ⟨s, hsM⟩
    · rw [← hu]
      ext z
      simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
  have hdir : Directed (· ⊇ ·) Z := fun S₁ S₂ => ⟨S₁ ∪ S₂,
    fun u hu => ⟨fun s hs => hu.1 s (Finset.mem_union_left _ hs), hu.2⟩,
    fun u hu => ⟨fun s hs => hu.1 s (Finset.mem_union_right _ hs), hu.2⟩⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z hdir
    hZne (fun S => (hZc S).isCompact) hZc
  rw [Set.mem_iInter] at hu
  exact ⟨u, fun z hz => (hu {⟨z, hz⟩}).1 _ (Finset.mem_singleton_self _), (hu ∅).2⟩

-- For a prime `ℓ` invertible in `K'` and a closed pro-`ℓ` subgroup `T`: if `1 + x` is an `ℓ`-th
-- power for every nonzero `x` of the maximal ideal of a valuation subring `A` of the fixed field of
-- `T`, then `T` lies in the decomposition group of every valuation subring of `K'` over `A`.
private theorem le_decompositionSubgroup_of_comap_eq (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (T : Subgroup Gal(K'/K))
    (hTc : IsClosed (T : Set Gal(K'/K))) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K') ≠ 0) (hTl : ∀ t : T, IsProPowElement ℓ t) (A : ValuationSubring (fixedField T))
    (hA : ∀ x : fixedField T, x⁻¹ ∉ A → ∃ y : fixedField T, y ^ ℓ = 1 + x)
    (B : ValuationSubring K') (hB : B.comap (algebraMap (fixedField T) K') = A) :
    T ≤ B.decompositionSubgroup K := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  by_cases hBtop : B = ⊤
  · intro t _
    rw [hBtop, ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext z
    simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_top]
  by_contra hTD
  have hfix : ∀ y : (fixedField T), ∀ t ∈ T, t (y : K') = y := fun y =>
    (IntermediateField.mem_fixedField_iff _ _).mp y.2
  have hmem : ∀ y : K', (∀ t ∈ T, t y = y) → y ∈ (fixedField T) := fun y hy =>
    (IntermediateField.mem_fixedField_iff _ _).mpr hy
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  have hTζ : ∀ t ∈ T, t ζ = ζ := fun t ht => apply_eq_self_of_isProPowElement hℓ
    ((hTl ⟨t, ht⟩).map T.subtype continuous_subtype_val) hζ
  -- the elements of `T` fixing `B`
  set D : Subgroup T := (B.decompositionSubgroup K).subgroupOf T
  have hDc : IsClosed (D : Set T) :=
    (isClosed_decompositionSubgroup B).preimage continuous_subtype_val
  have hDT : D ≠ ⊤ := by
    intro h
    apply hTD
    intro t ht
    have : (⟨t, ht⟩ : T) ∈ D := h ▸ Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.mp this
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc.isCompact
  obtain ⟨ψ, hψo, hDψ, g, hg⟩ := exists_char_of_ne_top hTl D hDc hDT
  obtain ⟨α, hα0, hαT, hαk, η, hηℓ, hη1, hgα⟩ :=
    exists_kummer_generator hℓ hℓK T hTc hζ hTζ ψ hψo hg
  have hμT : ∀ ω : K', ω ^ ℓ = 1 → ∀ t ∈ T, t ω = ω := fun ω hω t ht => by
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hω
    rw [map_pow, hTζ t ht]
  have hηT : ∀ t ∈ T, t η = η := hμT η hηℓ
  set x : (fixedField T) := ⟨α ^ ℓ, hmem _ hαT⟩
  have hx : α ^ ℓ = algebraMap (fixedField T) K' x := rfl
  have hxn : ∀ y : (fixedField T), y ^ ℓ ≠ x := by
    intro y hy
    have hy' : algebraMap (fixedField T) K' y ^ ℓ = α ^ ℓ := by rw [← map_pow, hy, hx]
    have hy0 : algebraMap (fixedField T) K' y ≠ 0 := by
      intro h0
      rw [h0, zero_pow hℓ.ne_zero] at hy'
      exact pow_ne_zero ℓ hα0 hy'.symm
    have h1 : (α / algebraMap (fixedField T) K' y) ^ ℓ = 1 := by
      rw [div_pow, ← hy', div_self (pow_ne_zero _ hy0)]
    have h2 : (g : Gal(K'/K)) (algebraMap (fixedField T) K' y) =
        algebraMap (fixedField T) K' y := hfix y g g.2
    have h3 := hμT _ h1 g g.2
    rw [map_div₀, hgα, h2, div_eq_div_iff hy0 hy0] at h3
    exact hη1 (mul_right_cancel₀ hα0 ((mul_right_cancel₀ hy0 h3).trans (one_mul α).symm))
  -- `B` and `g • B` both lie over `A`
  have hgB : ((g : Gal(K'/K)) • B).comap (algebraMap (fixedField T) K') = A := by
    rw [← hB]
    ext y
    simp only [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change (g : Gal(K'/K))⁻¹ (y : K') ∈ B ↔ (y : K') ∈ B
    rw [hfix y _ (T.inv_mem g.2)]
  -- so they agree on `(fixedField T)(α)`
  set L : IntermediateField K K' := (IntermediateField.adjoin (fixedField T) {α}).restrictScalars K
  have hEL : ∀ y : (fixedField T), (y : K') ∈ L := fun y =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin (fixedField T) {α}) y
  have hαL : α ∈ L := IntermediateField.mem_adjoin_simple_self (fixedField T) α
  have hq : (Polynomial.X ^ ℓ - Polynomial.C x).Monic :=
    Polynomial.monic_X_pow_sub_C x hℓ.ne_zero
  have hqα : Polynomial.aeval α (Polynomial.X ^ ℓ - Polynomial.C x) = 0 := by
    simp [hx]
  have hLsum : ∀ z ∈ L, ∃ a : ℕ → (fixedField T),
      z = ∑ i ∈ Finset.range ℓ, algebraMap (fixedField T) K' (a i) * α ^ i := by
    intro z hz
    have hz' : z ∈ (IntermediateField.adjoin (fixedField T) {α}).toSubalgebra := hz
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.isAlgebraic ⟨_, hq, by simpa [Polynomial.aeval_def] using hqα⟩),
      Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨p, rfl⟩ := hz'
    refine ⟨(p %ₘ (Polynomial.X ^ ℓ - Polynomial.C x)).coeff, ?_⟩
    have hdeg : (p %ₘ (Polynomial.X ^ ℓ - Polynomial.C x)).natDegree < ℓ := by
      have h1 : Polynomial.X ^ ℓ - Polynomial.C x ≠ 1 := fun h1 => by
        have := Polynomial.natDegree_X_pow_sub_C (n := ℓ) (a := x)
        rw [h1, Polynomial.natDegree_one] at this
        exact hℓ.ne_zero this.symm
      simpa using Polynomial.natDegree_modByMonic_lt p hq h1
    change Polynomial.aeval α p = _
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root hqα,
      Polynomial.aeval_eq_sum_range' hdeg]
    simp only [Algebra.smul_def]
  have hLB : ∀ z ∈ L, z ∈ (g : Gal(K'/K)) • B ↔ z ∈ B := by
    intro z hz
    obtain ⟨a, rfl⟩ := hLsum z hz
    exact mem_iff_mem_of_kummer hℓ hA hx hxn _ B hgB hB a
  have hgBtop : (g : Gal(K'/K)) • B ≠ ⊤ := by
    intro htop
    apply hBtop
    have := congrArg (fun C => (g : Gal(K'/K))⁻¹ • C) htop
    simpa [smul_top] using this
  -- an element of `Gal(K'/(fixedField T)(α))` carrying `g • B` to `B`
  obtain ⟨u, hu, hugB⟩ := exists_fixing_smul_eq F L _ B hgBtop hLB
  have huT : u ∈ T := by
    have := InfiniteGalois.fixingSubgroup_fixedField (k := K) (K := K') ⟨T, hTc⟩
    change u ∈ (⟨T, hTc⟩ : ClosedSubgroup Gal(K'/K)).1
    rw [← this, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact hu y (hEL ⟨y, hy⟩)
  have hugD : (⟨u * g, T.mul_mem huT g.2⟩ : T) ∈ D := by
    rw [Subgroup.mem_subgroupOf]
    change (u * (g : Gal(K'/K))) • B = B
    rw [mul_smul, hugB]
  have h1 : (u * (g : Gal(K'/K))) α = α := hαk _ (hDψ hugD)
  rw [AlgEquiv.mul_apply, hgα, map_mul, hu α hαL, hηT u huT] at h1
  exact hη1 (mul_right_cancel₀ hα0 (h1.trans (one_mul α).symm))

private theorem exists_le_decompositionSubgroup_of_isLocalType (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (T : Subgroup Gal(K'/K))
    (hTc : IsClosed (T : Set Gal(K'/K))) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3)
    (hℓp : ℓ ≠ ringChar F) (hT : IsLocalType ℓ T) :
    ∃ B : ValuationSubring K', B ≠ ⊤ ∧ T ≤ B.decompositionSubgroup K := by
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have hpℓ : ¬ p ∣ ℓ := fun hd => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hℓK : (ℓ : K') ≠ 0 := fun h0 => hpℓ ((CharP.cast_eq_zero_iff K' p ℓ).mp h0)
  obtain ⟨A, hA, hA1⟩ := exists_valuationSubring_fixedField hℓ hℓ2 hℓ3 hℓK T hTc hT
  obtain ⟨B, hB⟩ := A.exists_comap_eq (algebraMap (fixedField T) K')
  refine ⟨B, fun htop => hA ?_, le_decompositionSubgroup_of_comap_eq F T hTc hℓ hℓK
    hT.proPow A hA1 B hB⟩
  rw [← hB, htop]
  ext x
  simp

end Field

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open Internal
open scoped Pointwise

-- A topological group isomorphism restricts to a homeomorphism of subgroups.
private theorem isHomeomorph_subgroupMap {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (ϕ : G ≃* H) (hϕ : IsHomeomorph ϕ) (T : Subgroup G) :
    IsHomeomorph (ϕ.subgroupMap T) := by
  have hs : Continuous (⇑ϕ.symm) := by
    have : (⇑(hϕ.homeomorph ϕ).symm : H → G) = ⇑ϕ.symm := by
      funext x
      apply ϕ.injective
      rw [MulEquiv.apply_symm_apply]
      exact (hϕ.homeomorph ϕ).apply_symm_apply x
    rw [← this]
    exact (hϕ.homeomorph ϕ).symm.continuous
  have hc : Continuous (ϕ.subgroupMap T) :=
    (hϕ.continuous.comp continuous_subtype_val).subtype_mk _
  have hc' : Continuous (ϕ.subgroupMap T).symm := by
    apply continuous_induced_rng.2
    have : (Subtype.val ∘ (ϕ.subgroupMap T).symm) = ⇑ϕ.symm ∘ Subtype.val := by
      funext y
      apply ϕ.injective
      simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
      rw [← MulEquiv.coe_subgroupMap_apply, MulEquiv.apply_symm_apply]
    rw [this]
    exact hs.comp continuous_subtype_val
  exact (Homeomorph.mk (ϕ.subgroupMap T).toEquiv hc hc').isHomeomorph

-- A topological isomorphism of the absolute Galois groups of two global function fields maps the
-- decomposition group of a nontrivial valuation subring into the decomposition group of a
-- nontrivial valuation subring.
theorem exists_decompositionSubgroup_map_le_of_localGlobal
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ) (A : ValuationSubring K₁') (hA : A ≠ ⊤) :
    ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom ≤ B.decompositionSubgroup K₂ := by
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (max (max (ringChar F₁) (ringChar F₂)) 3 + 1)
  have hℓ2 : ℓ ≠ 2 := by omega
  have hℓ3 : ℓ ≠ 3 := by omega
  have hℓ₁ : ℓ ≠ ringChar F₁ := by omega
  have hℓ₂ : ℓ ≠ ringChar F₂ := by omega
  obtain ⟨T, -, hTc, hT, s₀, hs₀T, hs₀I, hs₀1⟩ :=
    exists_isLocalType_le_decompositionSubgroup (K := K₁) F₁ A hA hℓ hℓ2 hℓ₁
  have hT' : IsLocalType ℓ (T.map ϕ.toMonoidHom) :=
    hT.of_mulEquiv (ϕ.subgroupMap T) (isHomeomorph_subgroupMap ϕ he T)
  have hTc' : IsClosed ((T.map ϕ.toMonoidHom : Subgroup Gal(K₂'/K₂)) : Set Gal(K₂'/K₂)) := by
    rw [Subgroup.coe_map]
    exact he.isClosedMap _ hTc
  obtain ⟨B, hB, hTB⟩ :=
    exists_le_decompositionSubgroup_of_isLocalType (K := K₂) F₂ _ hTc' hℓ hℓ2 hℓ3 hℓ₂ hT'
  refine ⟨B, hB, ?_⟩
  have hM : IsClosed ((B.decompositionSubgroup K₂).comap ϕ.toMonoidHom : Set Gal(K₁'/K₁)) :=
    (isClosed_decompositionSubgroup (K := K₂) B).preimage he.continuous
  have hTM : T ≤ (B.decompositionSubgroup K₂).comap ϕ.toMonoidHom := fun s hs =>
    hTB ⟨s, hs, rfl⟩
  have key := decompositionSubgroup_le_of_absorbing F₁ A hA hℓ hℓ2 hℓ₁ hs₀I hs₀1
    ((hT.proPow ⟨s₀, hs₀T⟩).map T.subtype continuous_subtype_val) _ hM (hTM hs₀T)
    fun h _ ⟨s, hsM, hs1, hsl₀, hsh⟩ => by
    have hsl : IsProPowElement ℓ (ϕ s) := hsl₀.map ϕ.toMonoidHom he.continuous
    have h1 : ϕ s ∈ B.decompositionSubgroup K₂ := hsM
    have h2 : ϕ s ∈ (ϕ h • B).decompositionSubgroup K₂ := by
      have h3 : ϕ (h⁻¹ * s * h) • B = B := hsh
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h3
      exact h3
    have hB2 : ϕ h • B ≠ ⊤ := by
      intro htop
      apply hB
      have := congrArg (fun C => (ϕ h)⁻¹ • C) htop
      simpa [smul_top] using this
    have heq := eq_of_mem_decompositionSubgroup_of_isProPowElement (K := K₂) F₂ hℓ hℓ2 hℓ₂ B
      (ϕ h • B) hB hB2 (ϕ s) (by simpa using hs1) hsl h1 h2
    change ϕ h • B = B
    exact heq.symm
  rintro _ ⟨g, hg, rfl⟩
  exact key hg

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
