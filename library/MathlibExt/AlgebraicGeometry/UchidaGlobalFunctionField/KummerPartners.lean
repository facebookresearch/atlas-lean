/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerCompat
import MathlibExt.RingTheory.Valuation.CommonExtension

/-!
# Kummer partners

Internal step of the reconstruction in Uchida's theorem. Let `ϕ` be a topological isomorphism of the
absolute Galois groups of two global function fields of equal characteristic `p`. Suppose that the
decomposition group of every nontrivial valuation subring of the second separable closure is the
image of one of the first, and that `ϕ` maps the inertia groups of matched valuation subrings onto
each other. Let `ι` be an identification of the roots of unity that matches the tame characters
(`IsTameCompat`). Then for every nonzero `x` of the first separable closure some `x ^ p ^ N` has a
partner with matching Kummer classes in the second.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

open scoped Pointwise

variable {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']

private theorem divOf_mul (F : Type*) {X : Type*} [Field F] [Field X] [Algebra F X]
    [IsCurveOver F X] {f g : X} (hf : f ≠ 0) (hg : g ≠ 0) :
    divOf F (f * g) = divOf F f + divOf F g := by
  ext v
  simp [v.ord_mul hf hg]

private theorem divOf_inv {F X : Type*} [Field F] [Field X] [Algebra F X] [IsCurveOver F X]
    (f : X) : divOf F f⁻¹ = -divOf F f := by
  ext v
  simp [v.ord_inv]

-- The divisor of a power.
private theorem divOf_pow {F X : Type*} [Field F] [Field X] [Algebra F X] [IsCurveOver F X]
    (f : X) (n : ℕ) :
    divOf F (f ^ n) = (n : ℤ) • divOf F f := by
  ext v
  rw [divOf_apply, Finsupp.smul_apply, divOf_apply, ← zpow_natCast, v.ord_zpow, smul_eq_mul]

-- A divisor whose coefficients are divisible by `M` is `M` times a divisor.
private theorem exists_eq_smul_of_dvd {F X : Type*} [Field F] [Field X] [Algebra F X]
    (D : Divisor F X) {M : ℤ} (h : ∀ v, M ∣ D v) : ∃ G : Divisor F X, D = M • G := by
  refine ⟨Finsupp.mapRange (fun z => z / M) (by simp) D, ?_⟩
  ext v
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Int.mul_ediv_cancel' (h v)]

private theorem exists_forall_of_dvd {α : Type*} (T : Finset α) (P : α → ℕ → Prop)
    (S : ℕ → Prop) (hS1 : S 1) (hS : ∀ a b, S a → S b → S (a * b))
    (hmono : ∀ c M M', M ∣ M' → S M' → P c M' → P c M) (hne : ∀ M, S M → ∃ c ∈ T, P c M) :
    ∃ c ∈ T, ∀ M, S M → P c M := by
  classical
  by_contra hcon
  push Not at hcon
  choose Mf hMS hMP using hcon
  set M' := ∏ c ∈ T.attach, Mf c.1 c.2
  have hM' : S M' := by
    refine Finset.prod_induction _ S hS hS1 fun c _ => hMS c.1 c.2
  obtain ⟨c, hc, hcP⟩ := hne M' hM'
  exact hMP c hc (hmono c _ M' (Finset.dvd_prod_of_mem _ (Finset.mem_attach T ⟨c, hc⟩)) hM' hcP)

include F₂ in
-- Let `ϕ` be a homeomorphism, for fields of equal characteristic `p`, such that the decomposition
-- group of every nontrivial `B` is the image of that of some nontrivial `A` and inertia groups of
-- matched valuation subrings correspond. If `ι` is tame compatible, every nonzero `x` of `K₁'` has
-- some `x ^ p ^ N` with a partner with matching Kummer classes.
theorem exists_right_of_isTameCompat {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} (he : IsHomeomorph ϕ)
    (hD' : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (ht : IsTameCompat ϕ ι) :
    ∀ x : K₁', x ≠ 0 → ∃ (N : ℕ) (y : K₂'), KRel ϕ ι (x ^ ringChar F₁ ^ N) y := by
  classical
  intro x hx0
  set p := ringChar F₁
  have hp' : p.Prime := CharP.char_is_prime F₁ p
  have : Fact p.Prime := ⟨hp'⟩
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have : IsGalois K₁ K₁' := IsSepClosure.isGalois
  have : IsGalois K₂ K₂' := IsSepClosure.isGalois
  have hcast : ∀ m : ℕ, ¬ p ∣ m → (m : K₁') ≠ 0 := fun m hm h0 =>
    hm ((CharP.cast_eq_zero_iff K₁' p m).mp h0)
  -- the open subgroups and the fields they fix
  set U : Subgroup Gal(K₁'/K₁) := MulAction.stabilizer Gal(K₁'/K₁) x
  have hU : IsOpen (U : Set Gal(K₁'/K₁)) := stabilizer_isOpen_of_isIntegral x
  have hUx : ∀ g ∈ U, g x = x := fun _ hg => hg
  set V : Subgroup Gal(K₂'/K₂) := U.map ϕ.toMonoidHom with hVdef
  have hV : IsOpen (V : Set Gal(K₂'/K₂)) := by
    rw [hVdef, Subgroup.coe_map]
    exact he.isOpenMap _ hU
  have hVU : ∀ g ∈ U, ϕ g ∈ V := fun g hg => Subgroup.mem_map_of_mem _ hg
  obtain ⟨d, hd, hdU⟩ := exists_pow_mem_of_isOpen hU
  set L₁ := IntermediateField.fixedField U with hL₁def
  set L₂ := IntermediateField.fixedField V with hL₂def
  have hL₁ : L₁.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen _ hU⟩
  have hL₂ : L₂.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen _ hV⟩
  have : FiniteDimensional K₁ L₁ := (InfiniteGalois.isOpen_iff_finite L₁).mp (hL₁ ▸ hU)
  have : FiniteDimensional K₂ L₂ := (InfiniteGalois.isOpen_iff_finite L₂).mp (hL₂ ▸ hV)
  let : Algebra (RatFunc F₁) L₁ := ((algebraMap K₁ L₁).comp (algebraMap (RatFunc F₁) K₁)).toAlgebra
  have : IsScalarTower (RatFunc F₁) K₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F₁ L₁ := Module.Finite.trans K₁ L₁
  let : Algebra F₁ L₁ := ((algebraMap (RatFunc F₁) L₁).comp (algebraMap F₁ (RatFunc F₁))).toAlgebra
  have : IsScalarTower F₁ (RatFunc F₁) L₁ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F₁) (M := L₁)
  let : Algebra (RatFunc F₂) L₂ := ((algebraMap K₂ L₂).comp (algebraMap (RatFunc F₂) K₂)).toAlgebra
  have : IsScalarTower (RatFunc F₂) K₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F₂ L₂ := Module.Finite.trans K₂ L₂
  let : Algebra F₂ L₂ := ((algebraMap (RatFunc F₂) L₂).comp (algebraMap F₂ (RatFunc F₂))).toAlgebra
  have : IsScalarTower F₂ (RatFunc F₂) L₂ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F₂) (M := L₂)
  have := essFiniteType_of_functionField F₂ L₂
  have hmemL₁ : ∀ z : K₁', (∀ g ∈ U, g z = z) → z ∈ L₁ := fun z hz =>
    (IntermediateField.mem_fixedField_iff _ _).mpr hz
  have hmemL₂ : ∀ z : K₂', (∀ g ∈ V, g z = z) → z ∈ L₂ := fun z hz =>
    (IntermediateField.mem_fixedField_iff _ _).mpr hz
  have hfixL₂ : ∀ z : L₂, ∀ g ∈ U, ϕ g (z : K₂') = z := fun z g hg =>
    (IntermediateField.mem_fixedField_iff _ _).mp z.2 _ (hVU g hg)
  set x₁ : L₁ := ⟨x, hmemL₁ x hUx⟩ with hx₁def
  have hx₁0 : x₁ ≠ 0 := fun h0 => hx0 (congrArg Subtype.val h0)
  -- places of `L₂` and the corresponding places of `L₁`
  have hcorr : ∀ Q : Place F₂ L₂, ∃ (B : ValuationSubring K₂') (A : ValuationSubring K₁'),
      B.comap (algebraMap L₂ K₂') = Q.toValuationSubring ∧ B ≠ ⊤ ∧ A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ := fun Q => by
    obtain ⟨B, hB⟩ := Q.toValuationSubring.exists_comap_eq (algebraMap L₂ K₂')
    have hB0 := ne_top_of_comap_eq Q hB
    obtain ⟨A, hA, hAB⟩ := hD' B hB0
    exact ⟨B, A, hB, hB0, hA, hAB⟩
  choose Bf Af hBf hBf0 hAf0 hABf using hcorr
  set Pf : Place F₂ L₂ → Place F₁ L₁ := fun Q => placeOfValuationSubring (F := F₁)
    ((Af Q).comap (algebraMap L₁ K₁')) (comap_ne_top_of_ne_top _ (hAf0 Q)) with hPf
  have hPinj : ∀ Q Q', Pf Q = Pf Q' → Q = Q' := by
    intro Q Q' h
    have hc : (Af Q).comap (algebraMap L₁ K₁') = (Af Q').comap (algebraMap L₁ K₁') :=
      congrArg Place.toValuationSubring h
    have hag := agree_of_agree (F₁ := F₁) (F₂ := F₂) ϕ hU (hAf0 Q) (hBf0 Q) (hBf0 Q') (hABf Q)
      (hABf Q') fun z hz => SetLike.ext_iff.mp hc ⟨z, hmemL₁ z hz⟩
    apply Place.ext
    rw [← hBf Q, ← hBf Q']
    ext y₀
    exact hag _ fun h hh => (IntermediateField.mem_fixedField_iff _ _).mp y₀.2 h hh
  set k : Place F₂ L₂ → ℤ := fun Q => (Pf Q).ord x₁ with hkdef
  have hS₂fin : {Q | k Q ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image ?_ fun Q _ Q' _ h => hPinj Q Q' h
    refine (Finset.finite_toSet (divOf F₁ x₁).support).subset ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, divOf_apply]
    exact hQ
  set S₂ := hS₂fin.toFinset with hS₂def
  have hmemS₂ : ∀ Q, Q ∈ S₂ ↔ k Q ≠ 0 := fun Q => by simp [hS₂def]
  -- uniformizers and their orders
  have huni : ∀ Q : Place F₂ L₂, ∃ (π₁ : (Af Q).comap (algebraMap K₁ K₁'))
      (π₂ : (Bf Q).comap (algebraMap K₂ K₂')), Irreducible π₁ ∧ Irreducible π₂ := fun Q => by
    obtain ⟨π₁, h1⟩ := exists_irreducible_comap (K := K₁) F₁ (Af Q) (hAf0 Q)
    obtain ⟨π₂, h2⟩ := exists_irreducible_comap (K := K₂) F₂ (Bf Q) (hBf0 Q)
    exact ⟨π₁, π₂, h1, h2⟩
  choose π₁f π₂f hπ₁f hπ₂f using huni
  have hside₁ : ∀ Q : Place F₂ L₂, ∃ N : ℕ, 0 < N ∧ (k Q = 0 → N = 1) ∧
      (Af Q).valuation x ^ N = (Af Q).valuation (algebraMap K₁ K₁' (π₁f Q)) ^ k Q := by
    intro Q
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Pf Q).toValuationSubring
    have hπ0 : algebraMap K₁ L₁ (π₁f Q) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap K₁ L₁).injective, ZeroMemClass.coe_eq_zero]
      exact (hπ₁f Q).ne_zero
    have h1 := valuation_eq_zpow_ord (Af Q) (Pf Q) rfl (π := ϖ) hϖ hx₁0
    have h2 := valuation_eq_zpow_ord (Af Q) (Pf Q) rfl (π := ϖ) hϖ hπ0
    rw [pow_one] at h1 h2
    have he₁ : algebraMap L₁ K₁' (algebraMap K₁ L₁ (π₁f Q)) = algebraMap K₁ K₁' (π₁f Q) := rfl
    rw [he₁] at h2
    have hc1 := valuation_lt_one_of_irreducible (K := L₁) (A := Af Q) (π := ϖ) hϖ
    have hϖ0 : algebraMap L₁ K₁' (ϖ : L₁) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap L₁ K₁').injective, ZeroMemClass.coe_eq_zero]
      exact hϖ.ne_zero
    have hc0 : 0 < (Af Q).valuation (algebraMap L₁ K₁' (ϖ : L₁)) :=
      (Valuation.pos_iff _).mpr hϖ0
    have hlt := valuation_lt_one_of_irreducible (hπ₁f Q)
    rw [h2, zpow_lt_one_iff_right_of_lt_one₀ hc0 hc1] at hlt
    by_cases hk : k Q = 0
    · refine ⟨1, one_pos, fun _ => rfl, ?_⟩
      rw [pow_one, hk, zpow_zero]
      have h1' : (Af Q).valuation (algebraMap L₁ K₁' x₁) =
          (Af Q).valuation (algebraMap L₁ K₁' (ϖ : L₁)) ^ k Q := h1
      rw [hk, zpow_zero] at h1'
      exact h1'
    · refine ⟨((Pf Q).ord (algebraMap K₁ L₁ (π₁f Q))).toNat, by omega, fun h => absurd h hk, ?_⟩
      have hx : algebraMap L₁ K₁' x₁ = x := rfl
      rw [← hx, h1, h2, ← zpow_natCast, ← zpow_mul, ← zpow_mul, Int.toNat_of_nonneg hlt.le,
        mul_comm]
  choose N₁f hN₁pos hN₁one hv₁f using hside₁
  have hside₂ : ∀ Q : Place F₂ L₂, ∃ N : ℕ, ∀ y : L₂, y ≠ 0 →
      (Bf Q).valuation (y : K₂') ^ N =
        (Bf Q).valuation (algebraMap K₂ K₂' (π₂f Q)) ^ Q.ord y := by
    intro Q
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q.toValuationSubring
    have hQB : Q.toValuationSubring = (Bf Q).comap (algebraMap L₂ K₂') := (hBf Q).symm
    have hϖ' := irreducible_of_eq hQB hϖ
    have hπ0 : algebraMap K₂ L₂ (π₂f Q) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap K₂ L₂).injective, ZeroMemClass.coe_eq_zero]
      exact (hπ₂f Q).ne_zero
    have h2 := valuation_eq_zpow_ord (Bf Q) Q hQB hϖ' hπ0
    rw [pow_one] at h2
    have he₂ : algebraMap L₂ K₂' (algebraMap K₂ L₂ (π₂f Q)) = algebraMap K₂ K₂' (π₂f Q) := rfl
    rw [he₂] at h2
    have hc1 := valuation_lt_one_of_irreducible (K := L₂) (A := Bf Q) hϖ'
    have hϖ0 : algebraMap L₂ K₂' ((⟨ϖ, hQB ▸ ϖ.2⟩ :
        (Bf Q).comap (algebraMap L₂ K₂')) : L₂) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap L₂ K₂').injective]
      exact fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hc0 := (Valuation.pos_iff (Bf Q).valuation).mpr hϖ0
    have hlt := valuation_lt_one_of_irreducible (hπ₂f Q)
    rw [h2, zpow_lt_one_iff_right_of_lt_one₀ hc0 hc1] at hlt
    refine ⟨(Q.ord (algebraMap K₂ L₂ (π₂f Q))).toNat, fun y hy => ?_⟩
    have h1 := valuation_eq_zpow_ord (Bf Q) Q hQB hϖ' hy
    rw [pow_one] at h1
    have hy' : (y : K₂') = algebraMap L₂ K₂' y := rfl
    rw [hy', h1, h2, ← zpow_natCast, ← zpow_mul, ← zpow_mul, Int.toNat_of_nonneg hlt.le,
      mul_comm]
  choose N₂f hv₂f using hside₂
  -- the partners at each exponent prime to `p`
  have hpart : ∀ m : ℕ, ∃ (α : K₁') (β : K₂'), (m : K₁') ≠ 0 → α ^ m = x ∧ β ≠ 0 ∧
      (∀ g ∈ U, ϕ g (β ^ m) = β ^ m) ∧ ∀ g ∈ U, ι (g α / α) = ϕ g β / β := fun m => by
    by_cases hm : (m : K₁') = 0
    · exact ⟨1, 1, fun h => absurd hm h⟩
    · have : NeZero (m : K₁') := ⟨hm⟩
      obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq x m
      obtain ⟨β, hβ0, hβfix, hβ⟩ := exists_partner_of_pow he hι hU hx0 hUx hm hα
        (Algebra.IsSeparable.isSeparable K₁ α).isIntegral
      exact ⟨α, β, fun _ => ⟨hα, hβ0, fun g hg => hβfix _ (hVU g hg), hβ⟩⟩
  choose αf βf hαβf using hpart
  have hyL₂ : ∀ m : ℕ, (m : K₁') ≠ 0 → βf m ^ m ∈ L₂ := fun m hm => hmemL₂ _ fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
    exact (hαβf m hm).2.2.1 g hg
  have hy0 : ∀ (m : ℕ) (hm : (m : K₁') ≠ 0), (⟨βf m ^ m, hyL₂ m hm⟩ : L₂) ≠ 0 := fun m hm h0 =>
    pow_ne_zero m (hαβf m hm).2.1 (congrArg Subtype.val h0)
  have hread : ∀ (m : ℕ) (hm : (m : K₁') ≠ 0) (Q : Place F₂ L₂), (m : ℤ) ∣
      d * (k Q * N₂f Q - Q.ord (⟨βf m ^ m, hyL₂ m hm⟩ : L₂) * N₁f Q) := by
    intro m hm Q
    obtain ⟨hα, hβ0, hβfix, hαβ⟩ := hαβf m hm
    exact dvd_of_partner (F₁ := F₁) (F₂ := F₂) hI hp hι ht hdU hx0 hUx hm hα hβ0 hβfix hαβ
      (hAf0 Q) (hBf0 Q) (hABf Q) (hπ₁f Q) (hπ₂f Q) (hv₁f Q) (hv₂f Q _ (hy0 m hm))
  -- the arithmetic of the exponents
  have hN₁dvd : ∀ Q, N₁f Q ∣ ∏ Q' ∈ S₂, N₁f Q' := fun Q => by
    by_cases hQ : Q ∈ S₂
    · exact Finset.dvd_prod_of_mem _ hQ
    · rw [hN₁one Q (by simpa [hmemS₂] using hQ)]
      exact one_dvd _
  set e := ∏ Q ∈ S₂, N₁f Q with hedef
  have he0 : e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => (hN₁pos Q).ne'
  obtain ⟨b₁, e', he'p, hee'⟩ := Nat.exists_eq_pow_mul_and_not_dvd he0 p hp'.ne_one
  obtain ⟨a, d', hd'p, hdd'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp'.ne_one
  have he'0 : e' ≠ 0 := fun h0 => he'p (by rw [h0]; exact dvd_zero p)
  have hd'0 : d' ≠ 0 := fun h0 => hd'p (by rw [h0]; exact dvd_zero p)
  have hgood : ∀ M : ℕ, ¬ p ∣ M → ((M * d' * e' : ℕ) : K₁') ≠ 0 := fun M hM => hcast _ fun h =>
    by
      rcases (Nat.Prime.dvd_mul hp').mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp').mp h with h | h
        · exact hM h
        · exact hd'p h
      · exact he'p h
  set w : ∀ M : ℕ, ¬ p ∣ M → Place F₂ L₂ → ℤ := fun M hM Q =>
    Q.ord (⟨βf (M * d' * e') ^ (M * d' * e'), hyL₂ _ (hgood M hM)⟩ : L₂) with hwdef
  set c : Place F₂ L₂ → ℤ := fun Q => k Q * N₂f Q * ((e / N₁f Q : ℕ) : ℤ) with hcdef
  have hkey : ∀ (M : ℕ) (hM : ¬ p ∣ M) (Q : Place F₂ L₂),
      ((M * e' : ℕ) : ℤ) ∣ c Q - p ^ b₁ * e' * w M hM Q := by
    intro M hM Q
    have h := hread _ (hgood M hM) Q
    have hN : (N₁f Q : ℤ) * ((e / N₁f Q : ℕ) : ℤ) = e := by
      exact_mod_cast Nat.mul_div_cancel' (hN₁dvd Q)
    have h2 : ((M * d' * e' : ℕ) : ℤ) ∣ (d : ℤ) * (c Q - w M hM Q * e) := by
      have e1 : (d : ℤ) * (c Q - w M hM Q * e) = d * (k Q * N₂f Q - w M hM Q * N₁f Q) *
          ((e / N₁f Q : ℕ) : ℤ) := by
        rw [hcdef, ← hN]
        ring
      rw [e1]
      exact dvd_mul_of_dvd_left h _
    have h3 : ((M * e' : ℕ) : ℤ) ∣ (c Q - w M hM Q * e) * (p : ℤ) ^ a := by
      have e2 : ((M * d' * e' : ℕ) : ℤ) = d' * ((M * e' : ℕ) : ℤ) := by
        push_cast
        ring
      have e3 : (d : ℤ) * (c Q - w M hM Q * e) = d' * ((c Q - w M hM Q * e) * (p : ℤ) ^ a) := by
        rw [hdd']
        push_cast
        ring
      rw [e2, e3] at h2
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hd'0)).mp h2
    have hcop : IsCoprime ((M * e' : ℕ) : ℤ) ((p : ℤ) ^ a) := by
      have : Nat.Coprime (M * e') (p ^ a) := by
        refine Nat.Coprime.pow_right _
          ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp').mpr ?_))
        intro h
        rcases (Nat.Prime.dvd_mul hp').mp h with h | h
        · exact hM h
        · exact he'p h
      have := Nat.isCoprime_iff_coprime.mpr this
      exact_mod_cast this
    have h4 := hcop.dvd_of_dvd_mul_right h3
    rw [hee'] at h4
    convert h4 using 2
    push_cast
    ring
  have hnotdvd1 : ¬ p ∣ 1 := hp'.not_dvd_one
  have he'c : ∀ Q, (e' : ℤ) ∣ c Q := fun Q => by
    have h1 := hkey 1 hnotdvd1 Q
    rw [one_mul] at h1
    have h2 : (e' : ℤ) ∣ p ^ b₁ * e' * w 1 hnotdvd1 Q := ⟨p ^ b₁ * w 1 hnotdvd1 Q, by ring⟩
    have := dvd_add h1 h2
    rwa [sub_add_cancel] at this
  set δ : Place F₂ L₂ → ℤ := fun Q => c Q / e' with hδdef
  have hδ : ∀ (M : ℕ) (hM : ¬ p ∣ M) (Q : Place F₂ L₂),
      (M : ℤ) ∣ δ Q - p ^ b₁ * w M hM Q := by
    intro M hM Q
    have h := hkey M hM Q
    obtain ⟨t, ht⟩ := he'c Q
    have hδt : δ Q = t := by
      rw [hδdef]
      simp only
      rw [ht, Int.mul_ediv_cancel_left _ (by exact_mod_cast he'0)]
    rw [hδt]
    have e1 : ((M * e' : ℕ) : ℤ) = e' * M := by
      push_cast
      ring
    rw [e1, ht, show (e' : ℤ) * t - p ^ b₁ * e' * w M hM Q = e' * (t - p ^ b₁ * w M hM Q) by
      ring] at h
    exact (mul_dvd_mul_iff_left (by exact_mod_cast he'0)).mp h
  have hδsupp : ∀ Q, δ Q ≠ 0 → Q ∈ S₂ := fun Q h => by
    rw [hmemS₂]
    intro hk
    apply h
    simp [hδdef, hcdef, hk]
  set D : Divisor F₂ L₂ := Finsupp.onFinset S₂ δ hδsupp with hDdef
  have hDapp : ∀ Q, D Q = δ Q := fun Q => Finsupp.onFinset_apply
  have hcongr : ∀ (M : ℕ) (hM : ¬ p ∣ M) (Q : Place F₂ L₂), (M : ℤ) ∣
      (D - ((p ^ b₁ : ℕ) : ℤ) • divOf F₂
        (⟨βf (M * d' * e') ^ (M * d' * e'), hyL₂ _ (hgood M hM)⟩ : L₂)) Q := by
    intro M hM Q
    rw [Finsupp.sub_apply, Finsupp.smul_apply, divOf_apply, hDapp, smul_eq_mul]
    push_cast
    exact hδ M hM Q
  -- the degree of `D`
  have hdeg : Divisor.degree D = 0 := by
    by_contra hne
    obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (p + (Divisor.degree D).natAbs + 1)
    have hℓp : ¬ p ∣ ℓ := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hp' hℓ).mp h
      omega
    have h := dvd_degree _ (hcongr ℓ hℓp)
    rw [map_sub, map_zsmul, degree_divOf, smul_zero, sub_zero] at h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp h)
    omega
  -- a common positive multiple of every degree-zero divisor of `L₂` is principal
  obtain ⟨h, hh, hhdiv⟩ := Divisor.exists_nsmul_isPrincipal F₂ L₂
  obtain ⟨b₂, h', hh'p, hhh'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh.ne' p hp'.ne_one
  have hh'0 : h' ≠ 0 := fun h0 => hh'p (by rw [h0]; exact dvd_zero p)
  -- writing a `p`-power multiple of `D` against a partner at a good level
  have hsplit : ∀ (M : ℕ) (hM : ¬ p ∣ M * h'), ∃ g : L₂, g ≠ 0 ∧
      ((p ^ b₂ : ℕ) : ℤ) • D = ((p ^ (b₁ + b₂) : ℕ) : ℤ) • divOf F₂
        (⟨βf (M * h' * d' * e') ^ (M * h' * d' * e'), hyL₂ _ (hgood (M * h') hM)⟩ : L₂) +
        (M : ℤ) • divOf F₂ g := by
    intro M hM
    obtain ⟨G, hG⟩ := exists_eq_smul_of_dvd _ (hcongr (M * h') hM)
    have hG0 : Divisor.degree G = 0 := by
      have := congrArg Divisor.degree hG
      rw [map_sub, map_zsmul, degree_divOf, smul_zero, sub_zero, hdeg, map_zsmul,
        smul_eq_mul] at this
      have hMh'0 : ((M * h' : ℕ) : ℤ) ≠ 0 := by
        have : M * h' ≠ 0 := fun h0 => hM (by rw [h0]; exact dvd_zero p)
        exact_mod_cast this
      exact (mul_eq_zero.mp this.symm).resolve_left hMh'0
    obtain ⟨g, hg0, hg⟩ := hhdiv G hG0
    refine ⟨g, hg0, ?_⟩
    ext Q
    have hQ := congrArg (fun D => D Q) hG
    have hgQ := hg Q
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
      nsmul_eq_mul, divOf_apply] at hQ hgQ ⊢
    rw [← hgQ, hhh']
    push_cast at hQ ⊢
    linear_combination (p : ℤ) ^ b₂ * hQ
  have h1h' : ¬ p ∣ 1 * h' := by
    rw [one_mul]
    exact hh'p
  obtain ⟨g₁, hg₁0, hg₁⟩ := hsplit 1 h1h'
  have hy₁0 := hy0 _ (hgood (1 * h') h1h')
  set y₁ : L₂ := ⟨βf (1 * h' * d' * e') ^ (1 * h' * d' * e'), hyL₂ _ (hgood (1 * h') h1h')⟩
    with hy₁def
  set f : L₂ := y₁ ^ p ^ (b₁ + b₂) * g₁ with hfdef
  have hf0 : f ≠ 0 := mul_ne_zero (pow_ne_zero _ hy₁0) hg₁0
  have hf : divOf F₂ f = ((p ^ b₂ : ℕ) : ℤ) • D := by
    rw [hg₁, hfdef, divOf_mul F₂ (pow_ne_zero _ hy₁0) hg₁0, divOf_pow, Nat.cast_one, one_smul]
  -- constants
  set Cst : Set L₂ := {c | c ≠ 0 ∧ divOf F₂ c = 0} with hCst
  have hCfin : Cst.Finite := by
    have := finite_lSpace_zero F₂ L₂
    refine (Set.finite_coe_iff.mp this).subset fun c hc => ?_
    exact mem_lSpace_iff_ord.mpr (Or.inr fun v => by rw [← divOf_apply F₂ c v, hc.2]; simp)
  set Pr : L₂ → ℕ → Prop := fun c M => ∃ (α' : K₁') (β' : K₂'), α' ^ M = x ^ p ^ (b₁ + b₂) ∧
    β' ^ M = ((f * c : L₂) : K₂') ∧ ∀ g ∈ U, ι (g α' / α') = ϕ g β' / β' with hPr
  have hmono : ∀ c M M', M ∣ M' → ¬ p ∣ M' → Pr c M' → Pr c M := by
    rintro c M M' ⟨r, rfl⟩ hM' ⟨α', β', hα', hβ', hαβ'⟩
    have hM'K := hcast _ hM'
    refine ⟨α' ^ r, β' ^ r, by rw [← pow_mul, mul_comm, hα'], by rw [← pow_mul, mul_comm, hβ'],
      fun g hg => ?_⟩
    have hr1 : (g α' / α') ^ (M * r) = 1 :=
      KRel.root_pow_eq_one (pow_ne_zero _ hx0) hα' (by rw [map_pow, hUx g hg])
    rw [map_pow, ← div_pow, hι.map_pow hM'K hr1, hαβ' g hg, map_pow, div_pow]
  have hne : ∀ M : ℕ, ¬ p ∣ M → ∃ c ∈ hCfin.toFinset, Pr c M := by
    intro M hM
    have hMh' : ¬ p ∣ M * h' := by
      intro hd
      rcases (Nat.Prime.dvd_mul hp').mp hd with hd | hd
      · exact hM hd
      · exact hh'p hd
    obtain ⟨g, hg0, hg⟩ := hsplit M hMh'
    have hm := hgood (M * h') hMh'
    obtain ⟨hα, hβ0, hβfix, hαβ⟩ := hαβf _ hm
    have hy0' := hy0 _ hm
    set y : L₂ := ⟨βf (M * h' * d' * e') ^ (M * h' * d' * e'), hyL₂ _ hm⟩ with hydef
    set c : L₂ := y ^ p ^ (b₁ + b₂) * g ^ M / f with hcdef'
    have hX0 : y ^ p ^ (b₁ + b₂) * g ^ M ≠ 0 := mul_ne_zero (pow_ne_zero _ hy0') (pow_ne_zero _ hg0)
    have hc0 : c ≠ 0 := div_ne_zero hX0 hf0
    have hcd : divOf F₂ c = 0 := by
      rw [hcdef', div_eq_mul_inv, divOf_mul F₂ hX0 (inv_ne_zero hf0), divOf_inv,
        divOf_mul F₂ (pow_ne_zero _ hy0') (pow_ne_zero _ hg0), divOf_pow, divOf_pow, hf, hg]
      push_cast
      abel
    refine ⟨c, hCfin.mem_toFinset.mpr ⟨hc0, hcd⟩, ?_⟩
    have hmr : M * h' * d' * e' = M * (h' * d' * e') := by ring
    have hfc : f * c = y ^ p ^ (b₁ + b₂) * g ^ M := by
      rw [hcdef', mul_div_cancel₀ _ hf0]
    refine ⟨αf (M * h' * d' * e') ^ (h' * d' * e' * p ^ (b₁ + b₂)),
      βf (M * h' * d' * e') ^ (h' * d' * e' * p ^ (b₁ + b₂)) * g, ?_, ?_, fun g' hg' => ?_⟩
    · rw [← pow_mul, show h' * d' * e' * p ^ (b₁ + b₂) * M =
        M * h' * d' * e' * p ^ (b₁ + b₂) by ring, pow_mul, hα]
    · rw [hfc, mul_pow, ← pow_mul, show h' * d' * e' * p ^ (b₁ + b₂) * M =
        M * h' * d' * e' * p ^ (b₁ + b₂) by ring, pow_mul]
      push_cast
      rfl
    · have hr1 := KRel.root_pow_eq_one hx0 hα (hUx g' hg')
      have hgfix : ϕ g' (g : K₂') = g := hfixL₂ g g' hg'
      have hg0' : (g : K₂') ≠ 0 := fun h0 => hg0 ((ZeroMemClass.coe_eq_zero).mp h0)
      have hβne : βf (M * h' * d' * e') ^ (h' * d' * e' * p ^ (b₁ + b₂)) ≠ 0 :=
        pow_ne_zero _ hβ0
      have e2 : ϕ g' (βf (M * h' * d' * e') ^ (h' * d' * e' * p ^ (b₁ + b₂)) * g) /
          (βf (M * h' * d' * e') ^ (h' * d' * e' * p ^ (b₁ + b₂)) * g) =
          (ϕ g' (βf (M * h' * d' * e')) / βf (M * h' * d' * e')) ^
            (h' * d' * e' * p ^ (b₁ + b₂)) := by
        rw [map_mul, hgfix, map_pow, div_pow, mul_div_mul_right _ _ hg0']
      rw [e2, map_pow, ← div_pow, hι.map_pow hm hr1, hαβ g' hg']
  obtain ⟨c, hcT, hc⟩ := exists_forall_of_dvd hCfin.toFinset Pr (fun M => ¬ p ∣ M) hnotdvd1
    (fun a b ha hb hab => ((Nat.Prime.dvd_mul hp').mp hab).elim ha hb) hmono hne
  have hfc0 : f * c ≠ 0 := mul_ne_zero hf0 (hCfin.mem_toFinset.mp hcT).1
  refine ⟨b₁ + b₂, ((f * c : L₂) : K₂'), krel_of_exists hι (pow_ne_zero _ hx0)
    (fun h0 => hfc0 ((ZeroMemClass.coe_eq_zero).mp h0)) hU (fun g hg => by rw [map_pow, hUx g hg])
    (fun g hg => hfixL₂ _ g hg) fun M hM => hc M fun hd => hM ?_⟩
  exact (CharP.cast_eq_zero_iff K₁' p M).mpr hd

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
