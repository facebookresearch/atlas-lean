/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.RootIso

/-!
# Matching Kummer classes under tame compatibility

Internal step of the reconstruction in Uchida's theorem. Let `ϕ` be a topological isomorphism of the
absolute Galois groups of two global function fields of equal characteristic that maps the inertia
group of `A` onto that of `B` whenever it maps the decomposition group of `A` onto that of `B`, for
nontrivial valuation subrings `A` and `B` of the two separable closures. Let `ι` be an
identification of the roots of unity that matches the tame characters (`IsTameCompat`). Then
matching Kummer classes are compatible with valuations and residues. Moreover some identification
for `ϕ⁻¹` matches the tame characters, and elements related through it are related through `ι`.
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

-- Membership in a valuation subring read from a power of the valuation.
private theorem mem_iff_of_valuation_pow_eq {E : Type*} [Field E] {A : ValuationSubring E} {x a : E}
    {N : ℕ} (hN : 0 < N) {k : ℤ} (ha0 : 0 < A.valuation a) (ha1 : A.valuation a < 1)
    (h : A.valuation x ^ N = A.valuation a ^ k) :
    (x ∈ A ↔ 0 ≤ k) ∧ (x ∈ A.nonunits ↔ 0 < k) := by
  constructor
  · rw [← A.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le hN.ne', h,
      zpow_le_one_iff_right_of_lt_one₀ ha0 ha1]
  · rw [ValuationSubring.mem_nonunits_iff, ← pow_lt_one_iff_of_nonneg zero_le hN.ne', h,
      zpow_lt_one_iff_right_of_lt_one₀ ha0 ha1]

include F₁ F₂ in
omit [FunctionField F₁ K₁] in
-- In equal characteristic, suppose that `ϕ` matches the inertia groups of matched nontrivial
-- valuation subrings and that `ι` is a tame compatible identification of the roots of unity. For
-- `m` invertible in `K₁'`, let `α` and `β` be nonzero with matching ratios on `U`, with `x = α ^ m`
-- fixed by `U` and `β ^ m` fixed by `ϕ U`, where `U` contains all `d`-th powers. If
-- `v x ^ N₁ = v π₁ ^ k₁` at a nontrivial `A` and `v (β ^ m) ^ N₂ = v π₂ ^ k₂` at the matched `B`,
-- for uniformizers `π₁` of `A ∩ K₁` and `π₂` of `B ∩ K₂`, then `m` divides
-- `d * (k₁ * N₂ - k₂ * N₁)`.
theorem dvd_of_partner {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)}
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (ht : IsTameCompat ϕ ι) {U : Subgroup Gal(K₁'/K₁)} {d : ℕ} (hdU : ∀ g, g ^ d ∈ U)
    {x : K₁'} (hx0 : x ≠ 0) (hUx : ∀ g ∈ U, g x = x) {m : ℕ} (hm : (m : K₁') ≠ 0) {α : K₁'}
    (hα : α ^ m = x) {β : K₂'} (hβ0 : β ≠ 0) (hβfix : ∀ g ∈ U, ϕ g (β ^ m) = β ^ m)
    (hαβ : ∀ g ∈ U, ι (g α / α) = ϕ g β / β) {A : ValuationSubring K₁'}
    {B : ValuationSubring K₂'} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    {π₁ : A.comap (algebraMap K₁ K₁')} (hπ₁ : Irreducible π₁)
    {π₂ : B.comap (algebraMap K₂ K₂')} (hπ₂ : Irreducible π₂) {N₁ N₂ : ℕ} {k₁ k₂ : ℤ}
    (hv₁ : A.valuation x ^ N₁ = A.valuation (algebraMap K₁ K₁' π₁) ^ k₁)
    (hv₂ : B.valuation (β ^ m) ^ N₂ = B.valuation (algebraMap K₂ K₂' π₂) ^ k₂) :
    (m : ℤ) ∣ d * (k₁ * N₂ - k₂ * N₁) := by
  classical
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have hm2 := natCast_ne_zero_of_ringChar_eq (F₁ := F₁) (F₂ := F₂) (K₁ := K₁) (K₂ := K₂)
    (K₂' := K₂') hp hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have : NeZero m := ⟨hm0⟩
  have : NeZero (m : K₁') := ⟨hm⟩
  have : NeZero (m : K₂') := ⟨hm2⟩
  obtain ⟨ϖ₁, hϖ₁⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π₁) m
  obtain ⟨ϖ₂, hϖ₂⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂) m
  obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' m
  obtain ⟨s₂, hs₂, hs₂ζ⟩ := exists_ratio_eq F₂ B hB hm2 hπ₂ hϖ₂ hζ'.pow_eq_one
  rw [← hI A B hA hB hAB] at hs₂
  obtain ⟨s₁, hs₁, rfl⟩ := Subgroup.mem_map.mp hs₂
  have hs₁ζ : ϕ s₁ ϖ₂ / ϖ₂ = ζ' := hs₂ζ
  have hmemI : ∀ s ∈ A.inertiaSubgroupIn K₁, ϕ s ∈ B.inertiaSubgroupIn K₂ := fun s hs => by
    rw [← hI A B hA hB hAB]
    exact Subgroup.mem_map_of_mem _ hs
  have hsI : s₁ ^ d ∈ A.inertiaSubgroupIn K₁ := pow_mem hs₁ d
  have hsU : s₁ ^ d ∈ U := hdU s₁
  have r1 := ratio_pow_eq_zpow F₁ A hm hπ₁ hϖ₁ hx0 hα hv₁ hsI (hUx _ hsU)
  have r2 := ratio_pow_eq_zpow F₂ B hm2 hπ₂ hϖ₂ (pow_ne_zero m hβ0) rfl hv₂ (hmemI _ hsI)
    (hβfix _ hsU)
  have t := ht A B hA hB hAB hm π₁ hπ₁ π₂ hπ₂ hϖ₁ hϖ₂ _ hsI
  have mt := hαβ _ hsU
  have ht₂ : ϕ (s₁ ^ d) ϖ₂ / ϖ₂ = ζ' ^ d := by
    rw [map_pow, inertia_ratio_pow F₂ B hm2 hπ₂ hϖ₂ (hmemI _ hs₁) d, hs₁ζ]
  have hr1 : ((s₁ ^ d) α / α) ^ m = 1 := KRel.root_pow_eq_one hx0 hα (hUx _ hsU)
  have hr0 : ((s₁ ^ d) ϖ₁ / ϖ₁) ^ m = 1 :=
    galois_ratio_pow_eq_one (ne_zero_of_irreducible hm hπ₁ hϖ₁) hϖ₁ _
  have e : (ϕ (s₁ ^ d) ϖ₂ / ϖ₂) ^ (k₁ * N₂) = (ϕ (s₁ ^ d) ϖ₂ / ϖ₂) ^ (k₂ * N₁) := by
    calc (ϕ (s₁ ^ d) ϖ₂ / ϖ₂) ^ (k₁ * N₂) = (ι ((s₁ ^ d) ϖ₁ / ϖ₁) ^ k₁) ^ (N₂ : ℤ) := by
          rw [t, zpow_mul]
      _ = ι (((s₁ ^ d) ϖ₁ / ϖ₁) ^ k₁) ^ N₂ := by rw [hι.map_zpow hm hr0, zpow_natCast]
      _ = ι (((s₁ ^ d) α / α) ^ N₁) ^ N₂ := by rw [r1]
      _ = (ϕ (s₁ ^ d) β / β) ^ (N₁ * N₂) := by rw [hι.map_pow hm hr1, mt, pow_mul]
      _ = ((ϕ (s₁ ^ d) β / β) ^ N₂) ^ N₁ := by rw [← pow_mul, mul_comm]
      _ = ((ϕ (s₁ ^ d) ϖ₂ / ϖ₂) ^ k₂) ^ (N₁ : ℤ) := by rw [r2, zpow_natCast]
      _ = (ϕ (s₁ ^ d) ϖ₂ / ϖ₂) ^ (k₂ * N₁) := by rw [← zpow_mul]
  rw [ht₂] at e
  have hζ0 : ζ' ^ d ≠ 0 := pow_ne_zero _ (hζ'.ne_zero hm0)
  have e2 : (ζ' ^ d) ^ (k₁ * N₂ - k₂ * N₁) = 1 := by
    rw [zpow_sub₀ hζ0, e, div_self (zpow_ne_zero _ hζ0)]
  rwa [← zpow_natCast, ← zpow_mul, hζ'.zpow_eq_one_iff_dvd] at e2

include F₁ F₂ in
-- In equal characteristic, if `ϕ` maps the inertia groups of matched valuation subrings onto each
-- other, an identification of the roots of unity that is tame compatible is valuation compatible.
theorem isValCompat_of_isTameCompat {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)}
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (ht : IsTameCompat ϕ ι) : IsValCompat ϕ ι := by
  classical
  intro x y hxy A B hA hB hAB
  set p := ringChar F₁
  have hp' : p.Prime := CharP.char_is_prime F₁ p
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsGalois K₁ K₁' := IsSepClosure.isGalois
  obtain ⟨hx0, hy0, U, hU, hUx, hUy, hK⟩ := hxy
  obtain ⟨d, hd, hdU⟩ := exists_pow_mem_of_isOpen hU
  obtain ⟨π₁, hπ₁⟩ := exists_irreducible_comap (K := K₁) F₁ A hA
  obtain ⟨π₂, hπ₂⟩ := exists_irreducible_comap (K := K₂) F₂ B hB
  have hv₁ := valuation_lt_one_of_irreducible hπ₁
  have hv₂ := valuation_lt_one_of_irreducible hπ₂
  have hπ₁0 : (π₁ : K₁) ≠ 0 := fun h => hπ₁.ne_zero (Subtype.ext h)
  have hπ₂0 : (π₂ : K₂) ≠ 0 := fun h => hπ₂.ne_zero (Subtype.ext h)
  have hpos₁ : 0 < A.valuation (algebraMap K₁ K₁' π₁) :=
    (Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hπ₁0)
  have hpos₂ : 0 < B.valuation (algebraMap K₂ K₂' π₂) :=
    (Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hπ₂0)
  obtain ⟨N₁, hN₁, k₁, hk₁⟩ := exists_valuation_pow_eq_zpow (F := F₁) A hA hπ₁0 hv₁ hx0
  obtain ⟨N₂, hN₂, k₂, hk₂⟩ := exists_valuation_pow_eq_zpow (F := F₂) B hB hπ₂0 hv₂ hy0
  have hkey : k₁ * N₂ = k₂ * N₁ := by
    by_contra hne
    have hn : k₁ * N₂ - k₂ * N₁ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (p + d + (k₁ * N₂ - k₂ * N₁).natAbs + 1)
    have hℓ1 : (ℓ : K₁') ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff K₁' p] at h0
      have := (Nat.prime_dvd_prime_iff_eq hp' hℓ).mp h0
      omega
    have : NeZero (ℓ : K₁') := ⟨hℓ1⟩
    obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq x ℓ
    obtain ⟨β, hβ, hβU⟩ := hK ℓ hℓ1 α hα
    have hβ0 : β ≠ 0 := fun h0 => hy0 (by rw [← hβ, h0, zero_pow hℓ.ne_zero])
    have h := dvd_of_partner (F₁ := F₁) (F₂ := F₂) hI hp hι ht hdU hx0 hUx hℓ1 hα hβ0
      (fun g hg => by rw [hβ]; exact hUy g hg) hβU hA hB hAB hπ₁ hπ₂ hk₁ (by rw [hβ]; exact hk₂)
    rcases Int.Prime.dvd_mul' hℓ h with h | h
    · have h' : ℓ ∣ d := Int.natCast_dvd_natCast.mp h
      have := Nat.le_of_dvd hd h'
      omega
    · have h' : ℓ ∣ (k₁ * N₂ - k₂ * N₁).natAbs := Int.ofNat_dvd_left.mp h
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h'
      omega
  have h1 := mem_iff_of_valuation_pow_eq hN₁ hpos₁ hv₁ hk₁
  have h2 := mem_iff_of_valuation_pow_eq hN₂ hpos₂ hv₂ hk₂
  have hN₁' : (0 : ℤ) < N₁ := by exact_mod_cast hN₁
  have hN₂' : (0 : ℤ) < N₂ := by exact_mod_cast hN₂
  rw [h1.1, h2.1, h1.2, h2.2]
  constructor
  · constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

omit [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂'] in
-- Let `U` be open and `x` and `y` be nonzero, fixed by `U` and `ϕ U`. If for every `m` invertible
-- in `K₁'` one pair of `m`-th roots of `x` and `y` has matching ratios on `U`, then `x` and `y`
-- have matching Kummer classes.
theorem krel_of_exists {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)}
    {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι) {x : K₁'} {y : K₂'} (hx : x ≠ 0) (hy : y ≠ 0)
    {U : Subgroup Gal(K₁'/K₁)} (hU : IsOpen (U : Set Gal(K₁'/K₁))) (hUx : ∀ g ∈ U, g x = x)
    (hUy : ∀ g ∈ U, ϕ g y = y)
    (h : ∀ m : ℕ, (m : K₁') ≠ 0 → ∃ (α : K₁') (β : K₂'), α ^ m = x ∧ β ^ m = y ∧
      ∀ g ∈ U, ι (g α / α) = ϕ g β / β) :
    KRel ϕ ι x y := by
  refine ⟨hx, hy, U, hU, hUx, hUy, fun m hm α' hα' => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ⟩ := h m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hα0 : α ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα.trans_ne hx)
  have hζ : (α' / α) ^ m = 1 := by rw [div_pow, hα', hα, div_self hx]
  have hζ0 : α' / α ≠ 0 := fun h0 => by
    rw [h0, zero_pow hm0] at hζ
    exact zero_ne_one hζ
  have hιζ0 : ι (α' / α) ≠ 0 := fun h0 => by
    have := hι.pow_eq_one hm hζ
    rw [h0, zero_pow hm0] at this
    exact zero_ne_one this
  have hβ0 : β ≠ 0 := fun h0 => hy (by rw [← hβ, h0, zero_pow hm0])
  refine ⟨β * ι (α' / α), by rw [mul_pow, hβ, hι.pow_eq_one hm hζ, mul_one], fun g hg => ?_⟩
  have hgζ : (g (α' / α) / (α' / α)) ^ m = 1 := by
    rw [div_pow, ← map_pow, hζ, map_one, div_one]
  have e : g α' / α' = (g α / α) * (g (α' / α) / (α' / α)) := by
    have : α' = α * (α' / α) := by rw [mul_div_cancel₀ _ hα0]
    conv_lhs => rw [this]
    rw [map_mul]
    have hgα : g α ≠ 0 := (map_ne_zero g).mpr hα0
    field_simp
  have hr : (g α / α) ^ m = 1 := KRel.root_pow_eq_one hx hα (hUx g hg)
  rw [e, hι.map_mul hm hr hgζ, hι.map_div hm (by rw [← map_pow, hζ, map_one]) hζ,
    hι.map_smul hm hζ, hαβ g hg, map_mul]
  have hgβ : ϕ g β ≠ 0 := (map_ne_zero _).mpr hβ0
  field_simp

-- Powers of two elements of `B` congruent modulo the maximal ideal are congruent.
private theorem pow_sub_pow_mem_nonunits {E : Type*} [Field E] (B : ValuationSubring E) {a b : E}
    (ha : a ∈ B) (hb : b ∈ B) (hab : a - b ∈ B.nonunits) (n : ℕ) : a ^ n - b ^ n ∈ B.nonunits := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (⟨a, ha⟩ : B) ⟨b, hb⟩ n
  have hc' : a ^ n - b ^ n = (a - b) * c := by
    have := congrArg Subtype.val hc
    simpa using this
  rw [hc', ValuationSubring.mem_nonunits_iff, map_mul]
  exact mul_lt_one_of_lt_of_le ((ValuationSubring.mem_nonunits_iff _).mp hab)
    ((B.valuation_le_one_iff _).mpr c.2)

omit [IsSepClosure K₂ K₂'] in
-- A root of unity of invertible order is related to its image.
private theorem krel_of_pow_eq_one {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}
    (hι : IsRootIso ϕ ι) {n : ℕ} (hn : (n : K₁') ≠ 0) {ξ : K₁'} (hξ : ξ ^ n = 1) :
    KRel ϕ ι ξ (ι ξ) := by
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hξ0 : ξ ≠ 0 :=
    ne_zero_pow (fun he => hn (by rw [he, Nat.cast_zero])) (hξ.trans_ne one_ne_zero)
  have hιξ0 : ι ξ ≠ 0 := fun h0 => by
    have := hι.pow_eq_one hn hξ
    rw [h0, zero_pow hn0] at this
    exact zero_ne_one this
  have hfix : ∀ g ∈ MulAction.stabilizer Gal(K₁'/K₁) ξ, g ξ = ξ := fun _ hg => hg
  refine krel_of_exists hι hξ0 hιξ0 (stabilizer_isOpen_of_isIntegral ξ) hfix
    (fun g hg => by rw [← hι.map_smul hn hξ, hfix g hg]) fun m hm => ?_
  have : NeZero (m : K₁') := ⟨hm⟩
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq ξ m
  have hmn : ((m * n : ℕ) : K₁') ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hm hn
  have hαmn : α ^ (m * n) = 1 := by rw [pow_mul, hα, hξ]
  refine ⟨α, ι α, hα, by rw [← hι.map_pow hmn hαmn, hα], fun g _ => ?_⟩
  have hgα : (g α) ^ (m * n) = 1 := by rw [← map_pow, hαmn, map_one]
  rw [hι.map_div hmn hgα hαmn, hι.map_smul hmn hαmn]

include F₁ F₂ in
-- In equal characteristic, for a topological isomorphism `ϕ` and a valuation compatible
-- identification `ι` of the roots of unity, matching Kummer classes carry principal units of a
-- nontrivial `A` to principal units of the matched `B`.
private theorem sub_one_mem_nonunits_of_krel {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)}
    (he : IsHomeomorph ϕ) (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (hval : IsValCompat ϕ ι) {u : K₁'} {z : K₂'} (huz : KRel ϕ ι u z) {A : ValuationSubring K₁'}
    {B : ValuationSubring K₂'} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hu : u - 1 ∈ A.nonunits) : z - 1 ∈ B.nonunits := by
  classical
  set p := ringChar F₁
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have : IsGalois K₂ K₂' := IsSepClosure.isGalois
  have hval' := hval u z huz A B hA hB hAB
  obtain ⟨hu0, hz0, U, hU, hUu, hUz, hK⟩ := huz
  have huA : u ∈ A := by
    have e : u = (u - 1) + 1 := by ring
    rw [e]
    exact add_mem (A.nonunits_subset hu) (one_mem _)
  have hunA : u ∉ A.nonunits := fun h => by
    have := A.nonunits.sub_mem h hu
    rw [sub_sub_cancel, ValuationSubring.mem_nonunits_iff, map_one] at this
    exact lt_irrefl 1 this
  have hzB : z ∈ B := hval'.1.mp huA
  have hznB : z ∉ B.nonunits := fun h => hunA (hval'.2.mpr h)
  have hvz : B.valuation z = 1 := by
    refine le_antisymm ((B.valuation_le_one_iff _).mpr hzB) ?_
    by_contra h
    exact hznB ((ValuationSubring.mem_nonunits_iff _).mpr (not_le.mp h))
  have hvu : A.valuation u = 1 := (A.valuation.map_eq_of_sub_lt
    (by rw [map_one]; exact A.mem_nonunits_iff.mp hu)).trans (map_one _)
  -- a power of every element lies in `ϕ U`
  have hϕU : IsOpen ((U.map ϕ.toMonoidHom : Subgroup Gal(K₂'/K₂)) : Set Gal(K₂'/K₂)) := by
    rw [Subgroup.coe_map]
    exact he.isOpenMap _ hU
  obtain ⟨d, hd, hdU⟩ := exists_pow_mem_of_isOpen hϕU
  obtain ⟨Q, -, ⟨f, hf, hQ⟩, hfr⟩ := exists_frobenius_pow (K := K₂) F₂ B hB
  have hQ1 : 1 ≤ Q ^ d := Nat.one_le_pow _ _ (by
    rw [hQ]
    exact pow_pos (CharP.char_is_prime F₂ _).pos _)
  set n := Q ^ d - 1 with hn_def
  have hn : (n : K₁') ≠ 0 := by
    have hQ0 : (Q : K₁') = 0 := by
      rw [hQ, Nat.cast_pow, ← hp, CharP.cast_eq_zero K₁' p, zero_pow hf.ne']
    rw [hn_def, Nat.cast_sub hQ1, Nat.cast_pow, hQ0, zero_pow hd.ne', zero_sub, Nat.cast_one]
    exact neg_ne_zero.mpr one_ne_zero
  have hn0 : n ≠ 0 := by
    rintro h0
    rw [h0, Nat.cast_zero] at hn
    exact hn rfl
  have : NeZero (n : K₁') := ⟨hn⟩
  have hnA := natCast_not_mem_nonunits_of_ne_zero (K := K₁) F₁ A hn
  -- an `n`-th root of `u` congruent to `1`
  obtain ⟨α, hα, hα1⟩ : ∃ α : K₁', α ^ n = u ∧ α - 1 ∈ A.nonunits := by
    obtain ⟨α₀, hα₀⟩ := IsSepClosed.exists_pow_nat_eq u n
    have hvα₀ : A.valuation α₀ = 1 := by
      have : A.valuation α₀ ^ n = 1 := by rw [← map_pow, hα₀, hvu]
      exact (pow_eq_one_iff_of_nonneg zero_le hn0).mp this
    have hα₀A : α₀ ∈ A := (A.valuation_le_one_iff _).mp hvα₀.le
    obtain ⟨ω, k, hk, hωk, hω⟩ := exists_pow_eq_one_sub_mem_nonunits (K := K₁) F₁ A hA hα₀A
      (fun h => (A.mem_nonunits_iff.mp h).ne hvα₀)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hk (by simp)
    have hωA : ω ∈ A := mem_valuationSubring_of_pow_eq_one A hk0 hωk
    have hvω : A.valuation ω = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le hk0).mp (by rw [← map_pow, hωk, map_one])
    have hω0 : ω ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hvω
      exact zero_ne_one hvω
    have hωn : ω ^ n = 1 := by
      have h1 : ω ^ n - u ∈ A.nonunits := by
        have := pow_sub_pow_mem_nonunits A hωA hα₀A (by
          have e : ω - α₀ = -(α₀ - ω) := by ring
          rw [e, ValuationSubring.mem_nonunits_iff, Valuation.map_neg,
            ← ValuationSubring.mem_nonunits_iff]
          exact hω) n
        rwa [hα₀] at this
      have h2 : ω ^ n - 1 ∈ A.nonunits := by
        have e : ω ^ n - 1 = (ω ^ n - u) + (u - 1) := by ring
        rw [e, ← sub_neg_eq_add]
        refine A.nonunits.sub_mem h1 ?_
        rw [ValuationSubring.mem_nonunits_iff, Valuation.map_neg,
          ← ValuationSubring.mem_nonunits_iff]
        exact hu
      exact eq_of_pow_eq_one_of_sub_mem_nonunits A hk0
        (natCast_not_mem_nonunits_of_ne_zero (K := K₁) F₁ A hk)
        (by rw [← pow_mul, mul_comm, pow_mul, hωk, one_pow]) (one_pow k) h2
    refine ⟨α₀ / ω, by rw [div_pow, hα₀, hωn, div_one], ?_⟩
    have e : α₀ / ω - 1 = (α₀ - ω) / ω := by field_simp
    rw [e, ValuationSubring.mem_nonunits_iff, map_div₀, hvω, div_one,
      ← ValuationSubring.mem_nonunits_iff]
    exact hω
  have hα0 : α ≠ 0 := ne_zero_pow (fun he => hn (by rw [he, Nat.cast_zero])) (hα.trans_ne hu0)
  -- `α` is fixed by the decomposition group of `A` in `U`
  have hαfix : ∀ g ∈ U, g ∈ A.decompositionSubgroup K₁ → g α = α := by
    intro g hgU hgD
    have h1 : (g α / α) ^ n = 1 := KRel.root_pow_eq_one hu0 hα (hUu g hgU)
    have h2 : g α - 1 ∈ A.nonunits := by
      have := (apply_mem_nonunits_iff A hgD (α - 1)).mpr hα1
      rwa [map_sub, map_one] at this
    have hvα : A.valuation α = 1 := (A.valuation.map_eq_of_sub_lt
      (by rw [map_one]; exact A.mem_nonunits_iff.mp hα1)).trans (map_one _)
    have h3 : g α - α ∈ A.nonunits := by simpa using A.nonunits.sub_mem h2 hα1
    have := eq_of_pow_eq_one_of_sub_mem_nonunits A hn0 hnA h1 (one_pow n) (by
      rwa [div_sub_one hα0, A.mem_nonunits_iff, map_div₀, hvα, div_one, ← A.mem_nonunits_iff])
    exact (div_eq_one_iff_eq hα0).mp this
  obtain ⟨β, hβ, hβU⟩ := hK n hn α hα
  have hβ0 : β ≠ 0 := fun h0 => hz0 (by rw [← hβ, h0, zero_pow hn0])
  have hβfix : ∀ g ∈ U, g ∈ A.decompositionSubgroup K₁ → ϕ g β = β := by
    intro g hgU hgD
    have := hβU g hgU
    rw [hαfix g hgU hgD, div_self hα0, hι.map_one, eq_comm, div_eq_one_iff_eq hβ0] at this
    exact this
  -- the root of unity congruent to `β`
  have hvβ : B.valuation β = 1 := by
    have : B.valuation β ^ n = 1 := by rw [← map_pow, hβ, hvz]
    exact (pow_eq_one_iff_of_nonneg zero_le hn0).mp this
  have hβB : β ∈ B := (B.valuation_le_one_iff _).mp hvβ.le
  obtain ⟨ω, k, hk, hωk, hω⟩ := exists_pow_eq_one_sub_mem_nonunits (K := K₂) F₂ B hB hβB
    (fun h => (B.mem_nonunits_iff.mp h).ne hvβ)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (by simp)
  have : NeZero (k : K₂') := ⟨hk⟩
  have : NeZero k := ⟨hk0⟩
  obtain ⟨ζk, hζk⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' k
  obtain ⟨-, h, hhD, hhζ⟩ := hfr hk hζk
  obtain ⟨j, -, hj⟩ := hζk.eq_pow_of_pow_eq_one hωk
  have hhω : ∀ i : ℕ, (h ^ i) ω = ω ^ (Q ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ← hj, map_pow, hhζ]
      simp only [← pow_mul]
      congr 1
      ring
  -- `h ^ d` fixes `β`
  obtain ⟨g, hgU, hg⟩ := Subgroup.mem_map.mp (hdU h)
  have hg' : ϕ g = h ^ d := hg
  have hgD : g ∈ A.decompositionSubgroup K₁ := by
    have h1 : ϕ g ∈ B.decompositionSubgroup K₂ := by
      rw [hg']
      exact pow_mem hhD d
    rw [← hAB] at h1
    obtain ⟨g', hg'D, hgg'⟩ := Subgroup.mem_map.mp h1
    rw [← ϕ.injective hgg']
    exact hg'D
  have hβh : (h ^ d) β = β := by
    rw [← hg']
    exact hβfix g hgU hgD
  have h9 : ω - ω ^ (Q ^ d) ∈ B.nonunits := by
    have h1 := (apply_mem_nonunits_iff B (pow_mem hhD d) (β - ω)).mpr hω
    rw [map_sub, hβh, hhω d] at h1
    have e : ω - ω ^ (Q ^ d) = (β - ω ^ (Q ^ d)) - (β - ω) := by ring
    rw [e]
    exact B.nonunits.sub_mem h1 hω
  have hωQ : ω = ω ^ (Q ^ d) := eq_of_pow_eq_one_of_sub_mem_nonunits B hk0
    (natCast_not_mem_nonunits_of_ne_zero (K := K₂) F₂ B hk) hωk
    (by rw [← pow_mul, mul_comm, pow_mul, hωk, one_pow]) h9
  have hω0 : ω ≠ 0 :=
    ne_zero_pow (fun he => hk (by rw [he, Nat.cast_zero])) (hωk.trans_ne one_ne_zero)
  have hωn : ω ^ n = 1 := by
    have h1 : ω ^ (n + 1) = ω := by
      rw [hn_def, Nat.sub_add_cancel hQ1]
      exact hωQ.symm
    rw [pow_succ] at h1
    exact (mul_eq_right₀ hω0).mp h1
  rw [← hβ]
  have hωB : ω ∈ B := mem_valuationSubring_of_pow_eq_one B hk0 hωk
  have := pow_sub_pow_mem_nonunits B hβB hωB hω n
  rwa [hωn] at this

include F₁ F₂ in
-- In equal characteristic, if the homeomorphism `ϕ` maps the inertia groups of matched valuation
-- subrings onto each other, an identification of the roots of unity that is tame compatible is
-- residue compatible.
theorem isResCompat_of_isTameCompat {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} (he : IsHomeomorph ϕ)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (ht : IsTameCompat ϕ ι) : IsResCompat ϕ ι := by
  intro x y hxy A B hA hB hAB m ζ hm hζ hxζ
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have hval := isValCompat_of_isTameCompat (F₁ := F₁) (F₂ := F₂) hI hp hι ht
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hζ0 : ζ ≠ 0 :=
    ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hζ.trans_ne one_ne_zero)
  have hιζ0 : ι ζ ≠ 0 := fun h0 => by
    have := hι.pow_eq_one hm hζ
    rw [h0, zero_pow hm0] at this
    exact zero_ne_one this
  have hrel := KRel.mul hι hxy (KRel.inv hι (krel_of_pow_eq_one hι hm hζ))
  have hvζ : A.valuation ζ = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le hm0).mp (by rw [← map_pow, hζ, map_one])
  have hvιζ : B.valuation (ι ζ) = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le hm0).mp (by rw [← map_pow, hι.pow_eq_one hm hζ, map_one])
  have hu : x * ζ⁻¹ - 1 ∈ A.nonunits := by
    have e : x * ζ⁻¹ - 1 = (x - ζ) * ζ⁻¹ := by field_simp
    rw [e, ValuationSubring.mem_nonunits_iff, map_mul, map_inv₀, hvζ, inv_one, mul_one,
      ← ValuationSubring.mem_nonunits_iff]
    exact hxζ
  have hz := sub_one_mem_nonunits_of_krel (F₁ := F₁) (F₂ := F₂) he hp hι hval hrel hA hB hAB hu
  have e : y - ι ζ = (y * (ι ζ)⁻¹ - 1) * ι ζ := by field_simp
  rw [e, ValuationSubring.mem_nonunits_iff, map_mul, hvιζ, mul_one,
    ← ValuationSubring.mem_nonunits_iff]
  exact hz

include F₁ F₂ in
omit [Finite F₁] [Finite F₂] [FunctionField F₁ K₁] [FunctionField F₂ K₂] in
-- Under the hypotheses of `isResCompat_of_isTameCompat`, `ϕ.symm` has a tame compatible
-- identification `ι'` of the roots of unity such that `x` and `y` have matching Kummer classes for
-- `ϕ` and `ι` whenever `y` and `x` have matching Kummer classes for `ϕ.symm` and `ι'`.
theorem exists_rootIso_symm {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} (he : IsHomeomorph ϕ)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (ht : IsTameCompat ϕ ι) :
    ∃ ι' : K₂' → K₁', IsRootIso ϕ.symm ι' ∧ IsTameCompat ϕ.symm ι' ∧
      ∀ x y, KRel ϕ.symm ι' y x → KRel ϕ ι x y := by
  classical
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have hm12 : ∀ m : ℕ, (m : K₁') ≠ 0 → (m : K₂') ≠ 0 := fun m hm =>
    natCast_ne_zero_of_ringChar_eq (F₁ := F₁) (F₂ := F₂) (K₁ := K₁) (K₂ := K₂) hp hm
  have hm21 : ∀ m : ℕ, (m : K₂') ≠ 0 → (m : K₁') ≠ 0 := fun m hm =>
    natCast_ne_zero_of_ringChar_eq (F₁ := F₂) (F₂ := F₁) (K₁ := K₂) (K₂ := K₁) hp.symm hm
  let ι' : K₂' → K₁' := fun ξ =>
    if h : ∃ ζ : K₁', ζ ^ orderOf ξ = 1 ∧ ι ζ = ξ then h.choose else 1
  have hP : ∀ {m : ℕ}, (m : K₂') ≠ 0 → ∀ {ξ : K₂'}, ξ ^ m = 1 → ι' ξ ^ m = 1 ∧ ι (ι' ξ) = ξ := by
    intro m hm ξ hξ
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hξ
    have hn1 : ((orderOf ξ : ℕ) : K₁') ≠ 0 :=
      hm21 _ fun h0 => hm (by rw [hk, Nat.cast_mul, h0, zero_mul])
    obtain ⟨ζ, hζ, hιζ⟩ := hι.surjective hn1 (pow_orderOf_eq_one ξ)
    have hc : ∃ ζ : K₁', ζ ^ orderOf ξ = 1 ∧ ι ζ = ξ := ⟨ζ, hζ, hιζ⟩
    have e : ι' ξ = hc.choose := by simp only [ι', hc, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := hc.choose_spec
    rw [e]
    exact ⟨by rw [hk, pow_mul, h1, one_pow], h2⟩
  have hQ : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ : K₁'}, ζ ^ m = 1 → ι' (ι ζ) = ζ := by
    intro m hm ζ hζ
    obtain ⟨h1, h2⟩ := hP (hm12 m hm) (hι.pow_eq_one hm hζ)
    exact hι.injective hm h1 hζ h2
  have hιs : IsRootIso ϕ.symm ι' := by
    refine ⟨fun hm _ hξ => (hP hm hξ).1, fun {m} hm {ξ ξ'} hξ hξ' => ?_,
      fun {m} hm {ξ ξ'} hξ hξ' h => ?_, fun {m} hm {ζ} hζ => ?_, fun {m} hm {ξ} hξ h => ?_⟩
    · have hm1 := hm21 m hm
      have hξξ' : (ξ * ξ') ^ m = 1 := by rw [mul_pow, hξ, hξ', one_mul]
      obtain ⟨a1, a2⟩ := hP hm hξξ'
      obtain ⟨b1, b2⟩ := hP hm hξ
      obtain ⟨c1, c2⟩ := hP hm hξ'
      apply hι.injective hm1 a1 (by rw [mul_pow, b1, c1, one_mul])
      rw [a2, hι.map_mul hm1 b1 c1, b2, c2]
    · obtain ⟨-, b2⟩ := hP hm hξ
      obtain ⟨-, c2⟩ := hP hm hξ'
      rw [← b2, ← c2, h]
    · have hm1 := hm21 m hm
      exact ⟨ι ζ, hι.pow_eq_one hm1 hζ, hQ hm1 hζ⟩
    · have hm1 := hm21 m hm
      obtain ⟨b1, b2⟩ := hP hm hξ
      have hhξ : (h ξ) ^ m = 1 := by rw [← map_pow, hξ, map_one]
      obtain ⟨a1, a2⟩ := hP hm hhξ
      have hg : (ϕ.symm h (ι' ξ)) ^ m = 1 := by rw [← map_pow, b1, map_one]
      apply hι.injective hm1 a1 hg
      rw [a2, hι.map_smul hm1 b1, MulEquiv.apply_symm_apply, b2]
  have hts : IsTameCompat ϕ.symm ι' := by
    intro B A hB hA hBA m hm π₂ hπ₂ π₁ hπ₁ ϖ₂ ϖ₁ hϖ₂ hϖ₁ s hs
    have hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ := by
      rw [← hBA, Subgroup.map_map]
      convert Subgroup.map_id _
      ext g
      simp
    have hm1 := hm21 m hm
    have hs' : ϕ.symm s ∈ A.inertiaSubgroupIn K₁ := by
      have : s ∈ (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom := by
        rw [hI A B hA hB hAB]
        exact hs
      obtain ⟨t, ht', rfl⟩ := Subgroup.mem_map.mp this
      simpa using ht'
    have e := ht A B hA hB hAB hm1 π₁ hπ₁ π₂ hπ₂ hϖ₁ hϖ₂ _ hs'
    rw [MulEquiv.apply_symm_apply] at e
    rw [← e, hQ hm1 (galois_ratio_pow_eq_one (ne_zero_of_irreducible hm1 hπ₁ hϖ₁) hϖ₁ _)]
  refine ⟨ι', hιs, hts, fun x y hyx => ?_⟩
  obtain ⟨hy0, hx0, V, hV, hVy, hVx, hK⟩ := hyx
  have he' : IsHomeomorph ϕ.symm :=
    ϕ.toEquiv.symm.isHomeomorph_iff.mpr (ϕ.toEquiv.isHomeomorph_iff.mp he).symm
  refine krel_of_exists hι hx0 hy0 (U := V.map ϕ.symm.toMonoidHom)
    (by rw [Subgroup.coe_map]; exact he'.isOpenMap _ hV) (fun g hg => ?_) (fun g hg => ?_)
    (fun m hm => ?_)
  · obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
    exact hVx h hh
  · obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
    simpa using hVy h hh
  · have hm2 := hm12 m hm
    have : NeZero (m : K₂') := ⟨hm2⟩
    obtain ⟨β, hβ⟩ := IsSepClosed.exists_pow_nat_eq y m
    obtain ⟨α, hα, hαβ⟩ := hK m hm2 β hβ
    refine ⟨α, β, hα, hβ, fun g hg => ?_⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
    have e := hαβ h hh
    change ι (ϕ.symm h α / α) = ϕ (ϕ.symm h) β / β
    rw [← e, MulEquiv.apply_symm_apply]
    exact (hP hm2 (KRel.root_pow_eq_one hy0 hβ (hVy h hh))).2

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
