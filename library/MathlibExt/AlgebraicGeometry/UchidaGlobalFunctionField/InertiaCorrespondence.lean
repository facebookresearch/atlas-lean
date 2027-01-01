/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.CyclotomicPrimes
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalStructure
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.WildInertia
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.TameInertia
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Inertia groups as a group-theoretic invariant of decomposition groups

Let `K` be a global function field with separable closure `K'` and `A` a nontrivial valuation
subring of `K'`. For a positive natural number `s` divisible by the characteristic of `K`, the
inertia group of `A` is the largest subgroup of the decomposition group of `A`, normalised by it,
all of whose commutators are pro-`s` elements. This property of a subgroup is preserved by
topological group isomorphisms.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

section ProPow

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- `x` is pro-`s`: every open subgroup contains `x ^ (s ^ k)` for some `k`. -/
def IsProPowElement (s : ℕ) (x : G) : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ k : ℕ, x ^ (s ^ k) ∈ U

-- Continuous group homomorphisms preserve pro-`s` elements.
theorem IsProPowElement.map {s : ℕ} {x : G} (hx : IsProPowElement s x) (f : G →* H)
    (hf : Continuous f) : IsProPowElement s (f x) := by
  intro U hU
  obtain ⟨k, hk⟩ := hx (U.comap f) (hU.preimage hf)
  exact ⟨k, by simpa [map_pow] using hk⟩

-- A pro-`s` element is pro-`t` when `s` divides `t`.
private theorem IsProPowElement.of_dvd {s t : ℕ} (hst : s ∣ t) {x : G} (hx : IsProPowElement s x) :
    IsProPowElement t x := by
  intro U hU
  obtain ⟨k, hk⟩ := hx U hU
  obtain ⟨c, rfl⟩ := hst
  exact ⟨k, by rw [mul_pow, pow_mul]; exact U.pow_mem hk _⟩

/-- `N` is a subgroup of `D` normalised by `D`, and every commutator of two elements of `N` is
pro-`s`. -/
def IsNormalProPowCommutator (s : ℕ) (D N : Subgroup G) : Prop :=
  N ≤ D ∧ (∀ g ∈ D, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
    ∀ x ∈ N, ∀ y ∈ N, IsProPowElement s (x * y * x⁻¹ * y⁻¹)

-- The normal pro-`s` commutator property is preserved by topological group isomorphisms.
theorem IsNormalProPowCommutator.map (ϕ : G ≃* H) (hϕ : IsHomeomorph ϕ) {s : ℕ}
    {D N : Subgroup G} (h : IsNormalProPowCommutator s D N) :
    IsNormalProPowCommutator s (D.map ϕ.toMonoidHom) (N.map ϕ.toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.1, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨n, hn, rfl⟩
    exact ⟨g * n * g⁻¹, h.2.1 g hg n hn, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa using (h.2.2 x hx y hy).map ϕ.toMonoidHom hϕ.continuous

end ProPow

section Ratio

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- For `ϖ ≠ 0`, ratios `σ ϖ / ϖ` are multiplicative when `σ` fixes the second ratio.
theorem ratio_mul {ϖ : L} (hϖ : ϖ ≠ 0) (σ τ : L ≃ₐ[K] L) (h : σ (τ ϖ / ϖ) = τ ϖ / ϖ) :
    (σ * τ) ϖ / ϖ = σ ϖ / ϖ * (τ ϖ / ϖ) := by
  set r := τ ϖ / ϖ with hr
  have e : τ ϖ = r * ϖ := by rw [hr]; field_simp
  rw [AlgEquiv.mul_apply, e, map_mul, h]
  ring

private theorem ratio_conj {ϖ : L} (hϖ : ϖ ≠ 0) (x τ : L ≃ₐ[K] L) (h : τ (x⁻¹ ϖ / ϖ) = x⁻¹ ϖ / ϖ) :
    (x * τ * x⁻¹) ϖ / ϖ = x (τ ϖ / ϖ) := by
  set c := x⁻¹ ϖ / ϖ with hc
  have hxϖ : x⁻¹ ϖ ≠ 0 := by simpa using hϖ
  have e1 : x⁻¹ ϖ = c * ϖ := by rw [hc]; field_simp
  have hc0 : c ≠ 0 := div_ne_zero hxϖ hϖ
  have e2 : ϖ = x c * x ϖ := by
    have := congrArg x e1
    rwa [map_mul, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
  have hxc : x c ≠ 0 := by simpa using hc0
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul, h, map_mul, map_div₀ x (τ ϖ) ϖ]
  calc x c * x (τ ϖ) / ϖ = x c * x (τ ϖ) / (x c * x ϖ) := by rw [← e2]
    _ = x (τ ϖ) / x ϖ := mul_div_mul_left _ _ hxc

end Ratio

section GlobalFunctionField

/-- The tame ratio `τ ↦ τ ϖ / ϖ`, a homomorphism from the inertia group of `A` to `Lˣ`, for a
nonzero `ϖ` with `ϖ ^ M ∈ K`, where `M ≠ 0` is a unit of `A`. -/
noncomputable def tameRatio {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) {ϖ : L} (hϖ : ϖ ≠ 0) {M : ℕ} (hM : M ≠ 0)
    (hMA : (M : L) ∉ A.nonunits) (hc : ϖ ^ M ∈ (algebraMap K L).range) :
    A.inertiaSubgroupIn K →* Lˣ where
  toFun τ := Units.mk0 ((τ : L ≃ₐ[K] L) ϖ / ϖ) (div_ne_zero (by simpa using hϖ) hϖ)
  map_one' := Units.ext (by simp [hϖ])
  map_mul' σ τ := Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mk0, Units.val_mul]
    refine ratio_mul hϖ _ _ ?_
    refine ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits
      σ.2 hM hMA ?_
    obtain ⟨c, hc⟩ := hc
    rw [div_pow, ← map_pow, ← hc, AlgEquiv.commutes,
      div_self (by rw [hc]; exact pow_ne_zero _ hϖ)]

-- The value of the tame ratio at an inertia element.
theorem tameRatio_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) {ϖ : L} (hϖ : ϖ ≠ 0) {M : ℕ} (hM : M ≠ 0)
    (hMA : (M : L) ∉ A.nonunits) (hc : ϖ ^ M ∈ (algebraMap K L).range)
    (τ : A.inertiaSubgroupIn K) :
    ((tameRatio A hϖ hM hMA hc τ : Lˣ) : L) = (τ : L ≃ₐ[K] L) ϖ / ϖ := rfl

-- For `ϖ ≠ 0` with `ϖ ^ M` in `K`, the ratio `g ↦ g ϖ / ϖ` is a homomorphism on the subgroup of
-- `L ≃ₐ[K] L` fixing the `M`-th roots of unity.
private noncomputable def rootRatio {K L : Type*} [Field K] [Field L] [Algebra K L] {ϖ : L}
    (hϖ : ϖ ≠ 0) {M : ℕ} (hc : ϖ ^ M ∈ (algebraMap K L).range) :
    _root_.fixingSubgroup (L ≃ₐ[K] L) {η : L | η ^ M = 1} →* Lˣ where
  toFun g := Units.mk0 ((g : L ≃ₐ[K] L) ϖ / ϖ) (div_ne_zero (by simpa using hϖ) hϖ)
  map_one' := Units.ext (by simp [hϖ])
  map_mul' σ τ := Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mk0, Units.val_mul]
    have h1 : ((τ : L ≃ₐ[K] L) ϖ / ϖ) ^ M = 1 := by
      obtain ⟨c, hc⟩ := hc
      rw [div_pow, ← map_pow, ← hc, AlgEquiv.commutes,
        div_self (by rw [hc]; exact pow_ne_zero _ hϖ)]
    exact ratio_mul hϖ _ _ ((_root_.mem_fixingSubgroup_iff _).mp σ.2 _ h1)

private theorem rootRatio_apply {K L : Type*} [Field K] [Field L] [Algebra K L] {ϖ : L}
    (hϖ : ϖ ≠ 0) {M : ℕ} (hc : ϖ ^ M ∈ (algebraMap K L).range)
    (g : _root_.fixingSubgroup (L ≃ₐ[K] L) {η : L | η ^ M = 1}) :
    ((rootRatio hϖ hc g : Lˣ) : L) = (g : L ≃ₐ[K] L) ϖ / ϖ := rfl

-- Elements outside inertia move a root of unity of some admissible order. Let `K` be a global
-- function field over a finite field `F` with separable closure `K'`, `A` a nontrivial valuation
-- subring of `K'` and `s ≠ 0` a natural number. An element of the decomposition group of `A`
-- outside its inertia group moves some root of unity whose order is coprime to `s` and a unit of
-- `A`.
private theorem exists_pow_eq_one_apply_ne_of_not_mem_inertiaSubgroupIn {F K K' : Type*} [Field F]
    [Finite F] [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K']
    [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {x : Gal(K'/K)}
    (hxD : x ∈ A.decompositionSubgroup K) (hxI : x ∉ A.inertiaSubgroupIn K) {s : ℕ}
    (hs : s ≠ 0) :
    ∃ (ζ : K') (m : ℕ), m ≠ 0 ∧ Nat.Coprime m s ∧ (m : K') ∉ A.nonunits ∧ ζ ^ m = 1 ∧
      x ζ ≠ ζ := by
  have hfix := mt (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hxD).mpr hxI
  push Not at hfix
  obtain ⟨ζ₀, n₀, hn₀, hn₀A, hζ₀, hxζ₀⟩ := hfix
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hn₀K : (n₀ : K') ≠ 0 := by
    intro h
    apply hn₀A
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  have hpn₀ : Nat.Coprime p n₀ :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hn₀K ((CharP.cast_eq_zero_iff K' p n₀).mpr h)
  set d := n₀.totient with hd
  have hd0 : 0 < d := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hζ₀d : ζ₀ ^ (p ^ d) = ζ₀ := by
    have h1 : n₀ ∣ p ^ d - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp
      (Nat.ModEq.pow_totient hpn₀).symm
    obtain ⟨j, hj⟩ := h1
    calc ζ₀ ^ (p ^ d) = ζ₀ ^ (p ^ d - 1) * ζ₀ := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
      _ = ζ₀ := by rw [hj, pow_mul, hζ₀, one_pow, one_mul]
  obtain ⟨ℓ, hℓ, hℓB, hdℓ⟩ := exists_prime_lt_dvd_orderOf hp hd0 (s + p)
  have hℓK : (ℓ : K') ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp ((CharP.cast_eq_zero_iff K' p ℓ).mp h)
    omega
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  refine ⟨ζ, ℓ, hℓ.ne_zero, (Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun h => ?_, ?_,
    hζ.pow_eq_one, fun hxζ => hxζ₀ ?_⟩
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hs) h
    omega
  · exact natCast_not_mem_nonunits A hp fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp h
      omega
  · obtain ⟨k, hk⟩ := hdℓ
    refine apply_eq_self_of_pow_eq_self_of_isPrimitiveRoot (x : K' →+* K') hℓ hζ hxζ ?_
    rw [hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hζ₀d]

-- The inertia group of a valuation subring `A` is normalised by the decomposition group of `A`.
theorem conj_mem_inertiaSubgroupIn {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring L} {g n : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K)
    (hn : n ∈ A.inertiaSubgroupIn K) : g * n * g⁻¹ ∈ A.inertiaSubgroupIn K := by
  have hI : (A.inertiaSubgroup K).Normal := MonoidHom.normal_ker _
  obtain ⟨n', hn', rfl⟩ := Subgroup.mem_map.mp hn
  exact Subgroup.mem_map.mpr ⟨_, hI.conj_mem n' hn' ⟨g, hg⟩, by simp⟩

-- For a nontrivial `A` and `s` divisible by the characteristic, the inertia group of `A` is a
-- subgroup of the decomposition group of `A`, normalised by it, with pro-`s` commutators.
theorem isNormalProPowCommutator_inertiaSubgroupIn {F K K' : Type*} [Field F] [Finite F]
    [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K']
    [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {s : ℕ}
    (hs : ringChar F ∣ s) :
    IsNormalProPowCommutator s (A.decompositionSubgroup K) (A.inertiaSubgroupIn K) := by
  refine ⟨?_, fun g hg n hn => conj_mem_inertiaSubgroupIn hg hn, ?_⟩
  · rintro _ ⟨⟨g, hg⟩, -, rfl⟩
    exact hg
  · intro x hx y hy
    have hc : x * y * x⁻¹ * y⁻¹ ∈ A.inertiaSubgroupIn K :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy) (Subgroup.inv_mem _ hx))
        (Subgroup.inv_mem _ hy)
    refine IsProPowElement.of_dvd hs
      (exists_pow_pow_mem_of_mem_inertiaSubgroupIn (F := F) A hA hc ?_)
    intro ϖ M hM hMA hϖM
    rcases eq_or_ne ϖ 0 with rfl | hϖ
    · simp
    set θ := tameRatio A hϖ hM hMA hϖM
    have hθ : θ ⟨x * y * x⁻¹ * y⁻¹, hc⟩ = 1 := by
      have e : (⟨x * y * x⁻¹ * y⁻¹, hc⟩ : A.inertiaSubgroupIn K) =
          ⟨x, hx⟩ * ⟨y, hy⟩ * (⟨x, hx⟩)⁻¹ * (⟨y, hy⟩)⁻¹ := rfl
      rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (θ ⟨x, hx⟩),
        mul_inv_cancel, one_mul, mul_inv_cancel]
    have h1 := congrArg (fun u : K'ˣ => (u : K')) hθ
    simp only [θ, tameRatio_apply, Units.val_one] at h1
    exact (div_eq_one_iff_eq hϖ).mp h1

-- For a nontrivial `A` and `s ≠ 0`, every subgroup of the decomposition group of `A` that is
-- normalised by it and has pro-`s` commutators lies in the inertia group of `A`.
theorem le_inertiaSubgroupIn_of_isNormalProPowCommutator {F K K' : Type*} [Field F] [Finite F]
    [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K']
    [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {s : ℕ} (hs : s ≠ 0)
    {N : Subgroup Gal(K'/K)} (hN : IsNormalProPowCommutator s (A.decompositionSubgroup K) N) :
    N ≤ A.inertiaSubgroupIn K := by
  intro x hxN
  by_contra hxI
  have hxD : x ∈ A.decompositionSubgroup K := hN.1 hxN
  obtain ⟨ζ, m, hm0, hms, hmA, hζ, hxζ⟩ :=
    exists_pow_eq_one_apply_ne_of_not_mem_inertiaSubgroupIn (F := F) A hA hxD hxI hs
  set M := m * m with hMdef
  have hM0 : M ≠ 0 := mul_ne_zero hm0 hm0
  have hmv : A.valuation (m : K') = 1 := by
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at hmA
    exact le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A m)) hmA
  have hMA : (M : K') ∉ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, hMdef, Nat.cast_mul, map_mul, hmv, one_mul]
    exact lt_irrefl 1
  obtain ⟨c, ϖ, hϖ0, hϖ, hsurj⟩ :=
    exists_mem_decompositionSubgroup_apply_eq_mul (F := F) (K := K) A hA hM0 hMA
  have hϖM : ϖ ^ M ∈ (algebraMap K K').range := ⟨c, hϖ.symm⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hMK : (M : K') ≠ 0 := by
    intro h
    apply hMA
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  have : NeZero (M : K') := ⟨hMK⟩
  have : NeZero M := ⟨hM0⟩
  obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' M
  obtain ⟨τ, hτD, hτμ, hτϖ⟩ := hsurj ζ' hζ'.pow_eq_one
  obtain ⟨a, -, ha⟩ := hζ'.eq_pow_of_pow_eq_one
    (show (x ζ') ^ M = 1 by rw [← map_pow, hζ'.pow_eq_one, map_one])
  have hxμ : ∀ η : K', η ^ M = 1 → x η = η ^ a := by
    intro η hη
    obtain ⟨j, -, rfl⟩ := hζ'.eq_pow_of_pow_eq_one hη
    rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  set Φ := _root_.fixingSubgroup Gal(K'/K) {η : K' | η ^ M = 1} with hΦ
  have hΦμ : ∀ g : Gal(K'/K), g ∈ Φ ↔ ∀ η : K', η ^ M = 1 → g η = η := fun g =>
    _root_.mem_fixingSubgroup_iff _
  have hτΦ : τ ∈ Φ := (hΦμ τ).mpr hτμ
  have hconjΦ : ∀ g ∈ Φ, x * g * x⁻¹ ∈ Φ := by
    intro g hg
    refine (hΦμ _).mpr fun η hη => ?_
    have h1 : g (x⁻¹ η) = x⁻¹ η := (hΦμ g).mp hg _ (by rw [← map_pow, hη, map_one])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]
  set c₁ := x * τ * x⁻¹ * τ⁻¹ with hc₁
  have hc₁N : c₁ ∈ N := by
    have h1 : τ * x⁻¹ * τ⁻¹ ∈ N := hN.2.1 τ hτD x⁻¹ (N.inv_mem hxN)
    have e : c₁ = x * (τ * x⁻¹ * τ⁻¹) := by simp only [hc₁, mul_assoc]
    rw [e]
    exact N.mul_mem hxN h1
  have hxτΦ : x * τ * x⁻¹ ∈ Φ := hconjΦ τ hτΦ
  have hc₁Φ : c₁ ∈ Φ := Φ.mul_mem hxτΦ (Φ.inv_mem hτΦ)
  have hxc₁Φ : x * c₁ * x⁻¹ ∈ Φ := hconjΦ c₁ hc₁Φ
  set c₂ := x * c₁ * x⁻¹ * c₁⁻¹ with hc₂
  have hc₂Φ : c₂ ∈ Φ := Φ.mul_mem hxc₁Φ (Φ.inv_mem hc₁Φ)
  have hc₂pro : IsProPowElement s c₂ := hN.2.2 x hxN c₁ hc₁N
  set θ := rootRatio (K := K) hϖ0 hϖM with hθdef
  have hrM : ∀ g : Gal(K'/K), (g ϖ / ϖ) ^ M = 1 := by
    intro g
    rw [div_pow, ← map_pow, hϖ, AlgEquiv.commutes, div_self (by rw [← hϖ]; exact pow_ne_zero _ hϖ0)]
  have hconj : ∀ g : Gal(K'/K), g ∈ Φ → (x * g * x⁻¹) ϖ / ϖ = x (g ϖ / ϖ) := fun g hg =>
    ratio_conj hϖ0 x g ((hΦμ g).mp hg _ (hrM x⁻¹))
  have hτr : τ ϖ / ϖ = ζ' := by rw [hτϖ, mul_div_cancel_right₀ _ hϖ0]
  set u := θ ⟨τ, hτΦ⟩ with hu
  have huval : (u : K') = ζ' := by
    rw [hu, hθdef, rootRatio_apply]
    exact hτr
  have hθxτ : θ ⟨x * τ * x⁻¹, hxτΦ⟩ = u ^ a := by
    apply Units.ext
    rw [hθdef, rootRatio_apply, Units.val_pow_eq_pow_val, huval]
    change (x * τ * x⁻¹) ϖ / ϖ = ζ' ^ a
    rw [hconj τ hτΦ, hτr, ha]
  have hθc₁ : θ ⟨c₁, hc₁Φ⟩ = u ^ a * u⁻¹ := by
    have e : (⟨c₁, hc₁Φ⟩ : Φ) = ⟨x * τ * x⁻¹, hxτΦ⟩ * (⟨τ, hτΦ⟩)⁻¹ := rfl
    rw [e, map_mul, map_inv, hθxτ]
  have hθxc₁ : θ ⟨x * c₁ * x⁻¹, hxc₁Φ⟩ = (u ^ a * u⁻¹) ^ a := by
    apply Units.ext
    rw [hθdef, rootRatio_apply]
    change (x * c₁ * x⁻¹) ϖ / ϖ = _
    rw [hconj c₁ hc₁Φ]
    have h1 : c₁ ϖ / ϖ = ((u ^ a * u⁻¹ : K'ˣ) : K') := by
      rw [← hθc₁, hθdef, rootRatio_apply]
    rw [h1, hxμ _ (by rw [← h1]; exact hrM c₁), Units.val_pow_eq_pow_val]
  have hθc₂ : θ ⟨c₂, hc₂Φ⟩ = (u ^ a * u⁻¹) ^ a * (u ^ a * u⁻¹)⁻¹ := by
    have e : (⟨c₂, hc₂Φ⟩ : Φ) = ⟨x * c₁ * x⁻¹, hxc₁Φ⟩ * (⟨c₁, hc₁Φ⟩)⁻¹ := rfl
    rw [e, map_mul, map_inv, hθxc₁, hθc₁]
  -- a pro-`s` element of `Φ` has trivial ratio
  have hθc₂1 : θ ⟨c₂, hc₂Φ⟩ = 1 := by
    obtain ⟨k, hfix⟩ : ∃ k, (c₂ ^ (s ^ k)) ϖ = ϖ :=
      hc₂pro (MulAction.stabilizer Gal(K'/K) ϖ) (stabilizer_isOpen_of_isIntegral ϖ)
    have hpowΦ : c₂ ^ (s ^ k) ∈ Φ := Subgroup.pow_mem _ hc₂Φ _
    have h1 : θ ⟨c₂, hc₂Φ⟩ ^ (s ^ k) = 1 := by
      rw [← map_pow]
      apply Units.ext
      have e : (⟨c₂, hc₂Φ⟩ : Φ) ^ (s ^ k) = ⟨c₂ ^ (s ^ k), hpowΦ⟩ := rfl
      rw [e, hθdef, rootRatio_apply, Units.val_one]
      change (c₂ ^ (s ^ k)) ϖ / ϖ = 1
      rw [hfix, div_self hϖ0]
    have h2 : θ ⟨c₂, hc₂Φ⟩ ^ M = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hθdef, rootRatio_apply, Units.val_one]
      exact hrM c₂
    have hcop : Nat.Coprime (s ^ k) M := by
      rw [hMdef]
      exact Nat.Coprime.pow_left _ (Nat.Coprime.mul_right hms.symm hms.symm)
    have := (pow_gcd_eq_one (a := θ ⟨c₂, hc₂Φ⟩) (m := s ^ k) (n := M)).mpr ⟨h1, h2⟩
    rwa [hcop, pow_one] at this
  -- hence `M ∣ (a - 1) ^ 2`, so `m ∣ a - 1`, and `x` fixes `ζ`
  have hprim : IsPrimitiveRoot u M := IsPrimitiveRoot.coe_units_iff.mp (huval ▸ hζ')
  have hzpow : u ^ (((a : ℤ) - 1) * ((a : ℤ) - 1)) = 1 := by
    rw [← hθc₂1, hθc₂]
    rw [show u ^ a * u⁻¹ = u ^ ((a : ℤ) - 1) by rw [zpow_sub_one, zpow_natCast]]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  have hdvd : (M : ℤ) ∣ ((a : ℤ) - 1) * ((a : ℤ) - 1) := (hprim.zpow_eq_one_iff_dvd _).mp hzpow
  have hdvd' : (m : ℤ) ∣ (a : ℤ) - 1 := by
    rw [hMdef, Nat.cast_mul] at hdvd
    have h1 : m * m ∣ ((a : ℤ) - 1).natAbs * ((a : ℤ) - 1).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_mul] using this
    have h2 : m ∣ ((a : ℤ) - 1).natAbs := by
      rw [← pow_two, ← pow_two] at h1
      exact (Nat.pow_dvd_pow_iff two_ne_zero).mp h1
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h2)
  apply hxζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0] at hζ
    exact zero_ne_one hζ
  have hζM : ζ ^ M = 1 := by rw [hMdef, pow_mul, hζ, one_pow]
  rw [hxμ ζ hζM]
  obtain ⟨t, ht⟩ := hdvd'
  have e : ((a : ℤ)) = 1 + m * t := by linarith
  have h1 : ζ ^ ((a : ℤ)) = ζ := by
    rw [e, zpow_add₀ hζ0, zpow_one, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]
  rwa [zpow_natCast] at h1

end GlobalFunctionField

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
