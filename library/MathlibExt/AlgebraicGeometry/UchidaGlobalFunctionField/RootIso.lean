/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerCore
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.CyclotomicMatching
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Additivity
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.FrobeniusImage
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.TameRatio
import MathlibExt.RingTheory.Valuation.CommonExtension

/-!
# The identification of roots of unity

Internal step of the reconstruction in Uchida's theorem. Let `ϕ` be a topological isomorphism of the
absolute Galois groups of two global function fields of equal characteristic that matches the
decomposition groups of the nontrivial valuation subrings of the two separable closures, in both
directions, the inertia groups of matched valuation subrings, and the cyclotomic characters. Then
some identification of the roots of unity (`IsRootIso`) matches the tame characters at every pair of
matched valuation subrings (`IsTameCompat`).
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

open scoped Pointwise

-- For `n` nonzero in `K'`, the tame ratio of exponent `n` of an inertia element is the `k`-th power
-- of its tame ratio of exponent `n * k`.
private theorem ratio_pow_level {K K' : Type*} [Field K] [Field K'] [Algebra K K'] (F : Type*)
    [Field F] [Finite F] [Algebra (RatFunc F) K] (A : ValuationSubring K') {n k : ℕ}
    (hn : (n : K') ≠ 0) {π : A.comap (algebraMap K K')} (hπ : Irreducible π)
    {ϖ ϖ' : K'} (hϖ : ϖ ^ (n * k) = algebraMap K K' π) (hϖ' : ϖ' ^ n = algebraMap K K' π)
    {s : Gal(K'/K)} (hs : s ∈ A.inertiaSubgroupIn K) : s ϖ' / ϖ' = (s ϖ / ϖ) ^ k := by
  have h := ratio_eq_of_irreducible F A hn hπ hπ (π' := π) (ϖ := ϖ') (ϖ' := ϖ ^ k) hϖ'
    (by rw [← pow_mul, mul_comm, hϖ]) hs
  rw [← h, map_pow, div_pow]

-- For a nontrivial `A`, if `s` lies in the inertia group of `u • A`, then `u⁻¹ * s * u` lies in the
-- inertia group of `A`.
private theorem conj_mem_inertiaSubgroupIn_of_smul {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] [IsSepClosure K K'] (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (u : Gal(K'/K)) {s : Gal(K'/K)} (hs : s ∈ (u • A).inertiaSubgroupIn K) :
    u⁻¹ * s * u ∈ A.inertiaSubgroupIn K := by
  have huA : u • A ≠ ⊤ := by
    intro htop
    apply hA
    rw [eq_top_iff]
    intro x _
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := u), htop]
    exact ValuationSubring.mem_top _
  have hsD := Subgroup.map_subtype_le _ hs
  have hD : u⁻¹ * s * u ∈ A.decompositionSubgroup K := by
    change (u⁻¹ * s * u) • A = A
    rw [mul_smul, mul_smul, show s • u • A = u • A from hsD, inv_smul_smul]
  refine (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hD).mpr
    fun ζ n hn hnA hζ => ?_
  have hn' : (n : K') ≠ 0 := fun h0 => hnA (by
    rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have hfix := (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) (u • A) huA hsD).mp hs
    (u ζ) n hn (natCast_not_mem_nonunits_of_ne_zero (K := K) F _ hn')
    (by rw [← map_pow, hζ, map_one])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hfix, ← AlgEquiv.mul_apply, inv_mul_cancel,
    AlgEquiv.one_apply]

-- For `p, c ≥ 2`, powers of `p` congruent mod `p ^ c - 1` have exponents congruent mod `c`.
private theorem modEq_of_pow_modEq {p a b c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c)
    (h : p ^ a ≡ p ^ b [MOD p ^ c - 1]) : a ≡ b [MOD c] := by
  have hone : 1 ≤ p ^ c := Nat.one_le_pow _ _ (by omega)
  have hpc : p ^ c ≡ 1 [MOD p ^ c - 1] := ((Nat.modEq_iff_dvd' hone).mpr dvd_rfl).symm
  have hred : ∀ e, p ^ e ≡ p ^ (e % c) [MOD p ^ c - 1] := fun e => by
    conv_lhs => rw [← Nat.mod_add_div e c, pow_add, pow_mul]
    calc p ^ (e % c) * (p ^ c) ^ (e / c) ≡ p ^ (e % c) * 1 ^ (e / c) [MOD p ^ c - 1] :=
          (Nat.ModEq.refl _).mul (hpc.pow _)
      _ = p ^ (e % c) := by rw [one_pow, mul_one]
  have hlt : ∀ r, r < c → p ^ r < p ^ c - 1 := fun r hr => by
    have h1 : p ^ r ≤ p ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : p ^ c = p * p ^ (c - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : 2 ≤ p ^ (c - 1) := le_trans hp (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : p ^ (c - 1) + 1 < p ^ c := by
      rw [h2]
      nlinarith
    omega
  have e := ((hred a).symm.trans h).trans (hred b)
  have e2 : p ^ (a % c) = p ^ (b % c) :=
    Nat.ModEq.eq_of_lt_of_lt e (hlt _ (Nat.mod_lt _ (by omega))) (hlt _ (Nat.mod_lt _ (by omega)))
  exact Nat.pow_right_injective hp e2

variable {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']

/-- Tame compatibility: if `ϕ` maps the decomposition group of `A ≠ ⊤` onto that of `B ≠ ⊤`, then
`ι (s ϖ₁ / ϖ₁) = ϕ s ϖ₂ / ϖ₂` for every `m` invertible in `K₁'`, all `m`-th roots `ϖ₁` and `ϖ₂` of
uniformizers of `A ∩ K₁` and `B ∩ K₂`, and every `s` in the inertia group of `A`. -/
def IsTameCompat (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (ι : K₁' → K₂') : Prop :=
  ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
    (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
    ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ (π₁ : A.comap (algebraMap K₁ K₁')), Irreducible π₁ →
    ∀ (π₂ : B.comap (algebraMap K₂ K₂')), Irreducible π₂ → ∀ {ϖ₁ : K₁'} {ϖ₂ : K₂'},
    ϖ₁ ^ m = algebraMap K₁ K₁' π₁ → ϖ₂ ^ m = algebraMap K₂ K₂' π₂ →
    ∀ s ∈ A.inertiaSubgroupIn K₁, ι (s ϖ₁ / ϖ₁) = ϕ s ϖ₂ / ϖ₂

include F₁ F₂ K₁ K₂ in
omit [Finite F₁] [Finite F₂] [FunctionField F₁ K₁] [FunctionField F₂ K₂] [IsSepClosure K₁ K₁']
  [IsSepClosure K₂ K₂'] in
-- In equal characteristic, a natural number invertible in `K₁'` is invertible in `K₂'`.
theorem natCast_ne_zero_of_ringChar_eq (hp : ringChar F₁ = ringChar F₂) {m : ℕ}
    (hm : (m : K₁') ≠ 0) : (m : K₂') ≠ 0 := by
  set p := ringChar F₁
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : CharP F₂ p := hp ▸ ringChar.charP F₂
  have : CharP (RatFunc F₂) p :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p
  have : CharP K₂ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p
  have : CharP K₂' p := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p
  exact fun h0 => hm ((CharP.cast_eq_zero_iff K₁' p m).mpr ((CharP.cast_eq_zero_iff K₂' p m).mp h0))

omit [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂'] in
-- On `m`-th roots of unity, for `m` invertible in `K₁'`, an identification of the roots of unity
-- commutes with integer powers.
theorem IsRootIso.map_zpow {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}
    (hι : IsRootIso ϕ ι) {m : ℕ} (hm : (m : K₁') ≠ 0) {ζ : K₁'} (hζ : ζ ^ m = 1) (k : ℤ) :
    ι (ζ ^ k) = ι ζ ^ k := by
  have hpow : ∀ j : ℕ, (ζ ^ j) ^ m = 1 := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  cases k with
  | ofNat j => simpa using hι.map_pow hm hζ j
  | negSucc j =>
    rw [zpow_negSucc, zpow_negSucc, ← hι.map_pow hm hζ (j + 1)]
    have hinv : ((ζ ^ (j + 1))⁻¹) ^ m = 1 := by rw [inv_pow, hpow, inv_one]
    have h1 := hι.map_mul hm hinv (hpow (j + 1))
    have h0 : ζ ^ (j + 1) ≠ 0 :=
      ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) ((hpow (j + 1)).trans_ne one_ne_zero)
    rw [inv_mul_cancel₀ h0, hι.map_one] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm

include F₁ F₂ in
-- In equal characteristic, if the topological isomorphism `ϕ` maps the decomposition group and the
-- inertia group of a nontrivial `A` onto those of a nontrivial `B`, the residue fields of `A ∩ K₁`
-- and `B ∩ K₂` have the same cardinality.
private theorem card_residueField_eq {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} (he : IsHomeomorph ϕ)
    (hp : ringChar F₁ = ringChar F₂) {A : ValuationSubring K₁'} {B : ValuationSubring K₂'}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hIAB : (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂) :
    Nat.card (IsLocalRing.ResidueField (A.comap (algebraMap K₁ K₁'))) =
      Nat.card (IsLocalRing.ResidueField (B.comap (algebraMap K₂ K₂'))) := by
  classical
  obtain ⟨Q₁, hQ₁c, ⟨f₁, hf₁, hQ₁⟩, hfr₁⟩ := exists_frobenius_pow (K := K₁) F₁ A hA
  obtain ⟨Q₂, hQ₂c, ⟨f₂, hf₂, hQ₂⟩, hfr₂⟩ := exists_frobenius_pow (K := K₂) F₂ B hB
  rw [← hQ₁c, ← hQ₂c]
  set p := ringChar F₁
  have hp' : p.Prime := CharP.char_is_prime F₁ p
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : CharP F₂ p := hp ▸ ringChar.charP F₂
  have : CharP (RatFunc F₂) p :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p
  have : CharP K₂ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p
  have : CharP K₂' p := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  rw [← hp] at hQ₂
  have hcast₁ : ∀ f : ℕ, 0 < f → ((p ^ (2 * f) - 1 : ℕ) : K₁') ≠ 0 := fun f hf => by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp'.pos), Nat.cast_pow, CharP.cast_eq_zero K₁' p,
      zero_pow (by omega), zero_sub, Nat.cast_one]
    exact neg_ne_zero.mpr one_ne_zero
  have hcast₂ : ∀ f : ℕ, 0 < f → ((p ^ (2 * f) - 1 : ℕ) : K₂') ≠ 0 := fun f hf => by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp'.pos), Nat.cast_pow, CharP.cast_eq_zero K₂' p,
      zero_pow (by omega), zero_sub, Nat.cast_one]
    exact neg_ne_zero.mpr one_ne_zero
  have he' : IsHomeomorph ϕ.symm :=
    ϕ.toEquiv.symm.isHomeomorph_iff.mpr (ϕ.toEquiv.isHomeomorph_iff.mp he).symm
  have hBA : (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ := by
    rw [← hAB, Subgroup.map_map]
    convert Subgroup.map_id _
    ext g
    simp
  have hIBA : (B.inertiaSubgroupIn K₂).map ϕ.symm.toMonoidHom = A.inertiaSubgroupIn K₁ := by
    rw [← hIAB, Subgroup.map_map]
    convert Subgroup.map_id _
    ext g
    simp
  have d21 : f₂ ∣ f₁ := by
    have hm1 := hcast₁ f₂ hf₂
    have hm2 := hcast₂ f₂ hf₂
    have : NeZero (p ^ (2 * f₂) - 1 : ℕ) := ⟨fun h => hm1 (by rw [h, Nat.cast_zero])⟩
    have : NeZero ((p ^ (2 * f₂) - 1 : ℕ) : K₁') := ⟨hm1⟩
    have : NeZero ((p ^ (2 * f₂) - 1 : ℕ) : K₂') := ⟨hm2⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁' (p ^ (2 * f₂) - 1)
    obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' (p ^ (2 * f₂) - 1)
    obtain ⟨-, h₁, hh₁, hh₁ζ⟩ := hfr₁ hm1 hζ
    obtain ⟨i, hi⟩ := (hfr₂ hm2 hζ').1 (ϕ h₁)
      (by rw [← hAB]; exact Subgroup.mem_map_of_mem _ hh₁)
    have e₁ := pow_eq_of_decompositionSubgroup_map_eq F₁ F₂ ϕ he A B hA hB hAB hIAB hm1 hm2 hζ
      hζ' hh₁ hh₁ζ
    rw [hi, (hζ'.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ'.eq_orderOf, hQ₁, hQ₂,
      ← pow_mul] at e₁
    have := modEq_of_pow_modEq hp'.two_le (by omega : 2 ≤ 2 * f₂) e₁
    exact (this.dvd_iff (dvd_mul_left f₂ 2)).mp (dvd_mul_right f₂ i)
  have d12 : f₁ ∣ f₂ := by
    have hm1 := hcast₁ f₁ hf₁
    have hm2 := hcast₂ f₁ hf₁
    have : NeZero (p ^ (2 * f₁) - 1 : ℕ) := ⟨fun h => hm1 (by rw [h, Nat.cast_zero])⟩
    have : NeZero ((p ^ (2 * f₁) - 1 : ℕ) : K₁') := ⟨hm1⟩
    have : NeZero ((p ^ (2 * f₁) - 1 : ℕ) : K₂') := ⟨hm2⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁' (p ^ (2 * f₁) - 1)
    obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' (p ^ (2 * f₁) - 1)
    obtain ⟨-, h₂, hh₂, hh₂ζ⟩ := hfr₂ hm2 hζ'
    obtain ⟨i, hi⟩ := (hfr₁ hm1 hζ).1 (ϕ.symm h₂)
      (by rw [← hBA]; exact Subgroup.mem_map_of_mem _ hh₂)
    have e₂ := pow_eq_of_decompositionSubgroup_map_eq F₂ F₁ ϕ.symm he' B A hB hA hBA hIBA hm2
      hm1 hζ' hζ hh₂ hh₂ζ
    rw [hi, (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, hQ₁, hQ₂,
      ← pow_mul] at e₂
    have := modEq_of_pow_modEq hp'.two_le (by omega : 2 ≤ 2 * f₁) e₂
    exact (this.dvd_iff (dvd_mul_left f₁ 2)).mp (dvd_mul_right f₁ i)
  rw [hQ₁, hQ₂, Nat.dvd_antisymm d12 d21]

-- `ι` matches the tame characters at `A` and `B`.
private def TameAt (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (ι : K₁' → K₂') (A : ValuationSubring K₁')
    (B : ValuationSubring K₂') : Prop :=
  ∀ m : ℕ, (m : K₁') ≠ 0 → ∀ (π₁ : A.comap (algebraMap K₁ K₁')), Irreducible π₁ →
    ∀ (π₂ : B.comap (algebraMap K₂ K₂')), Irreducible π₂ → ∀ {ϖ₁ : K₁'} {ϖ₂ : K₂'},
    ϖ₁ ^ m = algebraMap K₁ K₁' π₁ → ϖ₂ ^ m = algebraMap K₂ K₂' π₂ →
    ∀ s ∈ A.inertiaSubgroupIn K₁, ι (s ϖ₁ / ϖ₁) = ϕ s ϖ₂ / ϖ₂

include F₁ F₂ in
omit [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂'] [FunctionField F₁ K₁]
  [FunctionField F₂ K₂] in
-- In equal characteristic, if `ϕ` maps the inertia group of `A` into that of `B`, it suffices to
-- match the tame characters, for each `m` invertible in `K₁'`, for one choice of uniformizers and
-- `m`-th roots.
private theorem tameAt_of_exists {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}
    {A : ValuationSubring K₁'} {B : ValuationSubring K₂'}
    (hmemI : ∀ s ∈ A.inertiaSubgroupIn K₁, ϕ s ∈ B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂)
    (h : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∃ (π₁ : A.comap (algebraMap K₁ K₁'))
      (π₂ : B.comap (algebraMap K₂ K₂')) (ϖ₁ : K₁') (ϖ₂ : K₂'), Irreducible π₁ ∧
      Irreducible π₂ ∧ ϖ₁ ^ m = algebraMap K₁ K₁' π₁ ∧ ϖ₂ ^ m = algebraMap K₂ K₂' π₂ ∧
      ∀ s ∈ A.inertiaSubgroupIn K₁, ι (s ϖ₁ / ϖ₁) = ϕ s ϖ₂ / ϖ₂) :
    TameAt ϕ ι A B := by
  intro m hm π₁ hπ₁ π₂ hπ₂ ϖ₁ ϖ₂ hϖ₁ hϖ₂ s hs
  obtain ⟨π₁', π₂', ϖ₁', ϖ₂', hπ₁', hπ₂', hϖ₁', hϖ₂', h'⟩ := h hm
  have hm2 := natCast_ne_zero_of_ringChar_eq (F₁ := F₁) (F₂ := F₂) (K₁ := K₁) (K₂ := K₂)
    (K₂' := K₂') hp hm
  rw [ratio_eq_of_irreducible F₁ A hm hπ₁' hπ₁ hϖ₁' hϖ₁ hs,
    ratio_eq_of_irreducible F₂ B hm2 hπ₂' hπ₂ hϖ₂' hϖ₂ (hmemI s hs)]
  exact h' s hs

include F₁ F₂ in
-- An identification of the roots of unity that matches the tame characters at one pair of matched
-- valuation subrings, for one choice of uniformizers and roots.
private theorem exists_rootIso_pinned (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂)
    (hχ : ∀ {m : ℕ}, (m : K₁') ≠ 0 → (m : K₂') ≠ 0 → ∀ {ζ : K₁'} {ζ' : K₂'},
      IsPrimitiveRoot ζ m → IsPrimitiveRoot ζ' m → ∀ (g : Gal(K₁'/K₁)) {k : ℕ},
        g ζ = ζ ^ k → ϕ g ζ' = ζ' ^ k) :
    ∃ ι : K₁' → K₂', IsRootIso ϕ ι ∧ ∃ (A₀ : ValuationSubring K₁') (B₀ : ValuationSubring K₂')
      (π₁ : A₀.comap (algebraMap K₁ K₁')) (π₂ : B₀.comap (algebraMap K₂ K₂')),
      A₀ ≠ ⊤ ∧ B₀ ≠ ⊤ ∧
      (A₀.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₀.decompositionSubgroup K₂ ∧
      Irreducible π₁ ∧ Irreducible π₂ ∧ ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∃ (ϖ₁ : K₁') (ϖ₂ : K₂'),
        ϖ₁ ^ m = algebraMap K₁ K₁' π₁ ∧ ϖ₂ ^ m = algebraMap K₂ K₂' π₂ ∧
        ∀ s ∈ A₀.inertiaSubgroupIn K₁, ι (s ϖ₁ / ϖ₁) = ϕ s ϖ₂ / ϖ₂ := by
  classical
  set p := ringChar F₁
  have : Fact p.Prime := ⟨CharP.char_is_prime F₁ p⟩
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : CharP F₂ p := hp ▸ ringChar.charP F₂
  have : CharP (RatFunc F₂) p :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p
  have : CharP K₂ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p
  have : CharP K₂' p := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have hm12 : ∀ m : ℕ, (m : K₁') ≠ 0 → (m : K₂') ≠ 0 := fun m hm h0 =>
    hm ((CharP.cast_eq_zero_iff K₁' p m).mpr ((CharP.cast_eq_zero_iff K₂' p m).mp h0))
  obtain ⟨A₀, hA₀⟩ := exists_valuationSubring_ne_top (K := K₁) (K' := K₁') F₁
  obtain ⟨B₀, hB₀, hAB₀⟩ := hD A₀ hA₀
  have hIAB₀ := hI A₀ B₀ hA₀ hB₀ hAB₀
  have hmemI : ∀ s ∈ A₀.inertiaSubgroupIn K₁, ϕ s ∈ B₀.inertiaSubgroupIn K₂ := fun s hs => by
    rw [← hIAB₀]
    exact Subgroup.mem_map_of_mem _ hs
  obtain ⟨π₁, hπ₁⟩ := exists_irreducible_comap (K := K₁) F₁ A₀ hA₀
  obtain ⟨π₂, hπ₂⟩ := exists_irreducible_comap (K := K₂) F₂ B₀ hB₀
  have hex₁ : ∀ m : ℕ, ∃ w : K₁', (m : K₁') ≠ 0 → w ^ m = algebraMap K₁ K₁' π₁ := fun m => by
    by_cases hm : (m : K₁') = 0
    · exact ⟨1, fun h => absurd hm h⟩
    · have : NeZero (m : K₁') := ⟨hm⟩
      obtain ⟨w, hw⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π₁) m
      exact ⟨w, fun _ => hw⟩
  have hex₂ : ∀ m : ℕ, ∃ w : K₂', (m : K₁') ≠ 0 → w ^ m = algebraMap K₂ K₂' π₂ := fun m => by
    by_cases hm : (m : K₁') = 0
    · exact ⟨1, fun h => absurd hm h⟩
    · have : NeZero (m : K₂') := ⟨hm12 m hm⟩
      obtain ⟨w, hw⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂) m
      exact ⟨w, fun _ => hw⟩
  choose ϖ₁ hϖ₁ using hex₁
  choose ϖ₂ hϖ₂ using hex₂
  -- the tame ratios at level `m` determine each other
  have hC : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ s ∈ A₀.inertiaSubgroupIn K₁,
      ∀ s' ∈ A₀.inertiaSubgroupIn K₁, (s (ϖ₁ m) / ϖ₁ m = s' (ϖ₁ m) / ϖ₁ m ↔
        ϕ s (ϖ₂ m) / ϖ₂ m = ϕ s' (ϖ₂ m) / ϖ₂ m) := by
    intro m hm s hs s' hs'
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (by simp)
    have : NeZero m := ⟨hm0⟩
    have : NeZero (m : K₁') := ⟨hm⟩
    have : NeZero (m : K₂') := ⟨hm12 m hm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁' m
    obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' m
    obtain ⟨c, hcu, hc⟩ := exists_tameRatio_map_eq_pow F₁ F₂ ϕ he A₀ B₀ hA₀ hB₀ hIAB₀ hm
      (hm12 m hm) π₁ hπ₁ π₂ hπ₂ (hϖ₁ m hm) (hϖ₂ m hm) hζ hζ'
    have h0 := ne_zero_of_irreducible hm hπ₁ (hϖ₁ m hm)
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (galois_ratio_pow_eq_one h0 (hϖ₁ m hm) s)
    obtain ⟨j', -, hj'⟩ := hζ.eq_pow_of_pow_eq_one (galois_ratio_pow_eq_one h0 (hϖ₁ m hm) s')
    rw [hc s hs j hj.symm, hc s' hs' j' hj'.symm, ← hj, ← hj',
      (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
      (hζ'.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ'.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ⟨fun h => by rw [h], fun h => hcu.mul_left_cancel h⟩
  -- the identification
  let ι : K₁' → K₂' := fun ζ =>
    if h : ∃ s ∈ A₀.inertiaSubgroupIn K₁, s (ϖ₁ (orderOf ζ)) / ϖ₁ (orderOf ζ) = ζ ∧
      ((orderOf ζ : ℕ) : K₁') ≠ 0 then ϕ h.choose (ϖ₂ (orderOf ζ)) / ϖ₂ (orderOf ζ) else 1
  have hpin : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ s ∈ A₀.inertiaSubgroupIn K₁,
      ι (s (ϖ₁ m) / ϖ₁ m) = ϕ s (ϖ₂ m) / ϖ₂ m := by
    intro m hm s hs
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (by simp)
    set ζ := s (ϖ₁ m) / ϖ₁ m with hζdef
    have hζm : ζ ^ m = 1 :=
      galois_ratio_pow_eq_one (ne_zero_of_irreducible hm hπ₁ (hϖ₁ m hm)) (hϖ₁ m hm) s
    set n := orderOf ζ with hn_def
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hζm
    have hn : (n : K₁') ≠ 0 := fun h0 => hm (by rw [hk, Nat.cast_mul, h0, zero_mul])
    have hnk : ((n * k : ℕ) : K₁') ≠ 0 := by rwa [← hk]
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (by rw [h0, Nat.cast_zero])
    obtain ⟨s₀, hs₀, hs₀ζ⟩ := exists_ratio_eq F₁ A₀ hA₀ hn hπ₁ (hϖ₁ n hn) (pow_orderOf_eq_one ζ)
    have hcond : ∃ s ∈ A₀.inertiaSubgroupIn K₁, s (ϖ₁ (orderOf ζ)) / ϖ₁ (orderOf ζ) = ζ ∧
        ((orderOf ζ : ℕ) : K₁') ≠ 0 := ⟨s₀, hs₀, hs₀ζ, hn⟩
    have hι : ι ζ = ϕ hcond.choose (ϖ₂ n) / ϖ₂ n := dite_eq_left hcond
    obtain ⟨hs'', hs''ζ, -⟩ := hcond.choose_spec
    -- a root `ζ₁` of order dividing `m` with `ζ₁ ^ k = ζ`
    have : NeZero (m : K₁') := ⟨hm⟩
    have : NeZero m := ⟨hm0⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁' m
    obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one hζm
    have hkj : k ∣ j := by
      have h1 : ω ^ (j * n) = 1 := by rw [pow_mul, hj, pow_orderOf_eq_one]
      rw [hω.pow_eq_one_iff_dvd, hk, mul_comm j n] at h1
      exact Nat.dvd_of_mul_dvd_mul_left hn0 h1
    obtain ⟨j₁, rfl⟩ := hkj
    obtain ⟨s₁, hs₁, hs₁ζ⟩ := exists_ratio_eq F₁ A₀ hA₀ hm hπ₁ (hϖ₁ m hm)
      (show (ω ^ j₁) ^ m = 1 by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
    have hlev₁ : ∀ x ∈ A₀.inertiaSubgroupIn K₁,
        x (ϖ₁ n) / ϖ₁ n = (x (ϖ₁ m) / ϖ₁ m) ^ k := fun x hx =>
      ratio_pow_level F₁ A₀ hn hπ₁ (by rw [← hk]; exact hϖ₁ m hm) (hϖ₁ n hn) hx
    have hlev₂ : ∀ x ∈ A₀.inertiaSubgroupIn K₁,
        ϕ x (ϖ₂ n) / ϖ₂ n = (ϕ x (ϖ₂ m) / ϖ₂ m) ^ k := fun x hx =>
      ratio_pow_level F₂ B₀ (hm12 n hn) hπ₂ (by rw [← hk]; exact hϖ₂ m hm)
        (hϖ₂ n hn) (hmemI x hx)
    have e1 : s₁ (ϖ₁ n) / ϖ₁ n = hcond.choose (ϖ₁ n) / ϖ₁ n := by
      rw [hlev₁ s₁ hs₁, hs₁ζ, hs''ζ, ← pow_mul, mul_comm, hj]
    have e2 := (hC hn s₁ hs₁ _ hs'').mp e1
    have e3 : (s₁ ^ k) (ϖ₁ m) / ϖ₁ m = s (ϖ₁ m) / ϖ₁ m := by
      rw [inertia_ratio_pow F₁ A₀ hm hπ₁ (hϖ₁ m hm) hs₁, hs₁ζ, ← pow_mul, mul_comm, hj]
    have e4 := (hC hm _ (pow_mem hs₁ k) s hs).mp e3
    rw [hι, ← e2, hlev₂ s₁ hs₁, ← e4, map_pow,
      inertia_ratio_pow F₂ B₀ (hm12 m hm) hπ₂ (hϖ₂ m hm) (hmemI s₁ hs₁)]
  -- every root of unity of invertible order is a tame ratio
  have hsurj : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ : K₁'}, ζ ^ m = 1 →
      ∃ s ∈ A₀.inertiaSubgroupIn K₁, s (ϖ₁ m) / ϖ₁ m = ζ := fun hm _ hζ =>
    exists_ratio_eq F₁ A₀ hA₀ hm hπ₁ (hϖ₁ _ hm) hζ
  have hmul : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ ζ' : K₁'}, ζ ^ m = 1 → ζ' ^ m = 1 →
      ι (ζ * ζ') = ι ζ * ι ζ' := by
    intro m hm ζ ζ' hζ hζ'
    obtain ⟨s, hs, rfl⟩ := hsurj hm hζ
    obtain ⟨s', hs', rfl⟩ := hsurj hm hζ'
    rw [← inertia_ratio_mul F₁ A₀ hm hπ₁ (hϖ₁ _ hm) hs hs', hpin hm _ (mul_mem hs hs'),
      hpin hm s hs, hpin hm s' hs', map_mul,
      inertia_ratio_mul F₂ B₀ (hm12 _ hm) hπ₂ (hϖ₂ _ hm) (hmemI s hs) (hmemI s' hs')]
  have hpow : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ : K₁'}, ζ ^ m = 1 → ι ζ ^ m = 1 := by
    intro m hm ζ hζ
    obtain ⟨s, hs, rfl⟩ := hsurj hm hζ
    rw [hpin hm s hs]
    exact galois_ratio_pow_eq_one (ne_zero_of_irreducible (hm12 _ hm) hπ₂ (hϖ₂ _ hm))
      (hϖ₂ _ hm) _
  refine ⟨ι, ⟨fun hm _ hζ => hpow hm hζ, fun hm _ _ hζ hζ' => hmul hm hζ hζ',
    fun {m} hm {ζ ζ'} hζ hζ' h => ?_, fun {m} hm {ξ} hξ => ?_, fun {m} hm {ζ} hζ g => ?_⟩,
    A₀, B₀, π₁, π₂, hA₀, hB₀, hAB₀, hπ₁, hπ₂, fun {m} hm => ⟨ϖ₁ m, ϖ₂ m, hϖ₁ m hm, hϖ₂ m hm,
      fun s hs => hpin hm s hs⟩⟩
  · -- injective
    obtain ⟨s, hs, rfl⟩ := hsurj hm hζ
    obtain ⟨s', hs', rfl⟩ := hsurj hm hζ'
    rw [hpin hm s hs, hpin hm s' hs'] at h
    exact (hC hm s hs s' hs').mpr h
  · -- surjective
    obtain ⟨s₂, hs₂, hs₂ξ⟩ := exists_ratio_eq F₂ B₀ hB₀ (hm12 _ hm) hπ₂ (hϖ₂ _ hm) hξ
    rw [← hIAB₀] at hs₂
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp hs₂
    refine ⟨s (ϖ₁ m) / ϖ₁ m, galois_ratio_pow_eq_one (ne_zero_of_irreducible hm hπ₁ (hϖ₁ _ hm))
      (hϖ₁ _ hm) s, ?_⟩
    rw [hpin hm s hs]
    exact hs₂ξ
  · -- equivariance
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (by simp)
    have : NeZero m := ⟨hm0⟩
    have : NeZero (m : K₁') := ⟨hm⟩
    have : NeZero (m : K₂') := ⟨hm12 m hm⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁' m
    obtain ⟨ω', hω'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' m
    obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one
      (show (g ω) ^ m = 1 by rw [← map_pow, hω.pow_eq_one, map_one])
    have hgζ : g ζ = ζ ^ k := by
      obtain ⟨j, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hζ
      rw [map_pow, ← hk, ← pow_mul, ← pow_mul, mul_comm]
    have hι1 : ι 1 = 1 := by
      have h := hpin hm 1 (one_mem _)
      rwa [AlgEquiv.one_apply, div_self (ne_zero_of_irreducible hm hπ₁ (hϖ₁ _ hm)), map_one,
        AlgEquiv.one_apply, div_self (ne_zero_of_irreducible (hm12 _ hm) hπ₂ (hϖ₂ _ hm))] at h
    have hιpow : ∀ n : ℕ, ι (ζ ^ n) = ι ζ ^ n := by
      intro n
      induction n with
      | zero => simpa using hι1
      | succ n ih =>
        rw [pow_succ, hmul hm (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) hζ, ih,
          pow_succ]
    rw [hgζ, hιpow k]
    obtain ⟨j', -, hj'⟩ := hω'.eq_pow_of_pow_eq_one (hpow hm hζ)
    rw [← hj', map_pow, hχ hm (hm12 m hm) hω hω' g hk.symm, ← pow_mul, ← pow_mul, mul_comm]

include F₁ F₂ in
-- If `ι` matches the tame characters at `A₀` and `B₀`, it matches them at every matched pair `A`,
-- `B` with `A ∩ K₁ = A₀ ∩ K₁`.
private theorem tameAt_of_comap_eq {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}
    (hι : IsRootIso ϕ ι) (hp : ringChar F₁ = ringChar F₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    {A₀ A : ValuationSubring K₁'} {B₀ B : ValuationSubring K₂'} (hA₀ : A₀ ≠ ⊤) (hB₀ : B₀ ≠ ⊤)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hAB₀ : (A₀.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₀.decompositionSubgroup K₂)
    (hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (h₀ : TameAt ϕ ι A₀ B₀)
    (hc : A₀.comap (algebraMap K₁ K₁') = A.comap (algebraMap K₁ K₁')) : TameAt ϕ ι A B := by
  classical
  have : IsGalois K₁ K₁' := IsSepClosure.isGalois
  have : IsGalois K₂ K₂' := IsSepClosure.isGalois
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  obtain ⟨u, -, hu, hBu⟩ := exists_smul_eq_of_agree (F₁ := F₁) (F₂ := F₂) ϕ (U := ⊤)
    (by rw [Subgroup.coe_top]; exact isOpen_univ) hA₀ hB₀ hB hAB₀ hAB fun x hx => by
      obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
        fun g => hx g (Subgroup.mem_top g)
      exact SetLike.ext_iff.mp hc x₀
  have hcB : B₀.comap (algebraMap K₂ K₂') = B.comap (algebraMap K₂ K₂') := by
    ext y₀
    rw [hBu, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change _ ↔ (ϕ u)⁻¹ (algebraMap K₂ K₂' y₀) ∈ B₀
    rw [AlgEquiv.commutes]
  have hmemI : ∀ s ∈ A.inertiaSubgroupIn K₁, ϕ s ∈ B.inertiaSubgroupIn K₂ := fun s hs => by
    rw [← hI A B hA hB hAB]
    exact Subgroup.mem_map_of_mem _ hs
  refine tameAt_of_exists (F₁ := F₁) (F₂ := F₂) hmemI hp fun {m} hm => ?_
  have hm2 := natCast_ne_zero_of_ringChar_eq (F₁ := F₁) (F₂ := F₂) (K₁ := K₁) (K₂ := K₂)
    (K₂' := K₂') hp hm
  have : NeZero (m : K₁') := ⟨hm⟩
  have : NeZero (m : K₂') := ⟨hm2⟩
  obtain ⟨π₁, hπ₁⟩ := exists_irreducible_comap (K := K₁) F₁ A₀ hA₀
  obtain ⟨π₂, hπ₂⟩ := exists_irreducible_comap (K := K₂) F₂ B₀ hB₀
  obtain ⟨ϖ₁, hϖ₁⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π₁) m
  obtain ⟨ϖ₂, hϖ₂⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂) m
  refine ⟨⟨π₁, hc ▸ π₁.2⟩, ⟨π₂, hcB ▸ π₂.2⟩, u ϖ₁, ϕ u ϖ₂, irreducible_of_eq hc hπ₁,
    irreducible_of_eq hcB hπ₂, by rw [← map_pow, hϖ₁, AlgEquiv.commutes],
    by rw [← map_pow, hϖ₂, AlgEquiv.commutes], fun s hs => ?_⟩
  rw [← hu] at hs
  have hs₀ := conj_mem_inertiaSubgroupIn_of_smul F₁ A₀ hA₀ u hs
  have hϖ₁0 := ne_zero_of_irreducible hm hπ₁ hϖ₁
  have e1 : s (u ϖ₁) / u ϖ₁ = u ((u⁻¹ * s * u) ϖ₁ / ϖ₁) := by
    rw [map_div₀, ← AlgEquiv.mul_apply u, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      AlgEquiv.mul_apply]
  rw [e1, hι.map_smul hm (galois_ratio_pow_eq_one hϖ₁0 hϖ₁ _),
    h₀ m hm π₁ hπ₁ π₂ hπ₂ hϖ₁ hϖ₂ _ hs₀, map_div₀, ← AlgEquiv.mul_apply, ← map_mul, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel, one_mul, map_mul, AlgEquiv.mul_apply]

include F₁ F₂ in
-- If `ι` matches the tame characters at every matched pair over the place of `A₀`, it matches them
-- at every matched pair `A`, `B` with `A` over another place.
private theorem tameAt_of_ne {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} (he : IsHomeomorph ϕ)
    (hD' : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    {A₀ : ValuationSubring K₁'} {B₀ : ValuationSubring K₂'} (hA₀ : A₀ ≠ ⊤) (hB₀ : B₀ ≠ ⊤)
    (hAB₀ : (A₀.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₀.decompositionSubgroup K₂)
    (h₀ : ∀ (A' : ValuationSubring K₁') (B' : ValuationSubring K₂'), A' ≠ ⊤ → B' ≠ ⊤ →
      (A'.decompositionSubgroup K₁).map ϕ.toMonoidHom = B'.decompositionSubgroup K₂ →
      A₀.comap (algebraMap K₁ K₁') = A'.comap (algebraMap K₁ K₁') → TameAt ϕ ι A' B')
    {A : ValuationSubring K₁'} {B : ValuationSubring K₂'} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hc : A₀.comap (algebraMap K₁ K₁') ≠ A.comap (algebraMap K₁ K₁')) : TameAt ϕ ι A B := by
  classical
  set p := ringChar F₁
  have hp' : p.Prime := CharP.char_is_prime F₁ p
  have : Fact p.Prime := ⟨hp'⟩
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : CharP F₂ p := hp ▸ ringChar.charP F₂
  have : CharP (RatFunc F₂) p :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p
  have : CharP K₂ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p
  have : CharP K₂' p := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have : IsGalois K₁ K₁' := IsSepClosure.isGalois
  have : IsGalois K₂ K₂' := IsSepClosure.isGalois
  have hm12 : ∀ m : ℕ, (m : K₁') ≠ 0 → (m : K₂') ≠ 0 := fun m hm =>
    natCast_ne_zero_of_ringChar_eq (F₁ := F₁) (F₂ := F₂) (K₁ := K₁) (K₂ := K₂) hp hm
  let : Algebra F₁ K₁ := ((algebraMap (RatFunc F₁) K₁).comp (algebraMap F₁ (RatFunc F₁))).toAlgebra
  have : IsScalarTower F₁ (RatFunc F₁) K₁ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F₁) (M := K₁)
  have := essFiniteType_of_functionField F₁ K₁
  let : Algebra F₂ K₂ := ((algebraMap (RatFunc F₂) K₂).comp (algebraMap F₂ (RatFunc F₂))).toAlgebra
  have : IsScalarTower F₂ (RatFunc F₂) K₂ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F₂) (M := K₂)
  have := essFiniteType_of_functionField F₂ K₂
  have hmemI : ∀ (A' : ValuationSubring K₁') (B' : ValuationSubring K₂'), A' ≠ ⊤ → B' ≠ ⊤ →
      (A'.decompositionSubgroup K₁).map ϕ.toMonoidHom = B'.decompositionSubgroup K₂ →
      ∀ s ∈ A'.inertiaSubgroupIn K₁, ϕ s ∈ B'.inertiaSubgroupIn K₂ :=
    fun A' B' hA' hB' hAB' s hs => by
      rw [← hI A' B' hA' hB' hAB']
      exact Subgroup.mem_map_of_mem _ hs
  have htop : IsOpen ((⊤ : Subgroup Gal(K₁'/K₁)) : Set Gal(K₁'/K₁)) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  -- corresponding places over the same place of `K₁` lie over the same place of `K₂`
  have hcomap : ∀ (A₁ A₂ : ValuationSubring K₁') (B₁ B₂ : ValuationSubring K₂'), A₁ ≠ ⊤ →
      B₁ ≠ ⊤ → B₂ ≠ ⊤ →
      (A₁.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₁.decompositionSubgroup K₂ →
      (A₂.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₂.decompositionSubgroup K₂ →
      A₁.comap (algebraMap K₁ K₁') = A₂.comap (algebraMap K₁ K₁') →
      B₁.comap (algebraMap K₂ K₂') = B₂.comap (algebraMap K₂ K₂') := by
    intro A₁ A₂ B₁ B₂ hA₁ hB₁ hB₂ h₁ h₂ he₁
    have := agree_of_agree (F₁ := F₁) (F₂ := F₂) ϕ htop hA₁ hB₁ hB₂ h₁ h₂ fun z hz => by
      obtain ⟨z₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
        fun g => hz g (Subgroup.mem_top g)
      exact SetLike.ext_iff.mp he₁ z₀
    ext y₀
    exact this _ fun g _ => g.commutes y₀
  set P := placeOfValuationSubring (F := F₁) (A.comap (algebraMap K₁ K₁'))
    (comap_ne_top_of_ne_top A hA) with hPdef
  set P₀ := placeOfValuationSubring (F := F₁) (A₀.comap (algebraMap K₁ K₁'))
    (comap_ne_top_of_ne_top A₀ hA₀) with hP₀def
  have hPP₀ : P ≠ P₀ := fun h => hc (congrArg Place.toValuationSubring h).symm
  set Q := placeOfValuationSubring (F := F₂) (B.comap (algebraMap K₂ K₂'))
    (comap_ne_top_of_ne_top B hB) with hQdef
  set Q₀ := placeOfValuationSubring (F := F₂) (B₀.comap (algebraMap K₂ K₂'))
    (comap_ne_top_of_ne_top B₀ hB₀) with hQ₀def
  have hBA₀ : (B₀.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom =
      A₀.decompositionSubgroup K₁ := by
    rw [← hAB₀, Subgroup.map_map]
    convert Subgroup.map_id _
    ext g
    simp
  have hBA : (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ := by
    rw [← hAB, Subgroup.map_map]
    convert Subgroup.map_id _
    ext g
    simp
  have hQQ₀ : Q ≠ Q₀ := by
    intro hq
    have hq' : B.comap (algebraMap K₂ K₂') = B₀.comap (algebraMap K₂ K₂') :=
      congrArg Place.toValuationSubring hq
    have htop₂ : IsOpen ((⊤ : Subgroup Gal(K₂'/K₂)) : Set Gal(K₂'/K₂)) := by
      rw [Subgroup.coe_top]
      exact isOpen_univ
    have := agree_of_agree (F₁ := F₂) (F₂ := F₁) ϕ.symm htop₂ hB hA hA₀ hBA hBA₀ fun z hz => by
      obtain ⟨z₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
        fun g => hz g (Subgroup.mem_top g)
      exact SetLike.ext_iff.mp hq' z₀
    apply hc
    ext x₀
    exact (this _ fun g _ => g.commutes x₀).symm
  -- the element `x` with divisor a multiple of `deg P₀ • P - deg P • P₀`
  obtain ⟨h, hh, hdiv⟩ := Divisor.exists_nsmul_isPrincipal F₁ K₁
  obtain ⟨x, hx0, hx⟩ := hdiv (Finsupp.single P (P₀.deg : ℤ) - Finsupp.single P₀ (P.deg : ℤ))
    (by rw [map_sub, Divisor.degree_single, Divisor.degree_single]; ring)
  have hordx : ∀ v : Place F₁ K₁, v.ord x =
      h * ((Finsupp.single P (P₀.deg : ℤ) - Finsupp.single P₀ (P.deg : ℤ)) v) := fun v => by
    rw [← hx v, Finsupp.smul_apply, nsmul_eq_mul]
  have hxP : P.ord x = h * P₀.deg := by
    rw [hordx, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hPP₀,
      sub_zero]
  have hxP₀ : P₀.ord x = -(h * P.deg) := by
    rw [hordx, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hPP₀.symm,
      zero_sub, mul_neg]
  have hxv : ∀ v : Place F₁ K₁, v ≠ P → v ≠ P₀ → v.ord x = 0 := fun v h1 h2 => by
    rw [hordx, Finsupp.sub_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
      sub_zero, mul_zero]
  have hx0' : algebraMap K₁ K₁' x ≠ 0 := (map_ne_zero _).mpr hx0
  -- sizes of the base fields
  have : Fintype F₁ := Fintype.ofFinite F₁
  have : Fintype F₂ := Fintype.ofFinite F₂
  have : CharP F₁ p := ringChar.charP F₁
  obtain ⟨a₁, -, ha₁⟩ := FiniteField.card F₁ p
  obtain ⟨a₂, -, ha₂⟩ := FiniteField.card F₂ p
  have hres : ∀ (A' : ValuationSubring K₁') (B' : ValuationSubring K₂') (hA' : A' ≠ ⊤)
      (hB' : B' ≠ ⊤), (A'.decompositionSubgroup K₁).map ϕ.toMonoidHom =
        B'.decompositionSubgroup K₂ →
      (a₁ * (placeOfValuationSubring (F := F₁) (A'.comap (algebraMap K₁ K₁'))
        (comap_ne_top_of_ne_top A' hA')).deg : ℤ) =
      a₂ * (placeOfValuationSubring (F := F₂) (B'.comap (algebraMap K₂ K₂'))
        (comap_ne_top_of_ne_top B' hB')).deg := by
    intro A' B' hA' hB' hAB'
    have hcard := card_residueField_eq (F₁ := F₁) (F₂ := F₂) he hp hA' hB' hAB'
      (hI A' B' hA' hB' hAB')
    set v := placeOfValuationSubring (F := F₁) (A'.comap (algebraMap K₁ K₁'))
      (comap_ne_top_of_ne_top A' hA')
    set w := placeOfValuationSubring (F := F₂) (B'.comap (algebraMap K₂ K₂'))
      (comap_ne_top_of_ne_top B' hB')
    have : Module.Finite F₁ v.ResidueField := IsCurveOver.finiteResidueField v
    have : Module.Finite F₂ w.ResidueField := IsCurveOver.finiteResidueField w
    have e1 : Nat.card v.ResidueField = p ^ (a₁ * v.deg) := by
      rw [Module.natCard_eq_pow_finrank (K := F₁), Nat.card_eq_fintype_card, ha₁, ← pow_mul]
      rfl
    have e2 : Nat.card w.ResidueField = p ^ (a₂ * w.deg) := by
      rw [Module.natCard_eq_pow_finrank (K := F₂), Nat.card_eq_fintype_card, ha₂, ← pow_mul]
      rfl
    have e3 : p ^ (a₁ * v.deg) = p ^ (a₂ * w.deg) := by
      rw [← e1, ← e2]
      exact hcard
    exact_mod_cast Nat.pow_right_injective hp'.two_le e3
  have hres₁ := hres A B hA hB hAB
  have hres₀ := hres A₀ B₀ hA₀ hB₀ hAB₀
  have hdegpos : ∀ v : Place F₁ K₁, 0 < v.deg := fun v => by
    have := IsCurveOver.finiteResidueField v
    exact Module.finrank_pos
  set N' : ℕ := h * P₀.deg * ((a₁ : ℕ) * P.deg) with hN'
  have key : ∀ n : ℕ, (n : K₁') ≠ 0 → ∀ (π₁ : A.comap (algebraMap K₁ K₁')), Irreducible π₁ →
      ∀ (π₂ : B.comap (algebraMap K₂ K₂')), Irreducible π₂ → ∀ {ϖ₁ : K₁'} {ϖ₂ : K₂'},
      ϖ₁ ^ n = algebraMap K₁ K₁' π₁ → ϖ₂ ^ n = algebraMap K₂ K₂' π₂ →
      ∀ s ∈ A.inertiaSubgroupIn K₁, ι (s ϖ₁ / ϖ₁) ^ N' = (ϕ s ϖ₂ / ϖ₂) ^ N' := by
    intro n hn π₁ hπ₁ π₂ hπ₂ ϖ₁ ϖ₂ hϖ₁ hϖ₂ s hs
    have hn2 := hm12 n hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn (by simp)
    have : NeZero n := ⟨hn0⟩
    have : NeZero (n : K₁') := ⟨hn⟩
    have : NeZero (n : K₂') := ⟨hn2⟩
    obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' x) n
    obtain ⟨β, hβ0, hβfix, hβ⟩ := exists_partner_of_pow he hι htop hx0'
      (fun g _ => g.commutes x) hn hα (Algebra.IsSeparable.isSeparable K₁ α).isIntegral
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (β ^ n)).mpr fun g => by
      have := hβfix (ϕ (ϕ.symm g)) (Subgroup.mem_map_of_mem _ (Subgroup.mem_top _))
      simpa using this
    have hy0' : algebraMap K₂ K₂' y ≠ 0 := by
      rw [hy]
      exact pow_ne_zero _ hβ0
    have hy0 : y ≠ 0 := fun h0 => hy0' (by rw [h0, map_zero])
    -- the reading of `x` and `y` at every pair of places
    have hread : ∀ (A' : ValuationSubring K₁') (B' : ValuationSubring K₂') (hA' : A' ≠ ⊤)
        (hB' : B' ≠ ⊤),
        (A'.decompositionSubgroup K₁).map ϕ.toMonoidHom = B'.decompositionSubgroup K₂ →
        ∀ (π' : A'.comap (algebraMap K₁ K₁')), Irreducible π' →
        ∀ (π₂' : B'.comap (algebraMap K₂ K₂')), Irreducible π₂' → ∀ {ϖ' : K₁'} {ϖ₂' : K₂'},
        ϖ' ^ n = algebraMap K₁ K₁' π' → ϖ₂' ^ n = algebraMap K₂ K₂' π₂' →
        ∀ s' ∈ A'.inertiaSubgroupIn K₁,
        ι (s' ϖ' / ϖ') ^ (placeOfValuationSubring (F := F₁) (A'.comap (algebraMap K₁ K₁'))
          (comap_ne_top_of_ne_top A' hA')).ord x =
        (ϕ s' ϖ₂' / ϖ₂') ^ (placeOfValuationSubring (F := F₂) (B'.comap (algebraMap K₂ K₂'))
          (comap_ne_top_of_ne_top B' hB')).ord y := by
      intro A' B' hA' hB' hAB' π' hπ' π₂' hπ₂' ϖ' ϖ₂' hϖ' hϖ₂' s' hs'
      have r1 := ratio_pow_eq_zpow F₁ A' hn hπ' hϖ' hx0' hα
        (valuation_eq_zpow_ord A' (placeOfValuationSubring (F := F₁) (A'.comap (algebraMap K₁ K₁'))
          (comap_ne_top_of_ne_top A' hA')) rfl hπ' hx0) hs' (s'.commutes x)
      have r2 := ratio_pow_eq_zpow F₂ B' hn2 hπ₂' hϖ₂' hy0' hy.symm
        (valuation_eq_zpow_ord B' (placeOfValuationSubring (F := F₂) (B'.comap (algebraMap K₂ K₂'))
          (comap_ne_top_of_ne_top B' hB')) rfl hπ₂' hy0) (hmemI A' B' hA' hB' hAB' s' hs')
        ((ϕ s').commutes y)
      have r2' : ϕ s' β / β = (ϕ s' ϖ₂' / ϖ₂') ^ (placeOfValuationSubring (F := F₂)
          (B'.comap (algebraMap K₂ K₂')) (comap_ne_top_of_ne_top B' hB')).ord y := by
        rw [← r2, pow_one]
      rw [← hι.map_zpow hn (galois_ratio_pow_eq_one (ne_zero_of_irreducible hn hπ' hϖ') hϖ' s'),
        ← r1, pow_one, hβ s' (Subgroup.mem_top _), r2']
    -- primitive roots realised as tame ratios on the second side
    have hprim : ∀ (A' : ValuationSubring K₁') (B' : ValuationSubring K₂'), A' ≠ ⊤ → B' ≠ ⊤ →
        (A'.decompositionSubgroup K₁).map ϕ.toMonoidHom = B'.decompositionSubgroup K₂ →
        ∀ (π₂' : B'.comap (algebraMap K₂ K₂')), Irreducible π₂' → ∀ {ϖ₂' : K₂'},
        ϖ₂' ^ n = algebraMap K₂ K₂' π₂' → ∀ {ζ' : K₂'}, IsPrimitiveRoot ζ' n →
        ∃ s' ∈ A'.inertiaSubgroupIn K₁, ϕ s' ϖ₂' / ϖ₂' = ζ' := by
      intro A' B' hA' hB' hAB' π₂' hπ₂' ϖ₂' hϖ₂' ζ' hζ'
      obtain ⟨s₂, hs₂, hs₂ζ⟩ := exists_ratio_eq F₂ B' hB' hn2 hπ₂' hϖ₂' hζ'.pow_eq_one
      rw [← hI A' B' hA' hB' hAB'] at hs₂
      obtain ⟨s', hs', rfl⟩ := Subgroup.mem_map.mp hs₂
      exact ⟨s', hs', hs₂ζ⟩
    obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' n
    have hζ'0 : ζ' ≠ 0 := hζ'.ne_zero hn0
    -- places of `K₂` away from `Q` and `Q₀`
    have hdivn : ∀ v : Place F₂ K₂, v ≠ Q → v ≠ Q₀ → (n : ℤ) ∣ v.ord y := by
      intro v hvQ hvQ₀
      obtain ⟨B', hB'⟩ := v.toValuationSubring.exists_comap_eq (algebraMap K₂ K₂')
      have hB'0 : B' ≠ ⊤ := ne_top_of_comap_eq v hB'
      obtain ⟨A', hA', hAB'⟩ := hD' B' hB'0
      have hv' : placeOfValuationSubring (F := F₂) (B'.comap (algebraMap K₂ K₂'))
          (comap_ne_top_of_ne_top B' hB'0) = v := Place.ext hB'
      have h1 : placeOfValuationSubring (F := F₁) (A'.comap (algebraMap K₁ K₁'))
          (comap_ne_top_of_ne_top A' hA') ≠ P := fun hq => hvQ (by
        rw [← hv']
        exact Place.ext (hcomap A' A B' B hA' hB'0 hB hAB' hAB
          (congrArg Place.toValuationSubring hq)))
      have h2 : placeOfValuationSubring (F := F₁) (A'.comap (algebraMap K₁ K₁'))
          (comap_ne_top_of_ne_top A' hA') ≠ P₀ := fun hq => hvQ₀ (by
        rw [← hv']
        exact Place.ext (hcomap A' A₀ B' B₀ hA' hB'0 hB₀ hAB' hAB₀
          (congrArg Place.toValuationSubring hq)))
      have hk := hxv _ h1 h2
      obtain ⟨π', hπ'⟩ := exists_irreducible_comap (K := K₁) F₁ A' hA'
      obtain ⟨π₂', hπ₂'⟩ := exists_irreducible_comap (K := K₂) F₂ B' hB'0
      obtain ⟨ϖ', hϖ'⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π') n
      obtain ⟨ϖ₂', hϖ₂'⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂') n
      obtain ⟨s', hs', hs'ζ⟩ := hprim A' B' hA' hB'0 hAB' π₂' hπ₂' hϖ₂' hζ'
      have r := hread A' B' hA' hB'0 hAB' π' hπ' π₂' hπ₂' hϖ' hϖ₂' s' hs'
      rw [hk, zpow_zero, hv', hs'ζ] at r
      exact (hζ'.zpow_eq_one_iff_dvd _).mp r.symm
    -- the pinned place
    have hdiv₀ : (n : ℤ) ∣ Q₀.ord y - P₀.ord x := by
      obtain ⟨π', hπ'⟩ := exists_irreducible_comap (K := K₁) F₁ A₀ hA₀
      obtain ⟨π₂', hπ₂'⟩ := exists_irreducible_comap (K := K₂) F₂ B₀ hB₀
      obtain ⟨ϖ', hϖ'⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π') n
      obtain ⟨ϖ₂', hϖ₂'⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂') n
      obtain ⟨s', hs', hs'ζ⟩ := hprim A₀ B₀ hA₀ hB₀ hAB₀ π₂' hπ₂' hϖ₂' hζ'
      have r := hread A₀ B₀ hA₀ hB₀ hAB₀ π' hπ' π₂' hπ₂' hϖ' hϖ₂' s' hs'
      have t := h₀ A₀ B₀ hA₀ hB₀ hAB₀ rfl n hn π' hπ' π₂' hπ₂' hϖ' hϖ₂' s' hs'
      rw [t, hs'ζ] at r
      have h1 : ζ' ^ (Q₀.ord y - P₀.ord x) = 1 := by
        rw [zpow_sub₀ hζ'0, ← r, div_self (zpow_ne_zero _ hζ'0)]
      exact (hζ'.zpow_eq_one_iff_dvd _).mp h1
    -- the degree of the divisor of `y`
    have hR : ∀ v, (n : ℤ) ∣ (divOf F₂ y - Finsupp.single Q (Q.ord y) -
        Finsupp.single Q₀ (Q₀.ord y)) v := fun v => by
      rw [Finsupp.sub_apply, Finsupp.sub_apply, divOf_apply]
      by_cases hvQ : v = Q
      · rw [hvQ, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hQQ₀, sub_self, sub_zero]
        exact dvd_zero _
      · by_cases hvQ₀ : v = Q₀
        · rw [hvQ₀, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hQQ₀.symm, sub_zero, sub_self]
          exact dvd_zero _
        · rw [Finsupp.single_eq_of_ne hvQ, Finsupp.single_eq_of_ne hvQ₀, sub_zero, sub_zero]
          exact hdivn v hvQ hvQ₀
    have hdeg := degree_divOf F₂ y
    have hsplit : divOf F₂ y = (divOf F₂ y - Finsupp.single Q (Q.ord y) -
        Finsupp.single Q₀ (Q₀.ord y)) + Finsupp.single Q (Q.ord y) +
        Finsupp.single Q₀ (Q₀.ord y) := by abel
    rw [hsplit, map_add, map_add, Divisor.degree_single, Divisor.degree_single] at hdeg
    have hdvd1 : (n : ℤ) ∣ Q.ord y * Q.deg + Q₀.ord y * Q₀.deg := by
      have := (dvd_degree _ hR).neg_right
      have e : Q.ord y * Q.deg + Q₀.ord y * Q₀.deg = -Divisor.degree (divOf F₂ y -
          Finsupp.single Q (Q.ord y) - Finsupp.single Q₀ (Q₀.ord y)) := by linarith
      rw [e]
      exact this
    have hdvd2 : (n : ℤ) ∣ ((a₁ : ℤ) * P.deg) * (Q.ord y - h * P₀.deg) := by
      have e : ((a₁ : ℤ) * P.deg) * (Q.ord y - h * P₀.deg) =
          a₂ * (Q.ord y * Q.deg + Q₀.ord y * Q₀.deg) -
            ((a₁ : ℤ) * P₀.deg) * (Q₀.ord y - P₀.ord x) := by
        rw [hxP₀]
        linear_combination (Q.ord y) * hres₁ + (Q₀.ord y) * hres₀
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hdiv₀ _)
    -- conclusion
    have ht₂ : (ϕ s ϖ₂ / ϖ₂) ^ n = 1 :=
      galois_ratio_pow_eq_one (ne_zero_of_irreducible hn2 hπ₂ hϖ₂) hϖ₂ _
    have ht₂0 : ϕ s ϖ₂ / ϖ₂ ≠ 0 :=
      ne_zero_pow (fun he => hn2 (by rw [he, Nat.cast_zero])) (ht₂.trans_ne one_ne_zero)
    have rP := hread A B hA hB hAB π₁ hπ₁ π₂ hπ₂ hϖ₁ hϖ₂ s hs
    rw [hxP] at rP
    obtain ⟨c, hc⟩ := hdvd2
    have hgoal : ι (s ϖ₁ / ϖ₁) ^ (N' : ℤ) = (ϕ s ϖ₂ / ϖ₂) ^ (N' : ℤ) := by
      have eN : (N' : ℤ) = ((h : ℤ) * P₀.deg) * ((a₁ : ℤ) * P.deg) := by
        rw [hN']
        push_cast
        ring
      have e2 : Q.ord y * ((a₁ : ℤ) * P.deg) = ((h : ℤ) * P₀.deg) * ((a₁ : ℤ) * P.deg) + n * c := by
        linear_combination hc
      rw [eN, zpow_mul, rP, ← zpow_mul, e2, zpow_add₀ ht₂0, zpow_mul _ (n : ℤ) c, zpow_natCast,
        ht₂, one_zpow, mul_one]
    exact_mod_cast hgoal
  -- the level trick
  intro m hm π₁ hπ₁ π₂ hπ₂ ϖ₁ ϖ₂ hϖ₁ hϖ₂ s hs
  have hN'0 : N' ≠ 0 := by
    rw [hN']
    exact Nat.mul_ne_zero (Nat.mul_ne_zero hh.ne' (hdegpos P₀).ne')
      (Nat.mul_ne_zero a₁.pos.ne' (hdegpos P).ne')
  obtain ⟨j, N₀, hN₀p, hN₀⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN'0 p hp'.ne_one
  have hmN : ((m * N₀ : ℕ) : K₁') ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hm fun h0 => hN₀p ((CharP.cast_eq_zero_iff K₁' p N₀).mp h0)
  have : NeZero ((m * N₀ : ℕ) : K₁') := ⟨hmN⟩
  have : NeZero ((m * N₀ : ℕ) : K₂') := ⟨hm12 _ hmN⟩
  obtain ⟨ϖ₁', hϖ₁'⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π₁) (m * N₀)
  obtain ⟨ϖ₂', hϖ₂'⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂) (m * N₀)
  have l1 := ratio_pow_level F₁ A hm hπ₁ hϖ₁' hϖ₁ hs
  have l2 := ratio_pow_level F₂ B (hm12 m hm) hπ₂ hϖ₂' hϖ₂
    (hmemI A B hA hB hAB s hs)
  have k := key (m * N₀) hmN π₁ hπ₁ π₂ hπ₂ hϖ₁' hϖ₂' s hs
  rw [l1, l2, hι.map_pow hmN (galois_ratio_pow_eq_one
    (ne_zero_of_irreducible hmN hπ₁ hϖ₁') hϖ₁' s) N₀]
  apply (iterateFrobenius K₂' p j).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_mul, mul_comm N₀, ← hN₀]
  exact k

include F₁ F₂ in
-- Let `ϕ` be a homeomorphism that matches the decomposition groups of the nontrivial valuation
-- subrings in both directions, their inertia groups and the cyclotomic characters, for fields of
-- equal characteristic. Some identification of the roots of unity (`IsRootIso`) matches the tame
-- characters at all matched valuation subrings (`IsTameCompat`).
theorem exists_rootIso_isTameCompat (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hD' : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    (hp : ringChar F₁ = ringChar F₂)
    (hχ : ∀ {m : ℕ}, (m : K₁') ≠ 0 → (m : K₂') ≠ 0 → ∀ {ζ : K₁'} {ζ' : K₂'},
      IsPrimitiveRoot ζ m → IsPrimitiveRoot ζ' m → ∀ (g : Gal(K₁'/K₁)) {k : ℕ},
        g ζ = ζ ^ k → ϕ g ζ' = ζ' ^ k) :
    ∃ ι : K₁' → K₂', IsRootIso ϕ ι ∧ IsTameCompat ϕ ι := by
  obtain ⟨ι, hι, A₀, B₀, π₁, π₂, hA₀, hB₀, hAB₀, hπ₁, hπ₂, hpin⟩ :=
    exists_rootIso_pinned (F₁ := F₁) (F₂ := F₂) ϕ he hD hI hp hχ
  have hmemI : ∀ s ∈ A₀.inertiaSubgroupIn K₁, ϕ s ∈ B₀.inertiaSubgroupIn K₂ := fun s hs => by
    rw [← hI A₀ B₀ hA₀ hB₀ hAB₀]
    exact Subgroup.mem_map_of_mem _ hs
  have h₀ : TameAt ϕ ι A₀ B₀ := tameAt_of_exists (F₁ := F₁) (F₂ := F₂) hmemI hp fun hm => by
    obtain ⟨ϖ₁, ϖ₂, h1, h2, h3⟩ := hpin hm
    exact ⟨π₁, π₂, ϖ₁, ϖ₂, hπ₁, hπ₂, h1, h2, h3⟩
  have h₀' : ∀ (A' : ValuationSubring K₁') (B' : ValuationSubring K₂'), A' ≠ ⊤ → B' ≠ ⊤ →
      (A'.decompositionSubgroup K₁).map ϕ.toMonoidHom = B'.decompositionSubgroup K₂ →
      A₀.comap (algebraMap K₁ K₁') = A'.comap (algebraMap K₁ K₁') → TameAt ϕ ι A' B' :=
    fun A' B' hA' hB' hAB' hc => tameAt_of_comap_eq (F₁ := F₁) (F₂ := F₂) hι hp hI hA₀ hB₀ hA'
      hB' hAB₀ hAB' h₀ hc
  refine ⟨ι, hι, fun A B hA hB hAB => ?_⟩
  by_cases hc : A₀.comap (algebraMap K₁ K₁') = A.comap (algebraMap K₁ K₁')
  · exact fun hm => h₀' A B hA hB hAB hc _ hm
  · exact fun hm => tameAt_of_ne (F₁ := F₁) (F₂ := F₂) he hD' hI hp hι hA₀ hB₀ hAB₀ h₀' hA
      hB hAB hc _ hm

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
