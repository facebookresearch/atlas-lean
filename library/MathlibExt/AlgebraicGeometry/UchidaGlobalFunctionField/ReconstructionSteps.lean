/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Homeomorph.Defs
public import MathlibExt.RingTheory.Valuation.InertiaSubgroupIn
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.FrobeniusImage
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.PrimePowerDivisors
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Henselian
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.SplitCompletely
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerRelation
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerCore
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Additivity
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerPartners
import MathlibExt.AlgebraicGeometry.Curve.SeparatingTranscendental
import MathlibExt.RingTheory.Valuation.CommonExtension
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Steps of the reconstruction in Uchida's theorem

Internal steps of the reconstruction of a field isomorphism from a topological isomorphism `ϕ` of
absolute Galois groups of two global function fields that matches the decomposition groups of the
nontrivial valuation subrings of the two separable closures, in both directions, and the inertia
groups of matched valuation subrings: equal characteristic, matching cyclotomic characters, and the
reconstruction itself.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

private theorem apply_eq_pow_val {L : Type*} [Field L] {m : ℕ} [NeZero m]
    (hc : Nat.card (rootsOfUnity m L) = m) (g : L ≃+* L) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    g ζ = ζ ^ ((modularCyclotomicCharacter L hc g : ZMod m)).val := by
  have := modularCyclotomicCharacter.spec L hc g (t := (hζ.toRootsOfUnity : Lˣ))
    (hζ.toRootsOfUnity).2
  simpa [IsPrimitiveRoot.val_toRootsOfUnity_coe] using this

private theorem natCast_eq_of_apply_eq_pow {L : Type*} [Field L] {m : ℕ} [NeZero m]
    (hc : Nat.card (rootsOfUnity m L) = m) (g : L ≃+* L) {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    {k : ℕ} (hk : g ζ = ζ ^ k) : (k : ZMod m) = modularCyclotomicCharacter L hc g := by
  have h := (apply_eq_pow_val hc g hζ).symm.trans hk
  rw [(hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at h
  rw [← ZMod.natCast_zmod_val (modularCyclotomicCharacter L hc g : ZMod m)]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h).symm

private theorem apply_eq_pow_of_natCast_eq {L : Type*} [Field L] {m : ℕ} [NeZero m]
    (hc : Nat.card (rootsOfUnity m L) = m) (g : L ≃+* L) {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    {k : ℕ} (hk : (k : ZMod m) = modularCyclotomicCharacter L hc g) : g ζ = ζ ^ k := by
  rw [apply_eq_pow_val hc g hζ, ← hk, ZMod.val_natCast]
  rw [(hζ.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
  exact Nat.mod_modEq k m

-- Let `K'` be the separable closure of a global function field of prime characteristic `p`. For a
-- Kummer relation between `K'` and a field `L'` of characteristic `p`, some `N` has `x ^ p ^ N` in
-- the domain of the relation for every `x`.
private theorem exists_forall_pow_mem_domain (F : Type*) [Field F] [Finite F] {K K' L L' : Type*}
    [Field K] [Field K'] [Field L] [Field L'] [Algebra K K'] [Algebra L L']
    [Algebra (RatFunc F) K] [FunctionField F K] [IsSepClosure K K'] {p : ℕ} [Fact p.Prime]
    [CharP K' p] [CharP L' p] {ϕ : Gal(K'/K) ≃* Gal(L'/L)} {R : K' → L' → Prop}
    (hR : IsKummerRel ϕ p R) : ∃ N, ∀ x : K', x ^ p ^ N ∈ hR.domain := by
  classical
  let S : ℕ → Subfield K' := fun N => hR.domain.comap (iterateFrobenius K' p N)
  have hmemS : ∀ N x, x ∈ S N ↔ x ^ p ^ N ∈ hR.domain := fun N x => by
    simp only [S, Subfield.mem_comap, iterateFrobenius_def]
  have hmono : ∀ {N N'}, N ≤ N' → ∀ x, x ∈ S N → x ∈ S N' := by
    intro N N' h x hx
    rw [hmemS] at hx ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, pow_mul]
    exact pow_mem hx _
  have hall : ∀ x : K', ∃ N, x ∈ S N := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx]; exact zero_mem _⟩
    obtain ⟨N, y, hy⟩ := hR.exists_right x hx
    exact ⟨N, (hmemS N x).mpr (Or.inr ⟨y, hy⟩)⟩
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  have := essFiniteType_of_functionField F K
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := F) (S := K)
  have : Fintype F := Fintype.ofFinite F
  let G : Finset K' := (Finset.univ.image fun c : F => algebraMap K K' (algebraMap F K c)) ∪
    s.image (algebraMap K K')
  choose Ng hNg using hall
  set N := G.sup Ng
  have hG : ∀ g ∈ G, g ∈ S N := fun g hg => hmono (Finset.le_sup hg) g (hNg g)
  let A : Subfield K := (S N).comap (algebraMap K K')
  have hF : ∀ c : F, algebraMap F K c ∈ A := fun c =>
    hG _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  let A' : IntermediateField F K := A.toIntermediateField hF
  have hadj : Algebra.adjoin F (s : Set K) ≤ A'.toSubalgebra := Algebra.adjoin_le fun k hk =>
    hG _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  have hK : ∀ k : K, algebraMap K K' k ∈ S N := by
    intro k
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective
      ((IsUnit.submonoid K).comap (algebraMap (Algebra.adjoin F (s : Set K)) K)) k
    have hspec := IsLocalization.mk'_spec K a b
    simp only at hab
    rw [hab] at hspec
    have hb : ((b : Algebra.adjoin F (s : Set K)) : K) ≠ 0 := (show IsUnit _ from b.2).ne_zero
    have hk : k = (a : K) / (b : K) := by
      rw [eq_div_iff hb]
      exact hspec
    have ha' : (a : K) ∈ A := hadj a.2
    have hb' : ((b : Algebra.adjoin F (s : Set K)) : K) ∈ A := hadj b.1.2
    rw [hk]
    exact div_mem ha' hb'
  have : Algebra.IsSeparable K K' := IsSepClosure.separable
  have : CharP K p := (RingHom.charP_iff (algebraMap K K') (algebraMap K K').injective p).mpr
    inferInstance
  refine ⟨N, fun x => (hmemS N x).mp ?_⟩
  have hNx := hNg x
  set Nx := Ng x
  let SN : IntermediateField K K' := (S N).toIntermediateField hK
  have hpow : x ^ p ^ Nx ∈ SN := by
    change x ^ p ^ Nx ∈ S N
    rw [hmemS] at hNx ⊢
    exact pow_mem hNx _
  have hle : IntermediateField.adjoin K {x} ≤ SN := by
    rw [IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable' K K' x p Nx]
    exact IntermediateField.adjoin_simple_le_iff.mpr hpow
  exact hle (IntermediateField.mem_adjoin_simple_self K x)

-- In the separable closure of a global function field of prime characteristic `p`, some element
-- lies, together with all `p`-th powers, in no proper subfield.
private theorem exists_forall_subfield_eq_top (F : Type*) [Field F] [Finite F] {K K' : Type*}
    [Field K]
    [Field K'] [Algebra K K'] [Algebra (RatFunc F) K] [FunctionField F K] [IsSepClosure K K']
    {p : ℕ} [Fact p.Prime] [CharP K' p] :
    ∃ t : K', ∀ S : Subfield K', (∀ x, x ^ p ∈ S) → t ∈ S → S = ⊤ := by
  classical
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := K)
  have := essFiniteType_of_functionField F K
  obtain ⟨t, -, -, hsep⟩ := AlgebraicCurve.IsCurveOver.exists_separating_transcendental
    (K := F) (F := K)
  let E := IntermediateField.adjoin F ({t} : Set K)
  have : Algebra.IsSeparable K K' := IsSepClosure.separable
  have : Algebra.IsSeparable E K' := Algebra.IsSeparable.trans E K K'
  have : CharP K p := (RingHom.charP_iff (algebraMap K K') (algebraMap K K').injective p).mpr
    inferInstance
  have : CharP E p := (RingHom.charP_iff (algebraMap E K) (algebraMap E K).injective p).mpr
    inferInstance
  have : CharP F p := (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mpr
    inferInstance
  have htop := IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable' E K' Set.univ p
  rw [IntermediateField.adjoin_univ] at htop
  refine ⟨algebraMap K K' t, fun S hS ht => ?_⟩
  have hE : ∀ e : E, algebraMap E K' e ∈ S := by
    intro e
    have he : (e : K) ∈ (IntermediateField.adjoin F ({t} : Set K)).toSubfield := e.2
    rw [IntermediateField.adjoin_toSubfield] at he
    have hle : Subfield.closure (Set.range (algebraMap F K) ∪ {t}) ≤
        S.comap (algebraMap K K') := by
      rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | h)
      · obtain ⟨d, hd⟩ := surjective_frobenius F p c
        change algebraMap K K' (algebraMap F K c) ∈ S
        rw [← hd, frobenius_def, map_pow, map_pow]
        exact hS _
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        exact ht
    exact hle he
  let S' : IntermediateField E K' := S.toIntermediateField hE
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (⊤ : IntermediateField E K') := trivial
  rw [htop] at hx
  have hle : IntermediateField.adjoin E ((· ^ p) '' Set.univ) ≤ S' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, -, rfl⟩
    exact hS y
  exact hle hx

variable {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']

-- Equal characteristic. If `ϕ` maps the decomposition group of every nontrivial valuation subring
-- of `K₁'` onto that of some nontrivial valuation subring of `K₂'`, and the inertia groups of
-- matched valuation subrings onto each other, then `F₁` and `F₂` have the same characteristic.
theorem ringChar_eq_of_local_correspondence (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂) :
    ringChar F₁ = ringChar F₂ := by
  classical
  set p₁ := ringChar F₁
  set p₂ := ringChar F₂
  have hp₁ : p₁.Prime := CharP.char_is_prime F₁ p₁
  have hp₂ : p₂.Prime := CharP.char_is_prime F₂ p₂
  have : CharP (RatFunc F₁) p₁ :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p₁
  have : CharP K₁ p₁ := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p₁
  have : CharP K₁' p₁ := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p₁
  have : CharP (RatFunc F₂) p₂ :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p₂
  have : CharP K₂ p₂ := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p₂
  have : CharP K₂' p₂ := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p₂
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  -- a nontrivial valuation subring of `K₁'`
  let : Algebra F₁ K₁ := ((algebraMap (RatFunc F₁) K₁).comp (algebraMap F₁ (RatFunc F₁))).toAlgebra
  have : IsScalarTower F₁ (RatFunc F₁) K₁ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨-, ⟨v⟩⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F₁) (M := K₁)
  obtain ⟨A, hAv⟩ := v.toValuationSubring.exists_comap_eq (algebraMap K₁ K₁')
  have hA : A ≠ ⊤ := by
    rintro rfl
    apply v.ne_top'
    rw [← hAv]
    ext x
    simp
  obtain ⟨B, hB, hAB⟩ := hD A hA
  have hIAB := hI A B hA hB hAB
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
  obtain ⟨Q₁, -, ⟨f₁, hf₁, hQ₁⟩, hfr₁⟩ := exists_frobenius_pow (K := K₁) F₁ A hA
  obtain ⟨Q₂, -, ⟨f₂, hf₂, hQ₂⟩, hfr₂⟩ := exists_frobenius_pow (K := K₂) F₂ B hB
  by_contra hne
  -- divisors of `Q ^ t - 1` coprime to `p₁ p₂`
  have key : ∀ (m t : ℕ), m.Coprime (p₁ * p₂) →
      (m ∣ Q₂ ^ t - 1 → m ∣ Q₁ ^ t - 1) ∧ (m ∣ Q₁ ^ t - 1 → m ∣ Q₂ ^ t - 1) := by
    intro m t hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hm
      exact hp₁.ne_one (Nat.eq_one_of_mul_eq_one_right hm)
    have : NeZero m := ⟨hm0⟩
    have hm₁ : (m : K₁') ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K₁' p₁]
      exact fun hd => hp₁.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right p₁ p₂) hm).symm hd)
    have hm₂ : (m : K₂') ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K₂' p₂]
      exact fun hd => hp₂.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left p₂ p₁) hm).symm hd)
    have : NeZero (m : K₁') := ⟨hm₁⟩
    have : NeZero (m : K₂') := ⟨hm₂⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁' m
    obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂' m
    -- `Q₁ ≡ Q₂ ^ i` and `Q₂ ≡ Q₁ ^ j` modulo `m`
    obtain ⟨-, h₁, hh₁, hh₁ζ⟩ := hfr₁ hm₁ hζ
    obtain ⟨i, hi⟩ := (hfr₂ hm₂ hζ').1 (ϕ h₁) (by rw [← hAB]; exact Subgroup.mem_map_of_mem _ hh₁)
    have e₁ := pow_eq_of_decompositionSubgroup_map_eq F₁ F₂ ϕ he A B hA hB hAB hIAB hm₁ hm₂ hζ
      hζ' hh₁ hh₁ζ
    rw [hi, (hζ'.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ'.eq_orderOf] at e₁
    obtain ⟨-, h₂, hh₂, hh₂ζ⟩ := hfr₂ hm₂ hζ'
    obtain ⟨j, hj⟩ := (hfr₁ hm₁ hζ).1 (ϕ.symm h₂)
      (by rw [← hBA]; exact Subgroup.mem_map_of_mem _ hh₂)
    have e₂ := pow_eq_of_decompositionSubgroup_map_eq F₂ F₁ ϕ.symm he' B A hB hA hBA hIBA hm₂
      hm₁ hζ' hζ hh₂ hh₂ζ
    rw [hj, (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at e₂
    have hQ1 : 1 ≤ Q₁ ^ t := Nat.one_le_pow _ _ (by rw [hQ₁]; exact pow_pos hp₁.pos _)
    have hQ2 : 1 ≤ Q₂ ^ t := Nat.one_le_pow _ _ (by rw [hQ₂]; exact pow_pos hp₂.pos _)
    constructor
    · intro hd
      have h1 : 1 ≡ Q₂ ^ t [MOD m] := (Nat.modEq_iff_dvd' hQ2).mpr hd
      apply (Nat.modEq_iff_dvd' hQ1).mp
      calc 1 = 1 ^ i := (one_pow i).symm
        _ ≡ (Q₂ ^ t) ^ i [MOD m] := h1.pow i
        _ = (Q₂ ^ i) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≡ Q₁ ^ t [MOD m] := e₁.pow t
    · intro hd
      have h1 : 1 ≡ Q₁ ^ t [MOD m] := (Nat.modEq_iff_dvd' hQ1).mpr hd
      apply (Nat.modEq_iff_dvd' hQ2).mp
      calc 1 = 1 ^ j := (one_pow j).symm
        _ ≡ (Q₁ ^ t) ^ j [MOD m] := h1.pow j
        _ = (Q₁ ^ j) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≡ Q₂ ^ t [MOD m] := e₂.pow t
  have le₁ := le_of_forall_dvd_pow_sub_one hp₁ hp₂ hne hf₁ hf₂ fun m t hm hd =>
    (key m t hm).1 (by rwa [← hQ₂] at hd) |> fun h => by rwa [hQ₁] at h
  have le₂ := le_of_forall_dvd_pow_sub_one hp₂ hp₁ (Ne.symm hne) hf₂ hf₁ fun m t hm hd =>
    (key m t (by rwa [mul_comm])).2 (by rwa [← hQ₁] at hd) |> fun h => by rwa [hQ₂] at h
  have heq : p₁ ^ f₁ = p₂ ^ f₂ := le_antisymm le₂ le₁
  apply hne
  have hdvd : p₁ ∣ p₂ ^ f₂ := heq ▸ dvd_pow_self p₁ hf₁.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)

-- Global cyclotomic matching. Under the hypotheses of `ringChar_eq_of_local_correspondence` and for
-- `m` invertible in both fields, if `g` raises a primitive `m`-th root of unity to the `k`-th
-- power, `ϕ g` does the same to the primitive `m`-th roots of unity of `K₂'`.
theorem pow_eq_of_local_correspondence (F₁ F₂ : Type*) [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂] (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    {m : ℕ} (hm₁ : (m : K₁') ≠ 0) (hm₂ : (m : K₂') ≠ 0) {ζ : K₁'} {ζ' : K₂'}
    (hζ : IsPrimitiveRoot ζ m) (hζ' : IsPrimitiveRoot ζ' m)
    (g : Gal(K₁'/K₁)) {k : ℕ} (hk : g ζ = ζ ^ k) : ϕ g ζ' = ζ' ^ k := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm₁ (by simp)
  have : NeZero m := ⟨hm0⟩
  have hc₁ := hζ.card_rootsOfUnity
  have hc₂ := hζ'.card_rootsOfUnity
  set χ₁ : Gal(K₁'/K₁) →* (ZMod m)ˣ :=
    (modularCyclotomicCharacter K₁' hc₁).comp (MulSemiringAction.toRingAut Gal(K₁'/K₁) K₁') with hχ₁
  set χ₂ : Gal(K₁'/K₁) →* (ZMod m)ˣ :=
    ((modularCyclotomicCharacter K₂' hc₂).comp
      (MulSemiringAction.toRingAut Gal(K₂'/K₂) K₂')).comp ϕ.toMonoidHom with hχ₂
  have key : ∀ g : Gal(K₁'/K₁), χ₁ g = χ₂ g := by
    have hρ := eq_one_of_forall_decompositionSubgroup (K' := K₁') F₁ (χ₁ / χ₂) ?_ ?_
    · intro g
      have := congrArg (fun f => f g) hρ
      simpa [div_eq_one] using this
    · -- the kernel is open
      refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(K₁'/K₁) ζ ⊓
          (MulAction.stabilizer Gal(K₂'/K₂) ζ').comap ϕ.toMonoidHom) (fun g hg => ?_)
        ((stabilizer_isOpen_of_isIntegral ζ).inter
          ((stabilizer_isOpen_of_isIntegral ζ').preimage he.continuous))
      have e₁ : g ζ = ζ ^ 1 := (pow_one ζ).symm ▸ hg.1
      have e₂ : ϕ g ζ' = ζ' ^ 1 := (pow_one ζ').symm ▸ hg.2
      have f₁ := natCast_eq_of_apply_eq_pow hc₁ (g : K₁' ≃+* K₁') hζ e₁
      have f₂ := natCast_eq_of_apply_eq_pow hc₂ ((ϕ g : K₂' ≃ₐ[K₂] K₂') : K₂' ≃+* K₂') hζ' e₂
      rw [MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one]
      apply Units.ext
      change (modularCyclotomicCharacter K₁' hc₁ g.toRingEquiv : ZMod m) =
        modularCyclotomicCharacter K₂' hc₂ (ϕ g).toRingEquiv
      exact f₁.symm.trans f₂
    · -- trivial on decomposition groups
      intro A hA h hh
      obtain ⟨B, hB, hAB⟩ := hD A hA
      set c := (modularCyclotomicCharacter K₁' hc₁ h.toRingEquiv : ZMod m)
      have e₁ : h ζ = ζ ^ c.val := apply_eq_pow_val hc₁ h.toRingEquiv hζ
      have e₂ := pow_eq_of_decompositionSubgroup_map_eq F₁ F₂ ϕ he A B hA hB hAB
        (hI A B hA hB hAB) hm₁ hm₂ hζ hζ' hh e₁
      have f₂ := natCast_eq_of_apply_eq_pow hc₂ ((ϕ h : K₂' ≃ₐ[K₂] K₂') : K₂' ≃+* K₂') hζ' e₂
      rw [MonoidHom.div_apply, div_eq_one]
      apply Units.ext
      change c = modularCyclotomicCharacter K₂' hc₂ (ϕ h).toRingEquiv
      rw [← f₂, ZMod.natCast_zmod_val]
  have f₁ := natCast_eq_of_apply_eq_pow hc₁ (g : K₁' ≃+* K₁') hζ hk
  refine apply_eq_pow_of_natCast_eq hc₂ ((ϕ g : K₂' ≃ₐ[K₂] K₂') : K₂' ≃+* K₂') hζ' ?_
  rw [f₁]
  exact congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) (key g)

-- Construction of `ι`. Under the hypotheses of `exists_equivariant_of_cyclotomic` there is an
-- identification `ι` of the roots of unity for which matching Kummer classes are compatible with
-- valuations and residues and relate every nonzero element to one up to a Frobenius twist, in both
-- directions.
private theorem exists_rootIso_compat (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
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
    ∃ ι : K₁' → K₂', IsRootIso ϕ ι ∧ IsValCompat ϕ ι ∧ IsResCompat ϕ ι ∧
      (∀ x : K₁', x ≠ 0 → ∃ (N : ℕ) (y : K₂'), KRel ϕ ι (x ^ ringChar F₁ ^ N) y) ∧
      (∀ y : K₂', y ≠ 0 → ∃ (N : ℕ) (x : K₁'), KRel ϕ ι x (y ^ ringChar F₁ ^ N)) := by
  obtain ⟨ι, hι, ht⟩ := exists_rootIso_isTameCompat (F₁ := F₁) (F₂ := F₂) ϕ he hD hD' hI hp hχ
  obtain ⟨ι', hι', ht', hsymm⟩ := exists_rootIso_symm (F₁ := F₁) (F₂ := F₂) he hI hp hι ht
  have he' : IsHomeomorph ϕ.symm :=
    ϕ.toEquiv.symm.isHomeomorph_iff.mpr (ϕ.toEquiv.isHomeomorph_iff.mp he).symm
  have hmapD : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'),
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ :=
    fun A B h => by
      rw [← h, Subgroup.map_map]
      convert Subgroup.map_id _
      ext g
      simp
  have hmapD' : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'),
      (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ :=
    fun A B h => by
      rw [← h, Subgroup.map_map]
      convert Subgroup.map_id _
      ext g
      simp
  have hDs : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ :=
    fun B hB => by
      obtain ⟨A, hA, h⟩ := hD' B hB
      exact ⟨A, hA, hmapD A B h⟩
  have hD's : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ :=
    fun A hA => by
      obtain ⟨B, hB, h⟩ := hD A hA
      exact ⟨B, hB, hmapD A B h⟩
  have hIs : ∀ (B : ValuationSubring K₂') (A : ValuationSubring K₁'), B ≠ ⊤ → A ≠ ⊤ →
      (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ →
      (B.inertiaSubgroupIn K₂).map ϕ.symm.toMonoidHom = A.inertiaSubgroupIn K₁ :=
    fun B A hB hA h => by
      rw [← hI A B hA hB (hmapD' A B h), Subgroup.map_map]
      convert Subgroup.map_id _
      ext g
      simp
  refine ⟨ι, hι, isValCompat_of_isTameCompat (F₁ := F₁) (F₂ := F₂) hI hp hι ht,
    isResCompat_of_isTameCompat (F₁ := F₁) (F₂ := F₂) he hI hp hι ht,
    exists_right_of_isTameCompat (F₂ := F₂) he hD' hI hp hι ht, fun y hy => ?_⟩
  obtain ⟨N, x, hx⟩ := exists_right_of_isTameCompat (F₁ := F₂) (F₂ := F₁) he' hD's hIs
    hp.symm hι' ht' y hy
  rw [← hp] at hx
  exact ⟨N, x, hsymm _ _ hx⟩

-- The arithmetic core. Under the hypotheses of `exists_equivariant_of_cyclotomic` there is an
-- identification `ι` of the roots of unity such that matching Kummer classes relate every nonzero
-- element to one up to a Frobenius twist, in both directions, and are compatible with adding `1`
-- whenever both partners exist, in either direction.
private theorem exists_rootIso_kummer (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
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
    ∃ ι : K₁' → K₂', IsRootIso ϕ ι ∧
      (∀ x : K₁', x ≠ 0 → ∃ (N : ℕ) (y : K₂'), KRel ϕ ι (x ^ ringChar F₁ ^ N) y) ∧
      (∀ y : K₂', y ≠ 0 → ∃ (N : ℕ) (x : K₁'), KRel ϕ ι x (y ^ ringChar F₁ ^ N)) ∧
      (∀ u y z, KRel ϕ ι u y → KRel ϕ ι (1 + u) z → z = 1 + y) ∧
      (∀ x x' u, KRel ϕ ι x u → KRel ϕ ι x' (1 + u) → x' = 1 + x) := by
  obtain ⟨ι, hι, hval, hres, hr, hl⟩ := exists_rootIso_compat ϕ he hD hD' hI hp hχ
  have hadd := add_one_of_compat ϕ he hD hD' hp hι hval hres hr
  refine ⟨ι, hι, hr, hl, hadd, fun x x' u hxu hx'u => ?_⟩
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
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have hm12 : ∀ m : ℕ, (m : K₂') ≠ 0 → (m : K₁') ≠ 0 := fun m hm h0 =>
    hm ((CharP.cast_eq_zero_iff K₂' p m).mpr ((CharP.cast_eq_zero_iff K₁' p m).mp h0))
  by_cases h1x : 1 + x = 0
  · exfalso
    have hx : x = -1 := by linear_combination h1x
    rw [hx] at hxu
    have hu2 : u * u = 1 := KRel.uniq F₂ he hm12 (by simpa using KRel.mul hι hxu hxu)
      (KRel.one hι)
    have h1u : 1 + u = 0 := by
      rcases mul_self_eq_one_iff.mp hu2 with h1 | h1
      · rw [h1] at hxu
        have h11 : (-1 : K₁') = 1 := KRel.inj F₁ hι hxu (KRel.one hι)
        have hp2 : p = 2 := by
          have h2 : ((2 : ℕ) : K₁') = 0 := by push_cast; linear_combination -h11
          rw [CharP.cast_eq_zero_iff K₁' p] at h2
          exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h2
        have : CharP K₂' 2 := hp2 ▸ inferInstance
        rw [h1, CharTwo.add_self_eq_zero]
      · rw [h1]
        ring
    exact hx'u.2.1 h1u
  obtain ⟨N, w, hw⟩ := hr (1 + x) h1x
  have e1 : (1 + x) ^ p ^ N = 1 + x ^ p ^ N := by rw [add_pow_expChar_pow, one_pow]
  rw [e1] at hw
  have hw' := hadd _ _ _ (KRel.pow hι hxu (p ^ N)) hw
  have e2 : (1 + u) ^ p ^ N = 1 + u ^ p ^ N := by rw [add_pow_expChar_pow, one_pow]
  rw [hw', ← e2, ← e1] at hw
  -- matching classes descend along `p ^ N`-th powers
  have hdesc : ∀ (N : ℕ) {x : K₁'} {y : K₂'}, KRel ϕ ι (x ^ p ^ N) (y ^ p ^ N) → KRel ϕ ι x y := by
    intro N
    induction N with
    | zero => intro x y h; simpa using h
    | succ N ih =>
      intro x y h
      refine ih (KRel.proot hι ?_)
      rwa [pow_succ, pow_mul, pow_mul] at h
  exact KRel.inj F₁ hι hx'u (hdesc N hw)

-- The Kummer relation. Under the hypotheses of `exists_equivariant_of_cyclotomic`, a relation with
-- the properties of `IsKummerRel` exists (pairs with matching Kummer classes for every exponent
-- prime to the characteristic).
private theorem exists_isKummerRel (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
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
    ∃ R : K₁' → K₂' → Prop, IsKummerRel ϕ (ringChar F₁) R := by
  obtain ⟨ι, hι, hr, hl, ha, ha'⟩ := exists_rootIso_kummer ϕ he hD hD' hI hp hχ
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
  have hm12 : ∀ m : ℕ, (m : K₂') ≠ 0 → (m : K₁') ≠ 0 := fun m hm h0 =>
    hm ((CharP.cast_eq_zero_iff K₂' p m).mpr ((CharP.cast_eq_zero_iff K₁' p m).mp h0))
  exact ⟨KRel ϕ ι,
    { ne_zero := fun _ _ h => h.1
      ne_zero' := fun _ _ h => h.2.1
      uniq := fun _ _ _ h h' => KRel.uniq F₂ he hm12 h h'
      inj := fun _ _ _ h h' => KRel.inj F₁ hι h h'
      mul := fun _ _ _ _ h h' => KRel.mul hι h h'
      proot := fun _ _ h => KRel.proot hι h
      equiv := fun g _ _ h => KRel.smul hι h g
      one := KRel.one hι
      exists_right := hr
      exists_left := hl
      add_one := ha
      add_one' := ha' }⟩

-- Descent. In equal characteristic, a relation with the properties of `IsKummerRel` yields an
-- equivariant ring isomorphism of the separable closures.
private theorem exists_equivariant_of_isKummerRel (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (hp : ringChar F₁ = ringChar F₂) {R : K₁' → K₂' → Prop} (hR : IsKummerRel ϕ (ringChar F₁) R) :
    ∃ σ : K₂' ≃+* K₁', ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y) := by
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
  obtain ⟨N, hN⟩ := exists_forall_pow_mem_domain F₁ hR
  obtain ⟨M, hM⟩ := exists_forall_pow_mem_domain F₂ hR.symm
  exact hR.exists_ringEquiv hN hM (exists_forall_subfield_eq_top F₂ (K := K₂) (K' := K₂'))

-- Reconstruction. If the homeomorphism `ϕ` matches the decomposition groups of the nontrivial
-- valuation subrings in both directions, their inertia groups and the cyclotomic characters, for
-- fields of equal characteristic, some ring isomorphism `σ : K₂' ≃+* K₁'` has `σ (ϕ g y) = g (σ y)`
-- for all `g` and `y`.
theorem exists_equivariant_of_cyclotomic (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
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
    ∃ σ : K₂' ≃+* K₁', ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y) := by
  obtain ⟨R, hR⟩ := exists_isKummerRel (F₁ := F₁) (F₂ := F₂) ϕ he hD hD' hI hp hχ
  exact exists_equivariant_of_isKummerRel ϕ hp hR

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
