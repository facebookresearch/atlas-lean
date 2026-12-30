/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.ArtinSchreier
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Centralizer
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.PlacesOfClosure
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Transitivity
public import MathlibExt.AlgebraicGeometry.Curve.FundamentalIdentityFiber

/-!
# Decomposition groups determine primes

For a global function field `K` with separable closure `K'`, two nontrivial valuation subrings of
`K'` are equal as soon as the decomposition group in `Gal(K'/K)` of the first is contained in that
of the second.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve IntermediateField
open scoped Pointwise

private theorem ord_add_eq_of_lt {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Place K L)
    {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) (hlt : v.ord f < v.ord g) : v.ord (f + g) = v.ord f := by
  have hfg : f + g ≠ 0 := by
    intro h
    have : f = -g := eq_neg_of_add_eq_zero_left h
    rw [this, Place.ord_neg] at hlt
    exact lt_irrefl _ hlt
  have hmin := min_ord_le_ord_add v hf hg hfg
  have hmin' := min_ord_le_ord_add v hfg (neg_ne_zero.mpr hg) (by simpa using hf)
  rw [add_neg_cancel_right, Place.ord_neg] at hmin'
  rw [min_eq_left hlt.le] at hmin
  rcases le_total (v.ord (f + g)) (v.ord g) with h | h
  · rw [min_eq_left h] at hmin'; omega
  · rw [min_eq_right h] at hmin'; omega

-- In prime characteristic `p`, Galois conjugates of a root of `X ^ p - X - a` differ from it by an
-- element of the prime field.
private theorem exists_castHom_of_artinSchreier {L K' : Type*} [Field L] [Field K']
    [Algebra L K'] (p : ℕ) [Fact p.Prime] [CharP K' p] {a : L}
    {y₀ : K'} (hy₀ : y₀ ^ p - y₀ = algebraMap L K' a) (g : Gal(K'/L)) :
    ∃ i : ZMod p, g y₀ = y₀ + ZMod.castHom (dvd_refl p) K' i := by
  have hd : (g y₀ - y₀) ^ p - (g y₀ - y₀) = 0 := by
    rw [sub_pow_char]
    have h1 : g y₀ ^ p - g y₀ = algebraMap L K' a := by
      rw [← map_pow, ← map_sub, hy₀, AlgEquiv.commutes]
    linear_combination h1 - hy₀
  have hprod := prod_sub_castHom_eq p (g y₀ - y₀)
  rw [hd] at hprod
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact ⟨i, by linear_combination hi⟩

-- In prime characteristic `p`, if `y₀ ^ p - y₀ = a` where `a` has negative order prime to `p` at
-- the place below `A`, then some element of the decomposition group of `A` moves `y₀`.
private theorem exists_mem_decompositionSubgroup_apply_ne
    {F L K' : Type*} [Field F] [Finite F] [Field L] [Field K'] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L] [FunctionField F L]
    [Algebra L K'] [IsSepClosure L K'] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (p : ℕ) [Fact p.Prime] [CharP K' p] {a : L} {y₀ : K'}
    (hy₀ : y₀ ^ p - y₀ = algebraMap L K' a)
    (hva : (placeOfValuationSubring (F := F) _ (comap_ne_top_of_ne_top (L := L) A hA)).ord a < 0)
    (hpa : ¬ (p : ℤ) ∣
      (placeOfValuationSubring (F := F) _ (comap_ne_top_of_ne_top (L := L) A hA)).ord a) :
    ∃ g ∈ A.decompositionSubgroup L, g y₀ ≠ y₀ := by
  by_contra hall
  push Not at hall
  set v := placeOfValuationSubring (F := F) _ (comap_ne_top_of_ne_top (L := L) A hA) with hv
  have hint : IsIntegral L y₀ := Algebra.IsIntegral.isIntegral y₀
  set E : IntermediateField L K' := L⟮y₀⟯ with hE
  have : FiniteDimensional L E := adjoin.finiteDimensional hint
  have : Algebra.IsSeparable L E := Algebra.isSeparable_tower_bot_of_isSeparable L E K'
  let : Algebra (RatFunc F) E := ((algebraMap L E).comp (algebraMap (RatFunc F) L)).toAlgebra
  have : IsScalarTower (RatFunc F) L E := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F E := Module.Finite.trans L E
  let : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F (RatFunc F) E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L E (algebraMap F L x) =
      algebraMap L E (algebraMap (RatFunc F) L (algebraMap F (RatFunc F) x))
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) L x]
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := E)
  have : IsSepClosure E K' :=
    ⟨IsSepClosure.sep_closed L, Algebra.isSeparable_tower_top_of_isSeparable L E K'⟩
  -- the places of `E` obtained from `A` through the embeddings of `E`
  have hWne : ∀ τ : E →ₐ[L] K', A.comap τ.toRingHom ≠ ⊤ := by
    intro τ h
    apply comap_ne_top_of_ne_top (L := L) A hA
    rw [eq_top_iff] at h ⊢
    intro x _
    have hx : algebraMap L E x ∈ A.comap τ.toRingHom := h (ValuationSubring.mem_top _)
    rw [ValuationSubring.mem_comap] at hx ⊢
    simpa using hx
  let W : (E →ₐ[L] K') → Place F E := fun τ => placeOfValuationSubring (F := F) _ (hWne τ)
  have hWres : ∀ τ, (W τ).restrict L = v := by
    intro τ
    apply Place.ext
    ext x
    change τ (algebraMap L E x) ∈ A ↔ algebraMap L K' x ∈ A
    rw [AlgHom.commutes]
  have hcastE : ∀ i : ZMod p, ZMod.castHom (dvd_refl p) K' i ∈ E := fun i => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact _root_.natCast_mem E _
  have hcastfix : ∀ (g : Gal(K'/L)) (i : ZMod p),
      g (ZMod.castHom (dvd_refl p) K' i) = ZMod.castHom (dvd_refl p) K' i := fun g i =>
    RingHom.congr_fun (Subsingleton.elim ((g : K' →+* K').comp (ZMod.castHom (dvd_refl p) K'))
      (ZMod.castHom (dvd_refl p) K')) i
  let gl : (E →ₐ[L] K') → Gal(K'/L) := fun τ =>
    AlgEquiv.ofBijective (τ.liftNormal K') (Algebra.IsAlgebraic.algHom_bijective _)
  have hlift : ∀ (τ : E →ₐ[L] K') (x : E), gl τ (x : K') = τ x := fun τ x =>
    AlgHom.liftNormal_commutes τ K' x
  have hsm : ∀ τ : E →ₐ[L] K',
      ((gl τ)⁻¹ • A).comap (algebraMap E K') = A.comap τ.toRingHom := by
    intro τ
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
      ValuationSubring.mem_comap]
    change (gl τ) (x : K') ∈ A ↔ τ x ∈ A
    rw [hlift]
  have hWinj : Function.Injective W := by
    intro τ₁ τ₂ h12
    have hcomap : A.comap τ₁.toRingHom = A.comap τ₂.toRingHom :=
      congrArg Place.toValuationSubring h12
    set g₁ := gl τ₁ with hg₁
    set g₂ := gl τ₂ with hg₂
    have : IsDiscreteValuationRing ((g₁⁻¹ • A).comap (algebraMap E K')) := by
      rw [hsm τ₁]
      exact (inferInstance : IsDiscreteValuationRing (W τ₁).toValuationSubring)
    obtain ⟨h, hh⟩ := exists_smul_eq_of_comap_eq (E := E) (g₁⁻¹ • A) (g₂⁻¹ • A)
      (by rw [hsm τ₁, hsm τ₂, hcomap])
    set h' : Gal(K'/L) := h.restrictScalars L with hh'def
    have hh' : h' • (g₁⁻¹ • A) = g₂⁻¹ • A := by
      rw [← hh]
      ext x
      simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    have hk : g₂ * h' * g₁⁻¹ ∈ A.decompositionSubgroup L := by
      rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff, mul_smul,
        mul_smul, hh', smul_inv_smul]
    have hky := hall _ hk
    obtain ⟨i₁, hi₁⟩ := exists_castHom_of_artinSchreier p hy₀ g₁⁻¹
    have hmemE : g₁⁻¹ y₀ ∈ E := by
      rw [hi₁]
      exact add_mem (mem_adjoin_simple_self L y₀) (hcastE i₁)
    have hfixh : h' (g₁⁻¹ y₀) = g₁⁻¹ y₀ := h.commutes ⟨_, hmemE⟩
    have h2 : g₂ (g₁⁻¹ y₀) = y₀ := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hfixh] at hky
      exact hky
    have e1 : g₁ y₀ = y₀ - ZMod.castHom (dvd_refl p) K' i₁ := by
      have := congrArg g₁ hi₁
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, map_add, hcastfix] at this
      linear_combination -this
    have e2 : g₂ y₀ = y₀ - ZMod.castHom (dvd_refl p) K' i₁ := by
      rw [hi₁, map_add, hcastfix] at h2
      linear_combination h2
    refine IntermediateField.adjoin_algHom_ext L fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [← hlift τ₁, ← hlift τ₂]
    change g₁ x = g₂ x
    rw [e1, e2]
  classical
  have : IsSepClosed K' := IsSepClosure.sep_closed L
  have hsep : IsSeparable L y₀ := Algebra.IsSeparable.isSeparable L y₀
  have hcard : Nat.card (E →ₐ[L] K') = Module.finrank L E := by
    rw [card_algHom_adjoin_integral L hint hsep (IsSepClosed.splits_codomain _ hsep),
      adjoin.finrank hint]
  have hle : Module.finrank L E ≤ (v.fiberOver E).card := by
    rw [← hcard, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_image_of_injective _ hWinj]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hw
    exact (Place.mem_fiberOver v).mpr (hWres τ)
  have hfund := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (K := F) (F := L) (F' := E) v
  have hterm : ∀ w ∈ v.fiberOver E,
      1 ≤ (w.ramificationIndex L : ℤ) * (w.inertiaDeg L : ℤ) := by
    intro w _
    have he : 1 ≤ w.ramificationIndex L := w.ramificationIndex_pos (F := L)
    have hf : 1 ≤ w.inertiaDeg L := by
      have h1 := w.deg_restrict_mul_inertiaDeg (F := L)
      have h2 := IsCurveOver.one_le_deg w
      rcases Nat.eq_zero_or_pos (w.inertiaDeg L) with h | h
      · rw [h, mul_zero] at h1; omega
      · exact h
    have : (1 : ℤ) ≤ w.ramificationIndex L := by exact_mod_cast he
    have : (1 : ℤ) ≤ w.inertiaDeg L := by exact_mod_cast hf
    nlinarith
  set τ₀ : E →ₐ[L] K' := IsScalarTower.toAlgHom L E K' with hτ₀
  have hW₀mem : W τ₀ ∈ v.fiberOver E := (Place.mem_fiberOver v).mpr (hWres τ₀)
  have hW₀ : ((W τ₀).ramificationIndex L : ℤ) * ((W τ₀).inertiaDeg L : ℤ) = 1 := by
    have hsum : ∑ w ∈ v.fiberOver E,
        ((w.ramificationIndex L : ℤ) * (w.inertiaDeg L : ℤ) - 1) ≤ 0 := by
      rw [Finset.sum_sub_distrib, hfund, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Module.finrank L E : ℤ) ≤ (v.fiberOver E).card := by exact_mod_cast hle
      linarith
    have hnn : ∀ w ∈ v.fiberOver E,
        0 ≤ (w.ramificationIndex L : ℤ) * (w.inertiaDeg L : ℤ) - 1 :=
      fun w hw => by have := hterm w hw; linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hsum (Finset.sum_nonneg hnn)) (W τ₀) hW₀mem
    linarith
  have he₀ : ((W τ₀).ramificationIndex L : ℤ) = 1 :=
    Int.eq_one_of_mul_eq_one_right (by positivity) hW₀
  have hord : (W τ₀).ord (algebraMap L E a) = v.ord a := by
    rw [Place.ord_restrict, he₀, one_mul, hWres τ₀]
  -- the Artin–Schreier root as an element of `E`
  set y' : E := ⟨y₀, mem_adjoin_simple_self L y₀⟩ with hy'def
  have hy' : y' ^ p - y' = algebraMap L E a := Subtype.ext (by simpa [hy'def] using hy₀)
  have ha0 : a ≠ 0 := by rintro rfl; simp at hva
  have hy'0 : y' ≠ 0 := by
    rintro h
    rw [h, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] at hy'
    exact ha0 ((algebraMap L E).injective (by rw [← hy', map_zero]))
  rcases le_or_gt 0 ((W τ₀).ord y') with hpos | hneg
  · have hmem : y' ∈ (W τ₀).toValuationSubring := (W τ₀).mem_of_ord_nonneg hy'0 hpos
    have hmem' : algebraMap L E a ∈ (W τ₀).toValuationSubring := by
      rw [← hy']
      exact sub_mem (pow_mem hmem _) hmem
    have := (W τ₀).ord_nonneg_of_mem hmem'
    omega
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpow : (W τ₀).ord (y' ^ p) = p * (W τ₀).ord y' := by
      rw [← zpow_natCast, (W τ₀).ord_zpow]
    have hlt : (W τ₀).ord (y' ^ p) < (W τ₀).ord (-y') := by
      rw [hpow, Place.ord_neg]
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
      nlinarith
    have heq := ord_add_eq_of_lt (W τ₀) (pow_ne_zero _ hy'0) (neg_ne_zero.mpr hy'0) hlt
    rw [← sub_eq_add_neg, hy', hord, hpow] at heq
    exact hpa ⟨(W τ₀).ord y', heq⟩

-- Distinct places below give incomparable decomposition groups. Let `L` be a global function
-- field over a finite field `F` with separable closure `K'`, and let `A`, `B` be nontrivial
-- valuation subrings of `K'` whose restrictions to `L` differ. Then the decomposition group of `A`
-- in `Gal(K'/L)` is not contained in that of `B`.
private theorem not_decompositionSubgroup_le_of_comap_ne
    {F L K' : Type*} [Field F] [Finite F] [Field L] [Field K'] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L] [FunctionField F L]
    [Algebra L K'] [IsSepClosure L K'] (A B : ValuationSubring K') (hA : A ≠ ⊤)
    (hB : B ≠ ⊤) (hAB : A.comap (algebraMap L K') ≠ B.comap (algebraMap L K')) :
    ¬ A.decompositionSubgroup L ≤ B.decompositionSubgroup L := by
  intro hD
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap L K').injective p
  have : IsSepClosed K' := IsSepClosure.sep_closed L
  set v := placeOfValuationSubring (F := F) _ (comap_ne_top_of_ne_top (L := L) A hA) with hv
  set w := placeOfValuationSubring (F := F) _ (comap_ne_top_of_ne_top (L := L) B hB) with hw
  have hvw : v ≠ w := fun h => hAB (congrArg Place.toValuationSubring h)
  obtain ⟨a, ha0, hva, hpa, hwa⟩ := exists_ord_neg_ord_pos hvw hp.pos
  have hpa' : ¬ (p : ℤ) ∣ v.ord a := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_right h).mp hpa
    have h2 := Int.eq_one_of_dvd_one (by positivity) h1
    have : p = 1 := by exact_mod_cast h2
    exact hp.one_lt.ne' this
  have hc : B.valuation (algebraMap L K' a) < 1 := by
    have hmem : a ∈ w.toValuationSubring := w.mem_of_ord_nonneg ha0 hwa.le
    have hinv : a⁻¹ ∉ w.toValuationSubring := fun h => by
      have := w.ord_nonneg_of_mem h
      rw [w.ord_inv] at this
      omega
    have h1 : algebraMap L K' a ∈ B := hmem
    have h2 : (algebraMap L K' a)⁻¹ ∉ B := by
      rw [← map_inv₀]
      exact hinv
    refine lt_of_le_of_ne ((B.valuation_le_one_iff _).mpr h1) (fun h => h2 ?_)
    rw [← B.valuation_le_one_iff, map_inv₀, h, inv_one]
  obtain ⟨y₀, hy₀, -, hfix⟩ :=
    exists_artinSchreier_root_fixed p B ((map_ne_zero _).mpr ha0) hc
  obtain ⟨g, hg, hgy⟩ := exists_mem_decompositionSubgroup_apply_ne (F := F) A hA p hy₀ hva hpa'
  apply hgy
  have hgB : g • B = B := by
    have : g ∈ B.decompositionSubgroup L := hD hg
    exact this
  refine hfix g.toRingEquiv (fun x => ?_) (g.commutes a)
  have h := SetLike.ext_iff.mp hgB (g x)
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← AlgEquiv.smul_def,
    inv_smul_smul] at h
  exact h.symm

-- For nontrivial valuation subrings `A` and `B` of the separable closure of a global function
-- field, `D_A ≤ D_B` implies `A = B`.
theorem eq_of_decompositionSubgroup_le {F K K' : Type*} [Field F] [Finite F] [Field K]
    [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K'] [IsSepClosure K K']
    (A B : ValuationSubring K') (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (h : A.decompositionSubgroup K ≤ B.decompositionSubgroup K) : A = B := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ A ↔ x ∈ B) := by
    by_contra hall
    push Not at hall
    exact hne (SetLike.ext hall)
  set L : IntermediateField K K' := K⟮x⟯ with hL
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosure L K' :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L K'⟩
  have hcomap : A.comap (algebraMap L K') ≠ B.comap (algebraMap L K') := by
    intro hc
    apply hx
    have := SetLike.ext_iff.mp hc ⟨x, mem_adjoin_simple_self K x⟩
    simpa [ValuationSubring.mem_comap] using this
  have hs : ∀ (g : Gal(K'/L)) (C : ValuationSubring K'), g • C = (g.restrictScalars K) • C := by
    intro g C
    ext y
    simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  have hDL : A.decompositionSubgroup L ≤ B.decompositionSubgroup L := by
    intro g hg
    have hg' : g.restrictScalars K ∈ A.decompositionSubgroup K := by
      simp only [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff] at hg ⊢
      rw [← hs]
      exact hg
    have := h hg'
    simp only [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff] at this ⊢
    rw [hs]
    exact this
  exact not_decompositionSubgroup_le_of_comap_ne (F := F) A B hA hB hcomap hDL

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
