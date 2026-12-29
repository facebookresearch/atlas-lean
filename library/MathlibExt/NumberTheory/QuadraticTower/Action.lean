/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Divisors

/-!
# The Galois action on finite places and units
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped nonZeroDivisors Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev act (σ : Gal(L/K)) : Lˣ →* Lˣ := _root_.Units.map σ.toAlgHom.toMonoidHom

@[simp] theorem act_incl (σ : Gal(L/K)) (x : Kˣ) : act σ (incl K L x) = incl K L x :=
  _root_.Units.ext (σ.commutes x)

@[simp] theorem act_one (x : Lˣ) : act (1 : Gal(L/K)) x = x := rfl

theorem act_mul (σ τ : Gal(L/K)) (x : Lˣ) : act (σ * τ) x = act σ (act τ x) := rfl

variable [NumberField K] [NumberField L]

def translate (σ : Gal(L/K)) (w : PrimeAt L) : PrimeAt L where
  asIdeal := σ • w.asIdeal
  isPrime := Ideal.IsPrime.smul _
  ne_bot := fun h => w.ne_bot (MulAction.injective σ (h.trans (Ideal.smul_bot σ).symm))

omit [NumberField K] [NumberField L] in
@[simp] theorem below_translate (σ : Gal(L/K)) (w : PrimeAt L) :
    below K (translate σ w) = below K w := by
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 K) (𝓞 L) x ∈ σ • w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L) x ∈ w.asIdeal
  have he : σ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext (σ.commutes x)
  simpa only [he] using (Ideal.smul_mem_pointwise_smul_iff (a := σ) (S := w.asIdeal)
    (x := algebraMap (𝓞 K) (𝓞 L) x))

omit [NumberField K] in
private theorem val_translate_int (σ : Gal(L/K)) (w : PrimeAt L) (x : 𝓞 L) :
    (translate σ w).intValuation (σ • x) = w.intValuation x := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : σ • x ≠ 0 := fun he => hx (MulAction.injective σ (he.trans (smul_zero σ).symm))
  let e := MulSemiringAction.toRingEquiv Gal(L/K) (Ideal (𝓞 L)) σ
  have hspan : Ideal.span {σ • x} = e (Ideal.span {x}) := by
    change _ = σ • Ideal.span {x}
    rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
    rfl
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hy,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hx, hspan,
    show (translate σ w).asIdeal = e w.asIdeal from rfl, multiplicity_map_eq]

omit [NumberField K] in
theorem val_translate (σ : Gal(L/K)) (w : PrimeAt L) (x : L) :
    (translate σ w).valuation L (σ x) = w.valuation L x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀, map_div₀, map_div₀]
  change (translate σ w).valuation L (algebraMap (𝓞 L) L (σ • a)) /
    (translate σ w).valuation L (algebraMap (𝓞 L) L (σ • b)) = _
  simp only [HeightOneSpectrum.valuation_of_algebraMap, val_translate_int]

omit [NumberField K] in
theorem ord_translate (σ : Gal(L/K)) (w : PrimeAt L) (x : Lˣ) :
    ord (translate σ w) (act σ x) = ord w x := by
  change -WithZero.log ((translate σ w).valuation L (σ x)) = _
  rw [val_translate]; rfl

omit [NumberField K] in
private theorem ord_act (σ : Gal(L/K)) (w : PrimeAt L) (x : Lˣ) :
    ord w (act σ x) = ord (translate σ⁻¹ w) x := by
  rw [← ord_translate σ⁻¹ w (act σ x), ← act_mul, inv_mul_cancel, act_one]

theorem act_mem_SU (σ : Gal(L/K)) {x : Lˣ} {S : Finset (PrimeAt K)}
    (h : x ∈ SU (above L S)) : act σ x ∈ SU (above L S) := by
  refine mem_SU_iff.mpr fun w hw => ?_
  rw [ord_act]
  exact mem_SU_iff.mp h _ (by simpa only [mem_above, below_translate] using hw)

private theorem card_fibre_eq (L : Type*) [Field L] [NumberField L] [Algebra K L] (v : PrimeAt K) :
    #(fibre L v) = (v.asIdeal.primesOver (𝓞 L)).ncard := by
  let e : (fibre L v) ≃ (v.asIdeal.primesOver (𝓞 L)) :=
    { toFun := fun w => ⟨w.val.asIdeal, w.val.isPrime, (over_iff v w.val).mp (mem_over.mp w.prop)⟩
      invFun := fun w => ⟨⟨w.val, w.prop.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot w.prop⟩,
        mem_over.mpr (HeightOneSpectrum.ext w.prop.2.over.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

variable [IsGalois K L]

theorem fibre_product (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : PrimeAt K) : #(fibre L v) *
      (v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L)) = finrank K L := by
  rw [card_fibre_eq, Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/K),
    IsGalois.card_aut_eq_finrank]

theorem fibre_stabilizer (w : PrimeAt L) :
    #(fibre L (below K w)) * Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) = finrank K L := by
  have : w.asIdeal.LiesOver (below K w).asIdeal := ⟨rfl⟩
  rw [Ideal.card_stabilizer_eq (below K w).asIdeal, fibre_product]

theorem exists_translate {w w' : PrimeAt L} (h : below K w = below K w') :
    ∃ σ : Gal(L/K), translate σ w = w' := by
  have : w.asIdeal.LiesOver (below K w').asIdeal := (over_iff _ _).mp h
  have : w'.asIdeal.LiesOver (below K w').asIdeal := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (below K w').asIdeal w.asIdeal
    w'.asIdeal Gal(L/K)
  exact ⟨σ, HeightOneSpectrum.ext hσ⟩

theorem ram_eq_card (w : PrimeAt L) :
    w.asIdeal.ramificationIdx (𝓞 K) = Nat.card (Ideal.inertia Gal(L/K) w.asIdeal) := by
  have : w.asIdeal.LiesOver (below K w).asIdeal := ⟨rfl⟩
  rw [Ideal.card_inertia_eq_ramificationIdxIn (below K w).asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]

theorem exists_fixed {y : Lˣ} (h : ∀ σ : Gal(L/K), act σ y = y) :
    ∃ x : Kˣ, incl K L x = y := by
  have hm : (y : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := by
    exact fun σ => congrArg _root_.Units.val (h σ)
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hm
  obtain ⟨x, hx⟩ := hm
  have hx0 : x ≠ 0 := by intro he; apply y.ne_zero; rw [← hx, he, map_zero]
  exact ⟨_root_.Units.mk0 x hx0, _root_.Units.ext hx⟩

theorem descend_divisor {S : Finset (PrimeAt K)} (hS : Large S)
    (he : ∀ w : PrimeAt L, below K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (y : Lˣ) (hy : ∀ σ : Gal(L/K), act σ y / y ∈ SU (above L S)) :
    ∃ x : Kˣ, y / incl K L x ∈ SU (above L S) := by
  classical
  choose W hW using exists_fibre L (K := K)
  let d (v : PrimeAt K) := ord (W v) y
  have hf : {v | d v ≠ 0}.Finite := by
    apply ((finite_ord y).image (below K)).subset
    exact fun v hv => ⟨W v, hv, hW v⟩
  obtain ⟨x, hx⟩ := hS.principal d hf
  refine ⟨x, mem_SU_iff.mpr fun w hw => ?_⟩
  have hw' := mt mem_above.mpr hw
  obtain ⟨σ, hσ⟩ := exists_translate (hW (below K w))
  have ho := mem_SU_iff.mp (hy σ) w hw
  rw [ord_div, sub_eq_zero] at ho
  rw [ord_div, ord_incl, he w hw', hx _ hw', Nat.cast_one, one_mul, sub_eq_zero, ← ho]
  have hh := ord_translate σ (W (below K w)) y
  rw [hσ] at hh
  exact hh

end NumberField.QuadraticTower.Internal
