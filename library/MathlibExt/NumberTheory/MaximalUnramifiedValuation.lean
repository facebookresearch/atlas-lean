/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.WithVal
public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified

import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued
import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramifiedIntegers
import MathlibExt.RingTheory.IntegralClosure.DVR

/-!
# The valuation of the maximal unramified extension

`IntermediateField.maximalUnramifiedSubextension_valuation` states that a complete rank-one
discretely valued field's maximal unramified subextension in a separable closure has a unique
valuation extending the given valuation, with the same value group and uniformizer.

The private helpers `IntermediateField.adic_complete_valued` and
`IntermediateField.adic_complete` express completeness of the valuation ring.
`IntermediateField.normalizeDiscreteValues`, `IntermediateField.normalizeDiscreteValues_coe`,
and `IntermediateField.normalizeDiscreteValues_monotone` normalize integer valuation values.
`IntermediateField.valuation_eq_of_units_and_uniformizer` and
`IntermediateField.valueGroup_eq_zpowers_of_units_and_uniformizer` use factorization in a DVR.
`IntermediateField.valuation_extension` uses the integral closure of the valuation ring of `v`
in the maximal unramified subextension to build a valuation that restricts to `v`, is the unique
such valuation, and has the same value group as `v`.
For a valuation `w` that restricts to `v` and has the same value group,
`IntermediateField.discrete_uniformizer_of_valueGroup_eq` shows that `w` is rank-one discrete
and that the image of a uniformizer of `v` is a uniformizer of `w`.

## Main results

* `IntermediateField.maximalUnramifiedSubextension_valuation`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
  book draft of 2022-05-26, §1.3.2, p. 24.
* J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Theorem 7.38, p. 123,
  and footnote 10, p. 127, https://www.jmilne.org/math/CourseNotes/ANT.pdf.
-/

@[expose] public section

namespace IntermediateField

private theorem adic_complete_valued
    (K Γ : Type*) [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ]
    [(Valued.v : Valuation K Γ).IsRankOneDiscrete] [CompleteSpace K] :
    IsAdicComplete (IsLocalRing.maximalIdeal (Valued.v : Valuation K Γ).valuationSubring)
      (Valued.v : Valuation K Γ).valuationSubring := by
  let : (Valued.v : Valuation K Γ).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne (Valued.v : Valuation K Γ) (e := 2) one_lt_two
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K Γ
  let A := (Valued.v : Valuation K Γ).valuationSubring
  have : IsDiscreteValuationRing A := inferInstance
  have : CompleteSpace A := (Valued.isClosed_valuationSubring K).completeSpace_coe
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr hπ.ne_zero
  have hp1 : ‖(π : K)‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr
    (Valuation.integer.v_irreducible_lt_one hπ)
  have hball (n : ℕ) : ((IsLocalRing.maximalIdeal A ^ n : Ideal A) : Set A) =
      Metric.closedBall 0 (‖π‖ ^ n) := by
    change ((IsLocalRing.maximalIdeal (Valued.v : Valuation K Γ).integer ^ n :
      Ideal (Valued.v : Valuation K Γ).integer) : Set A) = _
    have hpow := Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (Valuation.integer.integers (Valued.v : Valuation K Γ)) hπ n
    rw [hpow]
    ext x
    change (Valued.v : Valuation K Γ) (x : K) ≤ Valued.v (π : K) ^ n ↔
      dist x 0 ≤ ‖π‖ ^ n
    rw [dist_eq_norm, sub_zero]
    change Valued.v (x : K) ≤ Valued.v (π : K) ^ n ↔ ‖(x : K)‖ ≤ ‖(π : K)‖ ^ n
    rw [← norm_pow, Valued.toNormedField.norm_le_iff, map_pow]
  have hI : IsAdic (IsLocalRing.maximalIdeal A) := by
    rw [isAdic_iff]
    constructor
    · intro n
      rw [hball]
      exact IsUltrametricDist.isOpen_closedBall 0 (pow_pos hp n).ne'
    · intro s hs
      obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
      refine ⟨n, ?_⟩
      rw [hball]
      exact (Metric.closedBall_subset_closedBall hn.le).trans hεs
  exact hI.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

private theorem adic_complete
    (K Γ : Type*) [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)] :
    IsAdicComplete (IsLocalRing.maximalIdeal v.valuationSubring) v.valuationSubring := by
  let A := v.valuationSubring
  let B := (WithVal.valuation v).valuationSubring
  let e : A ≃+* B :=
    { toFun := fun x => ⟨WithVal.toVal v (x : K), x.2⟩
      invFun := fun x => ⟨(x : WithVal v).ofVal, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hg : (WithVal.valuation v).valueGroup = v.valueGroup := by
    have hr : Set.range (WithVal.valuation v) = Set.range v := by
      ext γ
      exact ⟨fun ⟨x, hx⟩ => ⟨x.ofVal, hx⟩,
        fun ⟨x, hx⟩ => ⟨WithVal.toVal v x, hx⟩⟩
    unfold MonoidWithZeroHom.valueGroup MonoidWithZeroHom.valueMonoid
    simp only [Valuation.coe_toMonoidWithZeroHom, hr]
  have : (WithVal.valuation v).IsRankOneDiscrete := ⟨by
    obtain ⟨γ, hγ, hlt⟩ := Valuation.IsRankOneDiscrete.exists_generator_lt_one v
    exact ⟨γ, hγ.trans hg.symm, hlt⟩⟩
  have hc := adic_complete_valued (WithVal v) Γ
  have he := IsAdicComplete.congr_ringEquiv (IsLocalRing.maximalIdeal A) e
  rw [IsLocalRing.map_ringEquiv_maximalIdeal] at he
  exact he.mp hc

private noncomputable def normalizeDiscreteValues (Γ : Type*) [LinearOrderedCommGroupWithZero Γ]
    (γ : Γˣ) : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.lift' ((Units.coeHom Γ).comp (zpowersHom Γˣ γ⁻¹))
private theorem normalizeDiscreteValues_coe (Γ : Type*) [LinearOrderedCommGroupWithZero Γ]
    (γ : Γˣ) (n : ℤ) : normalizeDiscreteValues Γ γ (WithZero.exp n) = (γ : Γ) ^ (-n) := by
  simp [normalizeDiscreteValues, WithZero.exp, zpow_neg]
private theorem normalizeDiscreteValues_monotone (Γ : Type*) [LinearOrderedCommGroupWithZero Γ]
    (γ : Γˣ) (hγ : γ < 1) : Monotone (normalizeDiscreteValues Γ γ) := by
  intro a b hab
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact False.elim ((not_le_of_gt (WithZero.zero_lt_coe a)) hab)
    | coe b =>
      change normalizeDiscreteValues Γ γ (WithZero.exp (Multiplicative.toAdd a)) ≤
        normalizeDiscreteValues Γ γ (WithZero.exp (Multiplicative.toAdd b))
      rw [normalizeDiscreteValues_coe, normalizeDiscreteValues_coe]
      apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr γ.ne_zero) (le_of_lt hγ)
      exact neg_le_neg (WithZero.coe_le_coe.mp hab)

private theorem valuation_eq_of_units_and_uniformizer
    (R F Γ : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [LinearOrderedCommGroupWithZero Γ]
    (v w : Valuation F Γ) (π : R) (hπ : Irreducible π)
    (hv : ∀ u : Rˣ, v (algebraMap R F u) = 1)
    (hw : ∀ u : Rˣ, w (algebraMap R F u) = 1)
    (hval : v (algebraMap R F π) = w (algebraMap R F π)) : v = w := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_mul, map_zpow₀, map_zpow₀,
    hv, hw, hval]
private theorem valueGroup_eq_zpowers_of_units_and_uniformizer
    (R F Γ : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation F Γ) (π : R) (hπ : Irreducible π) (γ : Γˣ)
    (hw : ∀ u : Rˣ, w (algebraMap R F u) = 1)
    (hval : w (algebraMap R F π) = γ) : w.valueGroup = Subgroup.zpowers γ := by
  apply le_antisymm
  · apply (Subgroup.closure_le (Subgroup.zpowers γ)).mpr
    rintro a ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro hx0
      have h : (0 : Γ) = a := by simpa only [hx0, map_zero] using hx
      exact a.ne_zero h.symm
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx0
    change w (u • algebraMap R F π ^ n) = (a : Γ) at hx
    rw [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, hw, one_mul, hval] at hx
    have hax : a = γ ^ n := Units.ext (by
      simpa only [Units.val_zpow_eq_zpow_val] using hx.symm)
    rw [hax]
    exact Subgroup.zpow_mem_zpowers _ _
  · apply Subgroup.zpowers_le.mpr
    exact MonoidWithZeroHom.mem_valueGroup w.toMonoidWithZeroHom
      ⟨algebraMap R F π, hval⟩

private theorem valuation_extension
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks
    ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      (∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w) ∧
      w.valueGroup = v.valueGroup := by
  let A := v.valuationSubring
  let Kur := IntermediateField.maximalUnramifiedSubextension A K Ks
  let B := integralClosure A Kur
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A := adic_complete K Γ v
  have hfin (E : IntermediateField K Ks) (hE : FiniteDimensional K E) :
      Module.Finite A (integralClosure A E) ∧ IsDiscreteValuationRing (integralClosure A E) := by
    let := hE
    have := IsSepClosure.isSeparable (k := K) (K := Ks)
    have h := integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal
      A K E
    exact ⟨h.1, h.2.choose⟩
  let πA : A := ⟨π, hπ.val_lt_one.le⟩
  have hpA : Irreducible πA := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer πA).mpr
    exact Valuation.IsUniformizer.is_generator (v := v) (π := πA) hπ
  have hB := IntermediateField.maximalUnramifiedSubextension_integralClosure_properties
    (fun E hE => (hfin E hE).2) (fun E hE => (hfin E hE).1) hpA
  let := hB.1
  let πB : B := algebraMap A B πA
  have hpB : Irreducible πB := hB.2
  have : Algebra.IsAlgebraic K Ks := inferInstance
  have : Algebra.IsAlgebraic K Kur := inferInstance
  have : Algebra.IsAlgebraic A Kur := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K Kur)
  have : IsFractionRing B Kur := integralClosure.isFractionRing_of_algebraic
    fun a ha => IsFractionRing.injective A K
      ((algebraMap K Kur).injective (by
        simpa only [IsScalarTower.algebraMap_apply A K Kur, map_zero] using ha))
  let bval := (IsDiscreteValuationRing.maximalIdeal B).valuation Kur
  let f : WithZero (Multiplicative ℤ) →*₀o Γ :=
    { normalizeDiscreteValues Γ (Valuation.IsRankOneDiscrete.generator v) with
      monotone' := normalizeDiscreteValues_monotone Γ _
        (Valuation.IsRankOneDiscrete.generator_lt_one v) }
  let w : Valuation Kur Γ := bval.map f
  have hbπ : bval (algebraMap B Kur πB) = WithZero.exp (-1) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDiscreteValuationRing.maximalIdeal B).intValuation_singleton
      hpB.ne_zero hpB.maximalIdeal_eq
  have hπmap : algebraMap B Kur πB = algebraMap K Kur π := rfl
  have hwπ : w (algebraMap K Kur π) = v π := by
    change f (bval (algebraMap K Kur π)) = v π
    rw [← hπmap, hbπ]
    change normalizeDiscreteValues Γ (Valuation.IsRankOneDiscrete.generator v)
      (WithZero.exp (-1)) = v π
    rw [normalizeDiscreteValues_coe]
    simpa using hπ.val.symm
  have hwunit (u : Bˣ) : w (algebraMap B Kur u) = 1 := by
    change f (bval (algebraMap B Kur u)) = 1
    rw [Valuation.Integers.one_of_isUnit' u.isUnit
      (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _), map_one]
  have hwu (u : Aˣ) : w (algebraMap K Kur (algebraMap A K u)) = 1 := by
    change w (algebraMap A Kur u) = 1
    have h := hwunit (Units.map (algebraMap A B) u)
    change w (algebraMap B Kur (algebraMap A B u)) = 1 at h
    rwa [← IsScalarTower.algebraMap_apply A B Kur] at h
  have hres : w.comap (algebraMap K Kur) = v := by
    apply valuation_eq_of_units_and_uniformizer A K Γ _ _ πA hpA
    · exact hwu
    · exact fun u => (Valuation.valuationSubring.integers v).one_of_isUnit u.isUnit
    · exact hwπ
  have hle (w' : Valuation Kur Γ) (hw' : w'.comap (algebraMap K Kur) = v) (b : B) :
      w' (algebraMap B Kur b) ≤ 1 := by
    let g : A →+* w'.valuationSubring :=
      (algebraMap A Kur).codRestrict w'.valuationSubring.toSubring fun a => by
        change w' (algebraMap A Kur a) ≤ 1
        rw [IsScalarTower.algebraMap_apply A K Kur, ← Valuation.comap_apply, hw']
        exact a.2
    let : Algebra A w'.valuationSubring := g.toAlgebra
    have : IsScalarTower A w'.valuationSubring Kur :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (Valuation.valuationSubring.integers w').isIntegral_iff_v_le_one.mp b.2.tower_top
  have huniq (w' : Valuation Kur Γ) (hw' : w'.comap (algebraMap K Kur) = v) : w' = w := by
    apply valuation_eq_of_units_and_uniformizer B Kur Γ _ _ πB hpB
    · exact fun u => Valuation.Integers.one_of_isUnit' u.isUnit (hle w' hw')
    · exact hwunit
    · rw [hπmap, hwπ, ← Valuation.comap_apply, hw']
  have hgroup : w.valueGroup = v.valueGroup := by
    have h := valueGroup_eq_zpowers_of_units_and_uniformizer B Kur Γ w πB hpB
      (Valuation.IsRankOneDiscrete.generator v) hwunit (hπmap ▸ hwπ.trans hπ.val)
    exact h.trans (Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup v)
  exact ⟨w, hres, huniq, hgroup⟩
private theorem discrete_uniformizer_of_valueGroup_eq
    (K L Γ : Type*) [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K L] (v : Valuation K Γ) [v.IsRankOneDiscrete]
    (w : Valuation L Γ) (hres : w.comap (algebraMap K L) = v)
    (hgroup : w.valueGroup = v.valueGroup) (π : K) (hπ : v.IsUniformizer π) :
    ∃ hw : w.IsRankOneDiscrete, letI := hw; w.IsUniformizer (algebraMap K L π) := by
  have hw : w.IsRankOneDiscrete := ⟨by
    obtain ⟨γ, hγ, hlt⟩ := Valuation.IsRankOneDiscrete.exists_generator_lt_one v
    exact ⟨γ, hγ.trans hgroup.symm, hlt⟩⟩
  let := hw
  refine ⟨hw, ?_⟩
  change w (algebraMap K L π) = (Valuation.IsRankOneDiscrete.generator w : Γ)
  rw [← Valuation.comap_apply, hres, hπ.val]
  congr 1
  exact LinearOrderedCommGroup.Subgroup.genLTOne_unique_of_zpowers_eq
    (Valuation.IsRankOneDiscrete.generator_lt_one v)
    (Valuation.IsRankOneDiscrete.generator_lt_one w)
    ((Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup v).trans
      (hgroup.symm.trans (Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup w).symm))

/-- **The valuation of the maximal unramified extension.** Let `K` be complete for the
rank-one discrete valuation `v`, let `π` be a uniformizer, and let `Ks` be a separable
closure of `K`. The maximal unramified subextension of `Ks/K` relative to the valuation
ring of `v` admits a unique valuation extending `v`. Its value group equals that of `v`,
it is rank-one discrete, and the image of `π` is a uniformizer.

Completeness is for the uniform structure induced by `v`, expressed using `WithVal v`.
Extension and uniqueness use exact restriction in the common ordered value codomain `Γ`,
fixing the normalization; value groups are compared as subgroups of `Γˣ`.

Sources: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
book draft of 2022-05-26, §1.3.2, p. 24; J. S. Milne, *Algebraic Number Theory*,
v3.08 (2020), Theorem 7.38, p. 123, and footnote 10, p. 127,
https://www.jmilne.org/math/CourseNotes/ANT.pdf. -/
public theorem maximalUnramifiedSubextension_valuation
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := maximalUnramifiedSubextension v.valuationSubring K Ks
    ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      (∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w) ∧
      w.valueGroup = v.valueGroup ∧
      ∃ hw : w.IsRankOneDiscrete,
        letI := hw
        w.IsUniformizer (algebraMap K Kur π) := by
  let Kur := maximalUnramifiedSubextension v.valuationSubring K Ks
  obtain ⟨w, hres, huniq, hgroup⟩ := valuation_extension K Ks Γ v π hπ
  exact ⟨w, hres, huniq, hgroup,
    discrete_uniformizer_of_valueGroup_eq K Kur Γ v w hres hgroup π hπ⟩

end IntermediateField
