/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.GroupTheory.GroupGrowthFreeAndSubgroups

@[expose] public section

open MeasureTheory Function
open scoped Pointwise ENNReal

namespace MathlibExtTest.GroupTheory.GroupGrowthFreeAndSubgroups

open Group.Generators

/-- The free generating family of `FreeGroup (Fin 2)`. -/
private def F₂gens : Group.Generators (FreeGroup (Fin 2)) (Fin 2) :=
  ofFreeGroupHom (MonoidHom.id _) Function.surjective_id

/-! ### Free groups -/

-- The free group on two generators does not have polynomial growth.
example : ¬ F₂gens.HasPolynomialGrowth :=
  FreeGroup.not_hasPolynomialGrowth (a := (0 : Fin 2)) (b := 1) (by decide) _

-- Its balls of radius `L n` contain at least `2 ^ n` elements.
example : ∃ L : ℕ, ∀ n, 2 ^ n ≤ F₂gens.growth (L * n) := by
  obtain ⟨L, hL⟩ :=
    two_pow_le_growth_mul_of_injective_freeGroup F₂gens (f := MonoidHom.id _)
      Function.injective_id
  exact ⟨L, fun n => hL n (finite_wordLength_le _ _)⟩

-- Free groups on three generators, with any generating family, do not have polynomial growth.
example {ι : Type*} (P : Group.Generators (FreeGroup (Fin 3)) ι) : ¬ P.HasPolynomialGrowth :=
  FreeGroup.not_hasPolynomialGrowth (a := (0 : Fin 3)) (b := 1) (by decide) P

-- `ℤ` has polynomial growth, so the free group on two generators does not embed in it.
example (f : FreeGroup (Fin 2) →* Multiplicative ℤ) : ¬ Function.Injective f := fun hf =>
  not_hasPolynomialGrowth_of_injective_freeGroup intGenerators hf
    hasPolynomialGrowth_intGenerators

/-! ### Injective homomorphisms and subgroups -/

/-- Doubling, `k ↦ 2k`, on `ℤ` written multiplicatively. -/
private def double : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom 2

private theorem double_injective : Function.Injective double := by
  intro a b h
  apply Multiplicative.toAdd.injective
  have h' := congrArg Multiplicative.toAdd h
  simp only [double, powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h'
  omega

-- A degree-`d` bound for `ℤ` gives a degree-`d` bound for its source along the doubling map.
example {C d : ℕ} (h : ∀ n, intGenerators.growth n ≤ C * (n + 1) ^ d) :
    ∃ C' : ℕ, ∀ n, intGenerators.growth n ≤ C' * (n + 1) ^ d :=
  exists_growth_le_of_injective intGenerators intGenerators double_injective
    (finite_wordLength_le _) h

-- Polynomial growth passes along the doubling map, which is not a subgroup inclusion.
example : intGenerators.HasPolynomialGrowth :=
  hasPolynomialGrowth_intGenerators.of_injective intGenerators double_injective

-- A finitely generated subgroup of the infinite cyclic group has polynomial growth.
example {κ : Type*} [Finite κ] {H : Subgroup (Multiplicative ℤ)} (Q : Group.Generators H κ) :
    Q.HasPolynomialGrowth :=
  hasPolynomialGrowth_intGenerators.subgroup Q

/-! ### The counting criterion: `ℤ` acting on `ℝ` by translations -/

/-- `ℤ`, written multiplicatively, acting on `ℝ` by integer translations. -/
@[instance_reducible]
private noncomputable def translation : MulAction (Multiplicative ℤ) ℝ :=
  MulAction.compHom ℝ (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ))

attribute [local instance] translation

private theorem translation_smul (g : Multiplicative ℤ) (x : ℝ) :
    g • x = ((Multiplicative.toAdd g : ℤ) : ℝ) + x :=
  rfl

private theorem translation_smul_fun (g : Multiplicative ℤ) :
    (g • · : ℝ → ℝ) = fun x => ((Multiplicative.toAdd g : ℤ) : ℝ) + x :=
  rfl

private theorem measurableConstSMul_translation : MeasurableConstSMul (Multiplicative ℤ) ℝ :=
  ⟨fun g => by rw [translation_smul_fun]; exact measurable_const_add _⟩

attribute [local instance] measurableConstSMul_translation

private theorem smulInvariantMeasure_translation :
    SMulInvariantMeasure (Multiplicative ℤ) ℝ volume :=
  ⟨fun g s _ => by rw [translation_smul_fun]; exact measure_preimage_add volume _ s⟩

attribute [local instance] smulInvariantMeasure_translation

private theorem smul_Ico (g : Multiplicative ℤ) :
    g • Set.Ico (0 : ℝ) 1 =
      Set.Ico ((Multiplicative.toAdd g : ℤ) : ℝ) (((Multiplicative.toAdd g : ℤ) : ℝ) + 1) := by
  rw [← Set.image_smul, translation_smul_fun, Set.image_const_add_Ico, add_zero]

-- The translates of `[0, 1)` by `ℤ` tile `ℝ`, so the criterion recovers polynomial growth of
-- `ℤ`, with the ball of radius `n` placing its translates inside `[-n, n + 1)`.
example : intGenerators.HasPolynomialGrowth := by
  refine hasPolynomialGrowth_of_disjoint_smul (X := ℝ) (μ := volume) intGenerators
    (B := Set.Ico 0 1) measurableSet_Ico (by simp) (C := 2) (d := 1) ?_ (fun n => ?_)
  · intro g h hgh
    simp only [onFun, smul_Ico]
    refine Set.disjoint_left.mpr fun x hg hh => hgh ?_
    apply Multiplicative.toAdd.injective
    have h1 : ⌊x⌋ = Multiplicative.toAdd g := Int.floor_eq_iff.mpr hg
    have h2 : ⌊x⌋ = Multiplicative.toAdd h := Int.floor_eq_iff.mpr hh
    exact h1.symm.trans h2
  · have hsub : (⋃ g ∈ {g : Multiplicative ℤ | intGenerators.wordLength g ≤ n},
        g • Set.Ico (0 : ℝ) 1) ⊆ Set.Ico (-(n : ℝ)) (n + 1) := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, smul_Ico] at hx
      obtain ⟨g, hg, hx1, hx2⟩ := hx
      rw [← ofAdd_toAdd g, wordLength_intGenerators] at hg
      have hk : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ n := by
        rw [← Int.cast_abs]
        exact_mod_cast (Int.abs_eq_natAbs _ ▸ Int.ofNat_le.mpr hg)
      rw [abs_le] at hk
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ico, pow_one]
    calc ENNReal.ofReal ((n : ℝ) + 1 - -(n : ℝ)) ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ((2 : NNReal) : ℝ≥0∞) * ((n : ℝ≥0∞) + 1) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num [ENNReal.ofReal_add]

-- The same criterion with the counting measure on `ℤ` and `B = {1}`.
example : intGenerators.HasPolynomialGrowth := by
  refine hasPolynomialGrowth_of_disjoint_smul (X := Multiplicative ℤ) (μ := Measure.count)
    intGenerators (B := {1}) (MeasurableSet.singleton 1) (by simp) (C := 2) (d := 1)
    (fun g h hgh => by simpa [onFun, Set.disjoint_singleton] using hgh) (fun n => ?_)
  have hU : (⋃ g ∈ {g : Multiplicative ℤ | intGenerators.wordLength g ≤ n}, g • {1}) =
      {g : Multiplicative ℤ | intGenerators.wordLength g ≤ n} := by
    ext x; simp
  have hfin : Finite {g : Multiplicative ℤ | intGenerators.wordLength g ≤ n} :=
    finite_wordLength_le intGenerators n
  have hgrowth : intGenerators.growth n ≤ 2 * (n + 1) := by
    have hinj : Function.Injective
        (fun g : {g : Multiplicative ℤ // intGenerators.wordLength g ≤ n} =>
          (⟨(Multiplicative.toAdd g.1 + n).toNat, by
            have h := g.2
            rw [← ofAdd_toAdd g.1, wordLength_intGenerators] at h
            omega⟩ : Fin (2 * n + 1))) := by
      intro a b hab
      have ha := a.2
      have hb := b.2
      rw [← ofAdd_toAdd a.1, wordLength_intGenerators] at ha
      rw [← ofAdd_toAdd b.1, wordLength_intGenerators] at hb
      simp only [Fin.mk.injEq] at hab
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      omega
    calc intGenerators.growth n ≤ Nat.card (Fin (2 * n + 1)) :=
          Nat.card_le_card_of_injective _ hinj
      _ ≤ 2 * (n + 1) := by rw [Nat.card_fin]; omega
  have hcount : Measure.count {g : Multiplicative ℤ | intGenerators.wordLength g ≤ n} =
      (intGenerators.growth n : ℝ≥0∞) := by
    rw [Measure.count_apply (Set.toFinite _).measurableSet,
      ← (Set.toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq]
    rfl
  rw [hU, hcount, pow_one]
  exact_mod_cast hgrowth

end MathlibExtTest.GroupTheory.GroupGrowthFreeAndSubgroups
