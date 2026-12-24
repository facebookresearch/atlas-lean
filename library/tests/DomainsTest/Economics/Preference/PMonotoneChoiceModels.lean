/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.PMonotoneChoiceModels
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic.NormNum

/-!
# Tests for random utility and tremble models

On `Bool`, with the preference `first` that ranks `true` above `false` and the distribution
`pairMass` on menus that puts all its mass on the menu of both alternatives:
* the noise `noise A x ω = ω (A, x)`, with independent coordinates uniform on the unit interval,
  satisfies the hypotheses of the random utility clause, which is therefore not vacuous, and the
  clause compares the two frequencies on the menu of both alternatives;
* the perfect and the proper tremble models with tremble probability `1/4` choose `true` from that
  menu with frequency `3/4` and `false` with frequency `1/4`, and `first` is a swaps preference of
  both collections.
-/

namespace DomainsTest.Economics.Preference.PMonotoneChoiceModels

open MathlibExt.Order MathlibExt.Economics.Preference.SwapsIndex MeasureTheory ProbabilityTheory

-- The preference that ranks `true` above `false`.
def first : StrictTotalOrder Bool where
  lt x y := x = true ∧ y = false
  irrefl x h := by cases x <;> simp_all
  trans h1 h2 := ⟨h1.1, h2.2⟩
  total {x y} h := by cases x <;> cases y <;> simp_all

-- All the mass on the menu of both alternatives.
noncomputable def pairMass (A : Finset Bool) : ℝ := if A = {true, false} then 1 else 0

theorem pairMass_nonneg : ∀ A, 0 ≤ pairMass A := fun A => by
  unfold pairMass
  split_ifs <;> norm_num

theorem pairMass_sum : ∑ A, pairMass A = 1 := by
  rw [Finset.sum_eq_single ({true, false} : Finset Bool)]
  · simp [pairMass]
  · intro B _ hB
    simp [pairMass, hB]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pairMass_small : ∀ A : Finset Bool, A.card < 2 → pairMass A = 0 := by
  intro A hA
  have hne : A ≠ {true, false} := by
    rintro rfl
    exact absurd hA (by decide)
  simp [pairMass, hne]

-- The only menu that contains both alternatives is the menu of both.
private theorem filter_pair :
    (Finset.univ.filter fun A : Finset Bool => {true, false} ⊆ A) = {{true, false}} := by
  decide

/-! ### Random utility -/

-- One coordinate for each menu and alternative, uniform on the unit interval.
noncomputable def noise (A : Finset Bool) (x : Bool) (ω : Finset Bool × Bool → unitInterval) :
    ℝ :=
  ω (A, x)

theorem measurable_noise (A : Finset Bool) (x : Bool) : Measurable (noise A x) :=
  measurable_subtype_coe.comp (measurable_pi_apply _)

theorem iIndepFun_noise (A : Finset Bool) :
    iIndepFun (fun i : A => noise A i) (volume : Measure (Finset Bool × Bool → unitInterval)) := by
  have h := iIndepFun_pi (μ := fun _ : Finset Bool × Bool => (volume : Measure unitInterval))
    (X := fun _ (t : unitInterval) => (t : ℝ)) fun _ => measurable_subtype_coe.aemeasurable
  rw [← volume_pi] at h
  exact h.precomp (g := fun i : A => (A, (i : Bool)))
    fun i j hij => Subtype.ext (congrArg Prod.snd hij)

-- Every coordinate has the uniform law on the unit interval, seen in the reals.
theorem map_noise (A : Finset Bool) (x : Bool) :
    (volume : Measure (Finset Bool × Bool → unitInterval)).map (noise A x) =
      (volume : Measure unitInterval).map Subtype.val := by
  rw [show noise A x = Subtype.val ∘ Function.eval (A, x) from rfl,
    ← Measure.map_map measurable_subtype_coe (measurable_pi_apply _), volume_pi,
    (measurePreserving_eval (fun _ => (volume : Measure unitInterval)) (A, x)).map_eq]

theorem identDistrib_noise (A : Finset Bool) (x y : Bool) :
    IdentDistrib (noise A x) (noise A y) volume volume :=
  ⟨(measurable_noise A x).aemeasurable, (measurable_noise A y).aemeasurable,
    by rw [map_noise, map_noise]⟩

theorem nullSingletonClass_noise (A : Finset Bool) (x : Bool) :
    NullSingletonClass
      ((volume : Measure (Finset Bool × Bool → unitInterval)).map (noise A x)) := by
  rw [map_noise]
  refine ⟨fun t => ?_⟩
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton t)]
  exact (Set.subsingleton_singleton.preimage Subtype.val_injective).measure_zero _

-- The utility that ranks `true` above `false`.
def util (b : Bool) : ℝ := if b then 1 else 0

theorem util_lt : ∀ x y, first.lt x y → util y < util x := by
  rintro x y ⟨rfl, rfl⟩
  norm_num [util]

theorem randomUtility_example : ∃ f : Collection Bool,
    (∀ A, ∀ a ∈ A, f.freq A a = pairMass A *
      ((volume : Measure (Finset Bool × Bool → unitInterval))
        {ω | ∀ z ∈ A, z ≠ a → util z + noise A z ω < util a + noise A a ω}).toReal) ∧
    f.freq {true, false} false ≤ f.freq {true, false} true := by
  obtain ⟨f, hf, hmono⟩ := (pMonotone_randomUtility_trembles first pairMass pairMass_nonneg
    pairMass_sum pairMass_small).1 util util_lt volume noise
    (fun A x _ => measurable_noise A x) iIndepFun_noise (fun A x _ y _ => identDistrib_noise A x y)
    (fun A x _ => nullSingletonClass_noise A x)
  refine ⟨f, hf, ?_⟩
  have h := hmono true false ⟨rfl, rfl⟩
  rwa [filter_pair, Finset.sum_singleton, Finset.sum_singleton] at h

/-! ### Trembles -/

open Classical in
-- In the menu of both alternatives, nothing is ranked above `true`, and `true` above `false`.
private theorem rank_true :
    (({true, false} : Finset Bool).filter fun z => first.lt z true).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z - ⟨-, h⟩
  exact Bool.noConfusion h

open Classical in
private theorem rank_false :
    (({true, false} : Finset Bool).filter fun z => first.lt z false).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨true, Finset.ext fun z => ?_⟩
  cases z <;> simp [first]

private theorem card_pair : ({true, false} : Finset Bool).card = 2 := by decide

theorem perfect_example : ∃ f : Collection Bool, f.freq {true, false} true = 3 / 4 ∧
    f.freq {true, false} false = 1 / 4 ∧ f.IsPMonotone first ∧ f.IsSwapsPreference first := by
  obtain ⟨f, hf, hmono⟩ := (pMonotone_randomUtility_trembles.{0, 0} first pairMass
    pairMass_nonneg pairMass_sum pairMass_small).2.1 (fun _ => 1 / 4)
    fun _ => ⟨by norm_num, by norm_num⟩
  refine ⟨f, ?_, ?_, hmono, (Collection.isSwapsPreference_of_isPMonotone hmono).1⟩
  · rw [hf _ true (by simp), rank_true]
    norm_num [pairMass]
  · rw [hf _ false (by simp), rank_false, card_pair]
    norm_num [pairMass]

theorem proper_example : ∃ f : Collection Bool, f.freq {true, false} true = 3 / 4 ∧
    f.freq {true, false} false = 1 / 4 ∧ f.IsPMonotone first ∧ f.IsSwapsPreference first := by
  obtain ⟨f, hf, hmono⟩ := (pMonotone_randomUtility_trembles.{0, 0} first pairMass
    pairMass_nonneg pairMass_sum pairMass_small).2.2 (fun _ => 1 / 4)
    fun _ => ⟨by norm_num, by norm_num⟩
  refine ⟨f, ?_, ?_, hmono, (Collection.isSwapsPreference_of_isPMonotone hmono).1⟩
  · rw [hf _ true (by simp), rank_true, card_pair]
    norm_num [pairMass]
  · rw [hf _ false (by simp), rank_false, card_pair]
    norm_num [pairMass]

end DomainsTest.Economics.Preference.PMonotoneChoiceModels
