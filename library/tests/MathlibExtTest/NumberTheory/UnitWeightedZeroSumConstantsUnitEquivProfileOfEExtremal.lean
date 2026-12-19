/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal
import Mathlib.Data.ZMod.Basic

/-!
# Tests for extremal unit-weighted profiles

Every sequence with no unit-weighted zero-sum subsequence of the extremal length inherits
the profile forced by `unitEquiv_profile_of_eExtremal`: modulo two, four and eight such a
sequence has exactly one unit; modulo four it has an odd number of entries equal to `2`,
and modulo eight an odd number of entries equal to `4`. Each corollary applies the theorem
and transfers the counts along the unit equivalence and the permutation.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

namespace MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal

private theorem unit_preserved_of_equiv {M : Type*} [Monoid M] (c b y x : M)
    (hc : IsUnit c) (hb : IsUnit b) (h : c * y = b * x) :
    IsUnit y ↔ IsUnit x := by
  have h1 := IsUnit.mul_left_iff hc (b := y)
  have h2 := IsUnit.mul_left_iff hb (b := x)
  rw [h] at h1
  exact h1.symm.trans h2

private theorem top_preserved (a b t z : ZMod 4) (ha : IsUnit a) (hb : IsUnit b)
    (h : a * t = b * z) : t = 2 ↔ z = 2 := by
  revert a b t z
  decide

private theorem four_preserved (a b t z : ZMod 8) (ha : IsUnit a) (hb : IsUnit b)
    (h : a * t = b * z) : t = 4 ↔ z = 4 := by
  revert a b t z
  decide

private theorem card_filter_perm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (σ i)).card = (Finset.univ.filter P).card := by
  classical
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

private theorem char_two : ∀ t : ZMod 2, IsUnit t ↔ t = 1 := by
  decide

private theorem char_four (t : ZMod 4) (h : t = 0 ∨ ∃ i < 2, t = 2 ^ i) :
    IsUnit t ↔ t = 1 := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · decide
  · have hib : i = 0 ∨ i = 1 := by omega
    rcases hib with rfl | rfl <;> decide

private theorem char_eight (t : ZMod 8) (h : t = 0 ∨ ∃ i < 3, t = 2 ^ i) :
    IsUnit t ↔ t = 1 := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · decide
  · have hib : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hib with rfl | rfl | rfl <;> decide

open scoped Classical in
public theorem exactly_one_unit_mod_two (x : Fin 2 → ZMod 2)
    (hx : ¬ ∃ I : Finset (Fin 2), I.card = 2 ∧ ∃ a : Fin 2 → ZMod 2,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0) :
    (Finset.univ.filter fun j => IsUnit (x j)).card = 1 := by
  have hresult := MetaMathlibExt.unitEquiv_profile_of_eExtremal (r := 1)
    (by decide) x hx
  simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at hresult
  obtain ⟨y, ⟨_, htop, _⟩, c, hc, σ, b, hb, he⟩ := hresult
  change Fin 2 → ZMod 2 at y
  change Equiv.Perm (Fin 2) at σ
  change Fin 2 → ZMod 2 at b
  change ZMod 2 at c
  have htop' : Odd (Finset.univ.filter fun j => y j = 1).card := by
    simpa using htop
  have hle : (Finset.univ.filter fun j => y j = 1).card ≤ 2 := by
    simpa using Finset.card_filter_le (s := Finset.univ) (fun j => y j = 1)
  have hy1 : (Finset.univ.filter fun j => y j = 1).card = 1 := by
    obtain ⟨k, hk⟩ := htop'
    omega
  have hun : ∀ j, IsUnit (y j) ↔ y j = 1 := fun j => char_two _
  have hunit : ∀ i, IsUnit (x i) ↔ IsUnit (y (σ i)) :=
    fun i => (unit_preserved_of_equiv c (b i) _ _ hc (hb i) (he i)).symm
  have hcard : (Finset.univ.filter fun j => IsUnit (x j)).card = 1 := by
    calc (Finset.univ.filter fun j => IsUnit (x j)).card
        = (Finset.univ.filter fun j => IsUnit (y (σ j))).card := by simp only [hunit]
      _ = (Finset.univ.filter fun j => IsUnit (y j)).card :=
          card_filter_perm σ (fun j => IsUnit (y j))
      _ = 1 := by simpa only [hun] using hy1
  exact (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans hcard

open scoped Classical in
public theorem exactly_one_unit_and_odd_twos_mod_four (x : Fin 5 → ZMod 4)
    (hx : ¬ ∃ I : Finset (Fin 5), I.card = 4 ∧ ∃ a : Fin 5 → ZMod 4,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0) :
    (Finset.univ.filter fun j => IsUnit (x j)).card = 1 ∧
      Odd (Finset.univ.filter fun j => x j = 2).card := by
  have hresult := MetaMathlibExt.unitEquiv_profile_of_eExtremal (r := 2)
    (by decide) x hx
  simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at hresult
  obtain ⟨y, ⟨hlow, htop, hmem⟩, c, hc, σ, b, hb, he⟩ := hresult
  change Fin 5 → ZMod 4 at y
  change Equiv.Perm (Fin 5) at σ
  change Fin 5 → ZMod 4 at b
  change ZMod 4 at c
  have h1 : (Finset.univ.filter fun j => y j = 1).card = 1 := by
    simpa using hlow 0 (by decide)
  have htop' : Odd (Finset.univ.filter fun j => y j = 2).card := by
    simpa using htop
  have hun : ∀ j, IsUnit (y j) ↔ y j = 1 := fun j => char_four _ (hmem j)
  have hunit : ∀ i, IsUnit (x i) ↔ IsUnit (y (σ i)) :=
    fun i => (unit_preserved_of_equiv c (b i) _ _ hc (hb i) (he i)).symm
  have ht : ∀ i, y (σ i) = 2 ↔ x i = 2 :=
    fun i => top_preserved c (b i) _ _ hc (hb i) (he i)
  have hcard : (Finset.univ.filter fun j => IsUnit (x j)).card = 1 := by
    calc (Finset.univ.filter fun j => IsUnit (x j)).card
        = (Finset.univ.filter fun j => IsUnit (y (σ j))).card := by simp only [hunit]
      _ = (Finset.univ.filter fun j => IsUnit (y j)).card :=
          card_filter_perm σ (fun j => IsUnit (y j))
      _ = 1 := by simpa only [hun] using h1
  have hodd : Odd (Finset.univ.filter fun j => x j = 2).card := by
    have h2card : (Finset.univ.filter fun j => x j = 2).card =
        (Finset.univ.filter fun j => y j = 2).card := by
      calc (Finset.univ.filter fun j => x j = 2).card
          = (Finset.univ.filter fun j => y (σ j) = 2).card := by simp only [ht]
        _ = (Finset.univ.filter fun j => y j = 2).card :=
            card_filter_perm σ (fun j => y j = 2)
    rw [h2card]
    exact htop'
  exact ⟨(congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans hcard, hodd⟩

open scoped Classical in
public theorem exactly_one_unit_and_odd_fours_mod_eight (x : Fin 10 → ZMod 8)
    (hx : ¬ ∃ I : Finset (Fin 10), I.card = 8 ∧ ∃ a : Fin 10 → ZMod 8,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0) :
    (Finset.univ.filter fun j => IsUnit (x j)).card = 1 ∧
      Odd (Finset.univ.filter fun j => x j = 4).card := by
  have hresult := MetaMathlibExt.unitEquiv_profile_of_eExtremal (r := 3)
    (by decide) x hx
  simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at hresult
  obtain ⟨y, ⟨hlow, htop, hmem⟩, c, hc, σ, b, hb, he⟩ := hresult
  change Fin 10 → ZMod 8 at y
  change Equiv.Perm (Fin 10) at σ
  change Fin 10 → ZMod 8 at b
  change ZMod 8 at c
  have h1 : (Finset.univ.filter fun j => y j = 1).card = 1 := by
    simpa using hlow 0 (by decide)
  have htop' : Odd (Finset.univ.filter fun j => y j = 4).card := by
    have hpow : (2 ^ 2 : ZMod 8) = 4 := by decide
    simpa only [hpow] using htop
  have hun : ∀ j, IsUnit (y j) ↔ y j = 1 := fun j => char_eight _ (hmem j)
  have hunit : ∀ i, IsUnit (x i) ↔ IsUnit (y (σ i)) :=
    fun i => (unit_preserved_of_equiv c (b i) _ _ hc (hb i) (he i)).symm
  have hfour : ∀ i, y (σ i) = 4 ↔ x i = 4 :=
    fun i => four_preserved c (b i) _ _ hc (hb i) (he i)
  have hcard : (Finset.univ.filter fun j => IsUnit (x j)).card = 1 := by
    calc (Finset.univ.filter fun j => IsUnit (x j)).card
        = (Finset.univ.filter fun j => IsUnit (y (σ j))).card := by simp only [hunit]
      _ = (Finset.univ.filter fun j => IsUnit (y j)).card :=
          card_filter_perm σ (fun j => IsUnit (y j))
      _ = 1 := by simpa only [hun] using h1
  have hodd : Odd (Finset.univ.filter fun j => x j = 4).card := by
    have h4card : (Finset.univ.filter fun j => x j = 4).card =
        (Finset.univ.filter fun j => y j = 4).card := by
      calc (Finset.univ.filter fun j => x j = 4).card
          = (Finset.univ.filter fun j => y (σ j) = 4).card := by simp only [hfour]
        _ = (Finset.univ.filter fun j => y j = 4).card :=
            card_filter_perm σ (fun j => y j = 4)
    rw [h4card]
    exact htop'
  exact ⟨(congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans hcard, hodd⟩

end MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal
