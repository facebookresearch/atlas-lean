/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBasisDigits
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff
import Mathlib.Data.Finsupp.Lex

/-! # Tests for the criterion for one Zeckendorf collection to contain another

The collection `basisDigits` of zero and the basis digits is compared with the collection
`withTwo` that also contains two copies of the first basis digit. The criterion gives
`basisDigits ⊆ withTwo` and rules out `withTwo ⊆ basisDigits`.
-/

namespace MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff

open MetaMathlibExt

private theorem asc_iff {x y : ℕ →₀ ℕ} : AscLexLT x y ↔ toColex x < toColex y := by
  simp only [AscLexLT, Finsupp.Colex.lt_iff, ofColex_toColex, and_comm]

-- Consecutive values of a strictly increasing enumeration are immediate predecessors.
private theorem pred_range {f : ℕ → ℕ →₀ ℕ} (hf : StrictMono (toColex ∘ f)) (k : ℕ) :
    IsImmediatePredecessor (Set.range f) (f (k + 1)) (f k) := by
  refine ⟨⟨k, rfl⟩, asc_iff.mpr (hf k.lt_succ_self), ?_⟩
  rintro _ ⟨j, rfl⟩ hj
  rcases (Nat.lt_succ_iff.mp (hf.lt_iff_lt.mp (asc_iff.mp hj))).eq_or_lt with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (asc_iff.mpr (hf h))

-- The range of a strictly increasing enumeration starting at zero, containing the basis digits
-- and following the carry rule at each step, is a Zeckendorf collection.
private theorem isZeckendorfCollection_range {f : ℕ → ℕ →₀ ℕ} (hf : StrictMono (toColex ∘ f))
    (h0 : f 0 = 0) (hsingle : ∀ i, Finsupp.single i 1 ∈ Set.range f)
    (hstep : ∀ n, f (n + 1) ≠ Finsupp.single 0 1 + f n → ∃ m, 1 ≤ m ∧ ∃ k,
      f (k + 1) = Finsupp.single m 1 ∧ (f n).filter (· < m) = f k ∧
        f (n + 1) = Finsupp.single m 1 + (f n).filter (m ≤ ·)) :
    IsZeckendorfCollection (Set.range f) := by
  refine ⟨⟨0, h0⟩, hsingle, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ((Set.finite_Iio n).image f).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, hf.lt_iff_lt.mp (asc_iff.mp hj), rfl⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨⟨k, rfl⟩, hnk, hmin⟩ hne
    have hk : k = n + 1 := by
      have h1 : n < k := hf.lt_iff_lt.mp (asc_iff.mp hnk)
      rcases hmin _ ⟨n + 1, rfl⟩ (asc_iff.mpr (hf n.lt_succ_self)) with he | hlt
      · exact (hf.injective (congrArg toColex he)).symm
      · have := hf.lt_iff_lt.mp (asc_iff.mp hlt)
        omega
    subst hk
    obtain ⟨m, hm, k, hk, hfk, he⟩ := hstep n hne
    exact ⟨m, hm, by rw [hfk, ← hk]; exact pred_range hf k, he⟩

/-- The collection of zero and the basis digits. -/
private noncomputable abbrev basisDigits : Set (ℕ →₀ ℕ) :=
  insert 0 (Set.range fun i : ℕ => Finsupp.single i 1)

/-- Enumeration of zero, the first basis digit, two copies of it, and the later basis digits. -/
private noncomputable def enum : ℕ → ℕ →₀ ℕ
  | 0 => 0
  | 1 => Finsupp.single 0 1
  | 2 => Finsupp.single 0 2
  | n + 3 => Finsupp.single (n + 1) 1

/-- The collection of zero, the basis digits and two copies of the first basis digit. -/
private noncomputable abbrev withTwo : Set (ℕ →₀ ℕ) := Set.range enum

private theorem enum_strictMono : StrictMono (toColex ∘ enum) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => exact asc_iff.mp ⟨0, by simp [enum], fun j hj => by simp [enum, hj.ne']⟩
  | 1 => exact asc_iff.mp ⟨0, by simp [enum], fun j hj => by simp [enum, hj.ne']⟩
  | 2 =>
    exact asc_iff.mp ⟨1, by simp [enum], fun j hj => by
      simp [enum, show j ≠ 0 by omega, show j ≠ 1 by omega]⟩
  | n + 3 => exact Finsupp.Colex.single_lt_iff.mpr (by omega)

private theorem isZeckendorfCollection_withTwo : IsZeckendorfCollection withTwo := by
  refine isZeckendorfCollection_range enum_strictMono rfl (fun i => ?_) fun n hne => ?_
  · cases i with
    | zero => exact ⟨1, rfl⟩
    | succ i => exact ⟨i + 3, rfl⟩
  · match n with
    | 0 => exact (hne (by simp [enum])).elim
    | 1 => exact (hne (by simp [enum, ← Finsupp.single_add])).elim
    | 2 =>
      refine ⟨1, le_rfl, 2, rfl, ?_, ?_⟩
      · simp [enum, Finsupp.filter_single_of_pos]
      · simp [enum, Finsupp.filter_single_of_neg]
    | n + 3 =>
      refine ⟨n + 2, by omega, n + 3, rfl, ?_, ?_⟩
      · simp [enum, Finsupp.filter_single_of_pos]
      · simp [enum, Finsupp.filter_single_of_neg]

/-- Predecessors of the basis digits in `withTwo`: two copies of the first basis digit below the
second one, and the previous basis digit below each later one. -/
private noncomputable def predTwo (m : ℕ) : ℕ →₀ ℕ :=
  if m = 1 then Finsupp.single 0 2 else Finsupp.single (m - 1) 1

private theorem predTwo_spec (m : ℕ) (hm : 1 ≤ m) :
    IsImmediatePredecessor withTwo (Finsupp.single m 1) (predTwo m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  cases k with
  | zero => exact pred_range enum_strictMono 2
  | succ k =>
    simp only [predTwo, show k + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    exact pred_range enum_strictMono (k + 3)

-- Positive case: the predecessors `single (m - 1) 1` of the basis digits in `basisDigits` are
-- basis digits, so they lie in every Zeckendorf collection, here in `withTwo`.
example : basisDigits ⊆ withTwo := by
  obtain ⟨h0, hpred⟩ := isZeckendorfCollection_zero_insert_range_single_one
  refine (zeckendorfCollection_subset_iff isZeckendorfCollection_withTwo h0
    (fun m => Finsupp.single (m - 1) 1) fun m hm => ?_).mpr fun m _ => ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simpa using hpred k
  · exact isZeckendorfCollection_withTwo.2.1 _

-- Negative case: the predecessor `single 0 2` of the second basis digit in `withTwo` is not in
-- `basisDigits`, so `withTwo` is not contained in `basisDigits`.
example : ¬ withTwo ⊆ basisDigits := by
  rw [zeckendorfCollection_subset_iff isZeckendorfCollection_zero_insert_range_single_one.1
    isZeckendorfCollection_withTwo predTwo predTwo_spec]
  intro h
  have h1 := h 1 le_rfl
  simp [predTwo, Finsupp.single_eq_single_iff] at h1

end MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff
