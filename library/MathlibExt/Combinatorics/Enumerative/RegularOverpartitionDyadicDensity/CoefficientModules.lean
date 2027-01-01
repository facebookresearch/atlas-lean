/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.TraceRemoval
public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.DiscriminantRatio

/-!
# Additive groups of convergent expansions

Use a common coefficient module over a finite algebra for the initial terms of a trace
recurrence. Multiplication by series over that algebra preserves the resulting group.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane PowerSeries

local notation "𝕢" => Function.Periodic.qParam

variable {O : Subalgebra ℤ ℂ} {M : ℕ} [NeZero M]

/-- Functions given on the upper half-plane by a convergent series of period `M`
with coefficients in the `O`-submodule `B`. -/
@[expose] public noncomputable def expansionGroup (M : ℕ) (B : Submodule O ℂ) :
    AddSubgroup (ℍ → ℂ) where
  carrier := {f | ∃ P : PowerSeries ℂ, (∀ i, coeff i P ∈ B) ∧ ∀ z : ℍ,
    HasSum (fun n => coeff n P * 𝕢 M z ^ n) (f z)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨P, hp, hP⟩ ⟨Q, hq, hQ⟩
    refine ⟨P + Q, fun i => ?_, fun z => ?_⟩
    · rw [map_add]
      exact B.add_mem (hp i) (hq i)
    · simpa only [map_add, add_mul, Pi.add_apply] using (hP z).add (hQ z)
  neg_mem' := by
    rintro f ⟨P, hp, hP⟩
    refine ⟨-P, fun i => ?_, fun z => ?_⟩
    · rw [map_neg]
      exact B.neg_mem (hp i)
    · simpa only [map_neg, neg_mul, Pi.neg_apply] using (hP z).neg

/-- For a positive natural period `M`, multiplication by any everywhere convergent series
over `O` of that period preserves the expansion group for every `O`-submodule `B`.
This uses `ModularCurve.hasSum_qParam_mul`. -/
public theorem expansionGroup_mul (B : Submodule O ℂ) (P : PowerSeries O) (u : ℍ → ℂ)
    (hP : ∀ z : ℍ, HasSum (fun n => coeff n (PowerSeries.map (algebraMap O ℂ) P) *
      𝕢 M z ^ n) (u z)) (x : ℍ → ℂ) (hx : x ∈ expansionGroup M B) :
    u * x ∈ expansionGroup M B := by
  obtain ⟨Q, hq, hQ⟩ := hx
  have hh : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  refine ⟨PowerSeries.map (algebraMap O ℂ) P * Q, fun i => ?_,
    ModularCurve.hasSum_qParam_mul M hh _ _ u x hP hQ⟩
  rw [coeff_mul]
  refine B.sum_mem fun t _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact B.smul_mem _ (hq _)

/-- For a finite family of functions with convergent width-one expansions, suppose
each series has coefficients in a finitely generated ℤ-submodule of ℂ. For every
positive natural period `M` and subalgebra `O` finite over ℤ, there is a common
`O`-submodule, still finite over ℤ, whose period-`M` expansion group contains them all. -/
public theorem common_expansionGroup (M : ℕ) [NeZero M] (O : Subalgebra ℤ ℂ)
    [Module.Finite ℤ O] {ι : Type*} [Finite ι] (f : ι → ℍ → ℂ)
    (hf : ∀ i, ∃ (P : PowerSeries ℂ) (A : Submodule ℤ ℂ), A.FG ∧
      (∀ n, coeff n P ∈ A) ∧ ∀ z : ℍ, HasSum (fun n => coeff n P * 𝕢 1 z ^ n) (f i z)) :
    ∃ B : Submodule O ℂ, (B.restrictScalars ℤ).FG ∧ ∀ i, f i ∈ expansionGroup M B := by
  choose P A hA hcoef hs using hf
  let B := Submodule.span O (↑(⨆ i, A i) : Set ℂ)
  have hB : B.FG := (Submodule.fg_iSup A hA).span
  refine ⟨B, hB.restrictScalars, fun i => ⟨expand M (NeZero.ne _) (P i), fun n => ?_,
    sums_widen (hs i)⟩⟩
  rw [coeff_expand]
  split
  · exact Submodule.subset_span (Submodule.mem_iSup_of_mem i (hcoef i _))
  · exact B.zero_mem

/-- For a positive integral period `M` and an `O`-submodule `B` finite over ℤ, the
coefficients at width one of any convergent expansion representing a sufficiently
large power of two times a member of the expansion group lie in a single additive
subgroup containing no odd integers. -/
public theorem expansionGroup_even (M : ℕ) [NeZero M] (B : Submodule O ℂ)
    (hB : (B.restrictScalars ℤ).FG) :
    ∃ e : ℕ, ∀ m ≥ e, ∃ A : AddSubgroup ℂ, (∀ t : ℤ, (t : ℂ) ∈ A → 2 ∣ t) ∧
      ∀ (P : PowerSeries ℂ) (x : ℍ → ℂ), x ∈ expansionGroup M B →
        (∀ z : ℍ, HasSum (fun n => coeff n P * 𝕢 1 z ^ n) ((2 : ℂ) ^ m * x z)) →
        ∀ n, coeff n P ∈ A := by
  obtain ⟨e, he⟩ := two_dvd_int_of_mem_pow_mul _ hB
  refine ⟨e, fun m hm => ⟨B.toAddSubgroup.map (AddMonoidHom.mulLeft ((2 : ℂ) ^ m)), ?_, ?_⟩⟩
  · rintro t ⟨y, hy, hty⟩
    exact he m hm t y hy hty.symm
  rintro P x ⟨Q, hq, hQ⟩ hP n
  have hh : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have heq : expand M (NeZero.ne _) P = C ((2 : ℂ) ^ m) * Q := by
    refine sums_unique hh (f := fun z => 2 ^ m * x z) (sums_widen hP) (fun z => ?_)
    refine ((hQ z).mul_left _).congr_fun fun i => ?_
    rw [coeff_C_mul, mul_assoc]
  rw [← coeff_expand_mul M (NeZero.ne M), heq, coeff_C_mul]
  exact ⟨_, hq _, rfl⟩

end MetaMathlibExt.RegularOverpartitionDyadicDensity
