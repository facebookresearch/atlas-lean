/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonsplit row with zero chain differential

The quotient from ZMod 4 to ZMod 2 gives a short exact sequence with its
kernel as the first term. At every chain degree use that coefficient row,
with zero chain differential and doubling as B only from degree one to two.
The coefficient quotient has no linear section, and it kills every
middle-term element annihilated by doubling.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MixedBClosedLiftModFourRow

/-- Doubling on an integer module. -/
def twice (M : ModuleCat ℤ) : M ⟶ M := (𝟙 M) + (𝟙 M)

/-- The constant chain complex with zero differential. -/
def zeroComplex (M : ModuleCat ℤ) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => M) (fun _ => 0) (by intro n; simp)

/-- Every component of the constant chain differential is zero. -/
@[simp]
lemma zeroComplex_d (M : ModuleCat ℤ) (i j : ℕ) : (zeroComplex M).d i j = 0 := by
  simp [zeroComplex, ChainComplex.of.d]

/-- The mixed operator is doubling only from degree one to degree two. -/
def mixedOperator (M : ModuleCat ℤ) (n : ℕ) :
    (zeroComplex M).X n ⟶ (zeroComplex M).X (n + 1) :=
  if n = 1 then twice M else 0

/-- The mixed complex used in the nonsplit coefficient row. -/
def mixed (M : ModuleCat ℤ) : MixedComplex (ModuleCat ℤ) where
  underlying := zeroComplex M
  B := mixedOperator M
  B_sq n := by
    by_cases hn : n = 1
    · subst n
      simp only [mixedOperator, if_true, show (1 + 1 : ℕ) ≠ 1 by decide,
        if_false, comp_zero]
    · simp only [mixedOperator, if_neg hn, zero_comp]
  B_b_zero := by simp only [zeroComplex_d, comp_zero]
  anticomm n := by simp only [zeroComplex_d, comp_zero, zero_comp, add_zero]

/-- The chain differential of the mixed control vanishes in all degrees. -/
lemma mixed_d (M : ModuleCat ℤ) (i j : ℕ) : (mixed M).underlying.d i j = 0 :=
  zeroComplex_d M i j

/-- The degree-one mixed operator is doubling. -/
@[simp]
lemma mixed_B_one (M : ModuleCat ℤ) : (mixed M).B 1 = twice M := by
  simp only [mixed, mixedOperator, if_true]

/-- A coefficient map gives a constant chain map. -/
def zeroMap {M N : ModuleCat ℤ} (f : M ⟶ N) : zeroComplex M ⟶ zeroComplex N where
  f _ := f
  comm' i j hij := by simp only [zeroComplex_d, comp_zero, zero_comp]

/-- Coefficient maps commute with the chosen doubling operator. -/
def mixedMap {M N : ModuleCat ℤ} (f : M ⟶ N) : mixed M ⟶ mixed N where
  underlying := zeroMap f
  comm_B' n := by
    by_cases hn : n = 1
    · simp only [mixed, mixedOperator, if_pos hn, zeroMap, twice,
        Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp]
    · simp only [mixed, mixedOperator, if_neg hn, zeroMap, comp_zero, zero_comp]

/-- The concrete coefficient construction is functorial. -/
def coefficientFunctor : ModuleCat ℤ ⥤ MixedComplex (ModuleCat ℤ) where
  obj := mixed
  map := mixedMap
  map_id M := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  map_comp f g := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- The constant mixed coefficient construction preserves sums of coefficient maps. -/
instance coefficientFunctor_additive : coefficientFunctor.Additive where
  map_add f g := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- The middle coefficient module. -/
abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 4)

/-- The third coefficient module. -/
abbrev W : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The quotient reducing a residue modulo four to a residue modulo two. -/
def quotient : V ⟶ W :=
  ModuleCat.ofHom
    ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap)

/-- The coefficient quotient sends one to one. -/
@[simp]
lemma quotient_one : quotient (1 : ZMod 4) = (1 : ZMod 2) := by
  change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 1 = 1
  exact map_one _

/-- The coefficient quotient is surjective. -/
lemma quotient_surjective : Function.Surjective quotient := by
  intro w
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective w
  refine ⟨(z : ZMod 4), ?_⟩
  change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (z : ZMod 4) = w
  rw [map_intCast, hz]

/-- Doubling-annihilated middle coefficients have zero quotient. -/
lemma quotient_kills_double_kernel (x : ZMod 4) (hx : x + x = 0) :
    quotient x = 0 := by
  fin_cases x <;> norm_num [quotient, ZMod.castHom] at *

/-- The quotient has no integer-linear section. -/
lemma quotient_no_section : ¬ ∃ s : W ⟶ V, s ≫ quotient = 𝟙 W := by
  rintro ⟨s, hs⟩
  have hx : s (1 : ZMod 2) + s (1 : ZMod 2) = 0 := by
    rw [← map_add]
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h, map_zero]
  have hq := quotient_kills_double_kernel (s (1 : ZMod 2)) hx
  have hone := congrArg (fun f : W ⟶ W => f (1 : ZMod 2)) hs
  change quotient (s (1 : ZMod 2)) = (1 : ZMod 2) at hone
  rw [hq] at hone
  norm_num at hone

/-- The coefficient short complex uses the kernel of the quotient. -/
abbrev coefficientRow : ShortComplex (ModuleCat ℤ) := quotient.hom.shortComplexKer

/-- The coefficient row is short exact. -/
lemma coefficientRow_shortExact : coefficientRow.ShortExact :=
  LinearMap.shortExact_shortComplexKer quotient_surjective

/-- The coefficient short exact row is nonsplit. -/
lemma coefficientRow_not_split : ¬ Nonempty coefficientRow.Splitting := by
  rintro ⟨s⟩
  exact quotient_no_section ⟨s.s, s.s_g⟩

/-- The mixed row retains the nonsplit coefficient maps in every degree. -/
abbrev mixedRow : ShortComplex (MixedComplex (ModuleCat ℤ)) :=
  coefficientRow.map coefficientFunctor

/-- The underlying chain row is short exact in every degree. -/
lemma mixedRow_shortExact :
    (mixedRow.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  change coefficientRow.ShortExact
  exact coefficientRow_shortExact

/-- The degree-one coefficient quotient kills the kernel of the mixed operator. -/
lemma middle_B_kernel_quotient :
    kernel.ι ((mixed V).B 1) ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f => f x) (kernel.condition ((mixed V).B 1))
  change twice V (kernel.ι ((mixed V).B 1) x) = 0 at h
  change quotient (kernel.ι ((mixed V).B 1) x) = 0
  exact quotient_kills_double_kernel _ h

/-- The third coefficient B operator vanishes. -/
lemma third_B_one_zero : (mixed W).B 1 = 0 := by
  rw [mixed_B_one]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  fin_cases x <;> decide

end MixedBClosedLiftModFourRow
