/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Codex
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Ring.Rat

/-!
# The additive quotient of the p-adic integers by the integers

The quotient is divisible. An infinite-order class extends to an injective
homomorphism from the rationals.
-/

@[expose] public section

open CategoryTheory

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The image of the integer cast in the additive group of p-adic integers. -/
noncomputable def integerCastRange : AddSubgroup ℤ_[p] :=
  (Int.castAddHom (ℤ_[p])).range

/-- The additive quotient of the p-adic integers by the integers. -/
abbrev IntegerAdditiveQuotient := ℤ_[p] ⧸ integerCastRange p

/-- The quotient map from the p-adic integers modulo the integers. -/
noncomputable def integerQuotientMap : ℤ_[p] →+ IntegerAdditiveQuotient p :=
  QuotientAddGroup.mk' (integerCastRange p)

/-- Every class has a representative among the p-adic integers. -/
theorem integerQuotientMap_surjective : Function.Surjective (integerQuotientMap p) :=
  QuotientAddGroup.mk'_surjective (integerCastRange p)

/-- A p-adic integer represents zero exactly when it is an integer. -/
theorem integerQuotientMap_eq_zero_iff (y : ℤ_[p]) :
    integerQuotientMap p y = 0 ↔ ∃ z : ℤ, (z : ℤ_[p]) = y := by
  exact QuotientAddGroup.eq_zero_iff (N := integerCastRange p) y

/-- The quotient map kills integer casts. -/
@[simp]
theorem integerQuotientMap_intCast (z : ℤ) : integerQuotientMap p (z : ℤ_[p]) = 0 :=
  (integerQuotientMap_eq_zero_iff p _).mpr ⟨z, rfl⟩

/-- The quotient map kills natural casts. -/
@[simp]
theorem integerQuotientMap_natCast (z : ℕ) : integerQuotientMap p (z : ℤ_[p]) = 0 := by
  simpa only [Int.cast_natCast] using integerQuotientMap_intCast p (z : ℤ)

/-- Every quotient class has a p-adic representative with zero residue modulo p to a
prescribed power. -/
theorem exists_integerQuotientMap_eq_and_toZModPow_eq_zero
    (x : IntegerAdditiveQuotient p) (n : ℕ) :
    ∃ y : ℤ_[p], integerQuotientMap p y = x ∧ toZModPow n y = 0 := by
  obtain ⟨y, hy⟩ := integerQuotientMap_surjective p x
  refine ⟨y - (y.appr n : ℤ_[p]), ?_, ?_⟩
  · rw [map_sub, integerQuotientMap_natCast, sub_zero, hy]
  · have h : y - (y.appr n : ℤ_[p]) ∈ RingHom.ker (toZModPow (p := p) n) := by
      rw [ker_toZModPow]
      exact appr_spec n y
    exact RingHom.mem_ker.mp h

/-- Subtracting an integer approximation to the desired precision allows division by any
nonzero integer in the quotient. -/
theorem integerAdditiveQuotient_zsmul_surjective {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (fun x : IntegerAdditiveQuotient p => n • x) := by
  intro x
  obtain ⟨y, hy⟩ := integerQuotientMap_surjective p x
  let a : ℤ_[p] := n
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr hn
  let k := a.valuation
  let u := unitCoeff ha
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (appr_spec k y)
  let w : ℤ_[p] := (↑(u⁻¹) : ℤ_[p]) * z
  have hmul : a * w = y - (y.appr k : ℤ_[p]) := by
    calc
      a * w = ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) * ((↑(u⁻¹) : ℤ_[p]) * z) :=
        congrArg (fun v : ℤ_[p] => v * w) (unitCoeff_spec ha)
      _ = ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) * ((p : ℤ_[p]) ^ k * z) := by
        ac_rfl
      _ = (p : ℤ_[p]) ^ k * z := by simp
      _ = y - (y.appr k : ℤ_[p]) := hz.symm
  have hScalarMap : integerQuotientMap p (n • w) = n • integerQuotientMap p w :=
    map_zsmul (integerQuotientMap p) n w
  have hScalarRing : n • w = a * w := zsmul_eq_mul w n
  refine ⟨integerQuotientMap p w, ?_⟩
  calc
    n • integerQuotientMap p w = integerQuotientMap p (n • w) := hScalarMap.symm
    _ = integerQuotientMap p (a * w) := congrArg (integerQuotientMap p) hScalarRing
    _ = x := by rw [hmul, map_sub, integerQuotientMap_natCast, sub_zero, hy]

/-- A class of infinite order in the quotient is the image of one under an injective
additive homomorphism from the rationals. -/
theorem exists_ratEmbedding_of_nonTorsion
    (b : IntegerAdditiveQuotient p) (hb : ∀ n : ℤ, n ≠ 0 → n • b ≠ 0) :
    ∃ α : ℚ →+ IntegerAdditiveQuotient p, Function.Injective α ∧ α 1 = b := by
  let D := IntegerAdditiveQuotient p
  let : DivisibleBy D ℤ :=
    divisibleByOfSMulRightSurj D ℤ (fun {_} hn => integerAdditiveQuotient_zsmul_surjective p hn)
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ :=
    AddCommGrpCat.ofHom (Int.castAddHom ℚ)
  let g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of D :=
    AddCommGrpCat.ofHom (zmultiplesHom D b)
  let : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr
    (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))
  let e := Injective.factorThru g f
  let α : ℚ →+ D := e.hom
  have hα (n : ℤ) : α (n : ℚ) = n • b := by
    exact congrArg (fun k : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of D => k.hom n)
      (Injective.comp_factorThru g f)
  refine ⟨α, (injective_iff_map_eq_zero α).mpr ?_, ?_⟩
  · intro x hx
    by_contra hne
    have hnum : (x.num : ℚ) = (x.den : ℤ) • x := by
      rw [zsmul_eq_mul, Int.cast_natCast]
      exact (Rat.den_mul_eq_num x).symm
    apply hb x.num (Rat.num_ne_zero.mpr hne)
    calc
      x.num • b = α (x.num : ℚ) := (hα x.num).symm
      _ = α ((x.den : ℤ) • x) := congrArg α hnum
      _ = 0 := by rw [map_zsmul, hx, smul_zero]
  · simpa only [Int.cast_one, one_zsmul] using hα 1

end PadicInt
