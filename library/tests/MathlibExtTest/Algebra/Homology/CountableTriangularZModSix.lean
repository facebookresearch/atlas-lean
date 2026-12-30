/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Nilpotent.Defs
public import MathlibExt.Algebra.Homology.LowerTriangularPiCriterion
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# A countable triangular automorphism on integer six-torsion products

The product of copies of ℤ/6 has a lower shift defined by its native product
projections. Identity plus twice this shift is an automorphism by the
lower-triangular product criterion. On the original all-ones input, its inverse
has coordinates 1, 5, 3, repeating periodically. The same map acts in every
integer degree of a complex with zero differential.

The perturbation is not nilpotent: on the basis input at coordinate 0, its kth
power has coordinate k equal to 2^k, which remains nonzero modulo 3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CountableTriangularZModSix

/-- The nonflat original integer coefficient module. -/
abbrev coefficient : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)

/-- The free integer input object. -/
abbrev integers : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The native countable family of original six-torsion coefficients. -/
abbrev family : ℕ → ModuleCat.{0} ℤ := fun _ => coefficient

/-- The actual categorical countable product. -/
abbrev P : ModuleCat.{0} ℤ := ∏ᶜ family

/-- The original integer coefficient map, through the native full forgetful functor. -/
def unitCoefficient : integers ⟶ coefficient :=
  (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).preimage
    (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 6)))

/-- Forgetting the original module map recovers the integer quotient function. -/
theorem unitCoefficient_apply (z : ℤ) : unitCoefficient z = (z : ZMod 6) := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let g : F.obj integers ⟶ F.obj coefficient :=
    AddCommGrpCat.ofHom (Int.castAddHom (ZMod 6))
  have hg : F.map unitCoefficient = g := by
    change F.map (F.preimage g) = g
    exact F.map_preimage g
  have hz := ConcreteCategory.congr_hom hg z
  change unitCoefficient.hom z = (z : ZMod 6) at hz
  exact hz

/-- The coefficient module is nonflat: regular integer 6 kills its nonzero class 1. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  intro hf
  letI := hf
  have hr : IsSMulRegular (ZMod 6) (6 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero (by decide : (6 : ℤ) ≠ 0))
  have h6 : (6 : ℤ) • (1 : ZMod 6) = (6 : ℤ) • (0 : ZMod 6) := by decide
  exact (by decide : (1 : ZMod 6) ≠ 0) (hr h6)

/-- The all-ones input is defined before applying any triangular inverse. -/
def allOnes : integers ⟶ P := Pi.lift fun _ => unitCoefficient

/-- The basis input at coordinate zero. -/
def basisZero : integers ⟶ P := Pi.lift fun n => if n = 0 then unitCoefficient else 0

/-- Each projection of the original all-ones input is the integer coefficient map. -/
@[reassoc]
theorem allOnes_π (n : ℕ) : allOnes ≫ Pi.π family n = unitCoefficient :=
  Pi.lift_comp_π _ _

/-- The zeroth projection of the original basis input is the same coefficient map. -/
@[reassoc]
theorem basisZero_π_zero : basisZero ≫ Pi.π family 0 = unitCoefficient := by
  rw [basisZero, Pi.lift_comp_π, if_pos rfl]

/-- The lower shift has zero first row and the preceding projection in each later row. -/
def lowerShift : P ⟶ P := Pi.lift fun n => match n with
  | 0 => 0
  | n + 1 => Pi.π family n

/-- The first native product row of the actual lower shift is zero. -/
@[reassoc]
theorem lowerShift_π_zero : lowerShift ≫ Pi.π family 0 = 0 := Pi.lift_comp_π _ _

/-- Each later native product row is the preceding projection. -/
@[reassoc]
theorem lowerShift_π_succ (n : ℕ) : lowerShift ≫ Pi.π family (n + 1) = Pi.π family n :=
  Pi.lift_comp_π _ _

/-- The actual integer perturbation, using the native endomorphism wrapper. -/
def N : End P := End.of ((2 : ℕ) • lowerShift)

/-- The original countable triangular map. -/
def Φ : P ⟶ P := 𝟙 P + N.asHom

/-- The perturbation's first native product row is zero. -/
@[reassoc]
theorem N_π_zero : N.asHom ≫ Pi.π family 0 = 0 := by
  change ((2 : ℕ) • lowerShift) ≫ Pi.π family 0 = 0
  rw [Preadditive.nsmul_comp, lowerShift_π_zero, smul_zero]

/-- The perturbation's later row is twice the preceding projection. -/
@[reassoc]
theorem N_π_succ (n : ℕ) : N.asHom ≫ Pi.π family (n + 1) = (2 : ℕ) • Pi.π family n := by
  change ((2 : ℕ) • lowerShift) ≫ Pi.π family (n + 1) = _
  rw [Preadditive.nsmul_comp, lowerShift_π_succ]

/-- The original triangular map retains its first projection. -/
@[reassoc]
theorem Φ_π_zero : Φ ≫ Pi.π family 0 = Pi.π family 0 := by
  rw [Φ, Preadditive.add_comp, Category.id_comp, N_π_zero, add_zero]

/-- The original triangular map has only one earlier nonzero entry in each later row. -/
@[reassoc]
theorem Φ_π_succ (n : ℕ) :
    Φ ≫ Pi.π family (n + 1) = Pi.π family (n + 1) + (2 : ℕ) • Pi.π family n := by
  rw [Φ, Preadditive.add_comp, Category.id_comp, N_π_succ]

/-- The kth perturbation power detects the actual coefficient 2^k in coordinate k. -/
@[reassoc]
theorem basisZero_N_pow_π (k : ℕ) :
    basisZero ≫ (N ^ k).asHom ≫ Pi.π family k = (2 ^ k : ℕ) • unitCoefficient := by
  induction k with
  | zero =>
    simpa only [pow_zero, End.one_asHom, Category.comp_id, Category.id_comp, one_smul]
      using basisZero_π_zero
  | succ k hk =>
    calc
      _ = basisZero ≫ (N ^ k).asHom ≫ (N.asHom ≫ Pi.π family (k + 1)) := by
        rw [pow_succ', End.mul_asHom, Category.assoc]
      _ = basisZero ≫ (N ^ k).asHom ≫ ((2 : ℕ) • Pi.π family k) := by rw [N_π_succ]
      _ = (2 : ℕ) • (basisZero ≫ (N ^ k).asHom ≫ Pi.π family k) := by
        rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul]
      _ = (2 : ℕ) • ((2 ^ k : ℕ) • unitCoefficient) := by rw [hk]
      _ = _ := by simp only [smul_smul, pow_succ']

/-- Reduction to three-torsion detects every positive power of the original coefficient2. -/
def residueThree : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

/-- The actual perturbation is not nilpotent, despite its finite lower rows. -/
theorem N_not_nilpotent : ¬ IsNilpotent N := by
  rintro ⟨k, hk⟩
  have hp := basisZero_N_pow_π k
  rw [hk] at hp
  change basisZero ≫ (0 : P ⟶ P) ≫ Pi.π family k = (2 ^ k : ℕ) • unitCoefficient at hp
  simp only [comp_zero, zero_comp] at hp
  have hv := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hp
  change (0 : ZMod 6) = (2 ^ k : ℕ) • unitCoefficient (1 : ℤ) at hv
  rw [unitCoefficient_apply] at hv
  have h6 : (0 : ZMod 6) = (2 : ZMod 6) ^ k := by
    simpa only [Int.cast_one, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] using hv
  have h3 : (0 : ZMod 3) = (2 : ZMod 3) ^ k := by
    simpa only [map_zero, map_pow, map_ofNat] using
      congrArg (fun x : ZMod 6 => residueThree x) h6
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact pow_ne_zero k (by decide : (2 : ZMod 3) ≠ 0) h3.symm

/-- The actual periodic coefficient pattern for a preimage of the all-ones input. -/
def periodicCoefficient (n : ℕ) : ℕ := if n % 3 = 0 then 1 else if n % 3 = 1 then 5 else 3

/-- The periodic preimage is formed through the native product lift. -/
def periodicPreimage : integers ⟶ P :=
  Pi.lift fun n => periodicCoefficient n • unitCoefficient

/-- The original integer coefficient map is killed by scalar six. -/
theorem unitCoefficient_six_smul : (6 : ℕ) • unitCoefficient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (6 : ℕ) • unitCoefficient z = (0 : ZMod 6)
  rw [unitCoefficient_apply, nsmul_eq_mul, ZMod.natCast_self 6, zero_mul]

/-- Each periodic row solves the actual triangular row equation modulo six. -/
theorem periodicCoefficient_row (n : ℕ) :
    periodicCoefficient (n + 1) • unitCoefficient +
        (2 : ℕ) • (periodicCoefficient n • unitCoefficient) = unitCoefficient := by
  have h7 : (7 : ℕ) • unitCoefficient = unitCoefficient := by
    change (6 + 1 : ℕ) • unitCoefficient = unitCoefficient
    rw [add_nsmul, unitCoefficient_six_smul, one_nsmul, zero_add]
  have h13 : (13 : ℕ) • unitCoefficient = unitCoefficient := by
    change (2 * 6 + 1 : ℕ) • unitCoefficient = unitCoefficient
    rw [add_nsmul, mul_smul, unitCoefficient_six_smul, smul_zero, one_nsmul, zero_add]
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have hh := Nat.mod_lt n (by decide : 0 < 3)
    omega
  have hc : periodicCoefficient (n + 1) + 2 * periodicCoefficient n = 7 ∨
      periodicCoefficient (n + 1) + 2 * periodicCoefficient n = 13 := by
    rcases hn with hn | hn | hn <;> norm_num [periodicCoefficient, Nat.add_mod, hn]
  rw [smul_smul, ← add_nsmul]
  rcases hc with hc | hc
  · rw [hc, h7]
  · rw [hc, h13]

/-- The native product map sends the explicit periodic preimage to the original all-ones input. -/
theorem periodicPreimage_comp_Φ : periodicPreimage ≫ Φ = allOnes := by
  apply Pi.hom_ext
  intro n
  cases n with
  | zero =>
    simp only [Category.assoc, Φ_π_zero, periodicPreimage, Pi.lift_comp_π,
      periodicCoefficient, Nat.zero_mod, ite_true, one_smul, allOnes_π]
  | succ n =>
    calc
      _ = periodicPreimage ≫ (Pi.π family (n + 1) + (2 : ℕ) • Pi.π family n) := by
        rw [Category.assoc, Φ_π_succ]
      _ = periodicCoefficient (n + 1) • unitCoefficient +
          (2 : ℕ) • (periodicCoefficient n • unitCoefficient) := by
        rw [Preadditive.comp_add, Preadditive.comp_nsmul,
          periodicPreimage, Pi.lift_comp_π, Pi.lift_comp_π]
      _ = unitCoefficient := periodicCoefficient_row n
      _ = _ := (allOnes_π (n + 1)).symm

/-- The original diagonal entries are identities on the six-torsion module. -/
def diagonal (n : ℕ) : family n ≅ family n := Iso.refl _

/-- The only off-diagonal entry is twice the immediately preceding coordinate. -/
def lowerEntry : ∀ n, (k : Fin n) → family k.val ⟶ family n
  | 0, k => Fin.elim0 k
  | n + 1, k => if k = Fin.last n then (2 : ℕ) • 𝟙 coefficient else 0

/-- The finite earlier-row sum is the actual doubled preceding projection. -/
theorem lowerEntry_sum (n : ℕ) :
    (∑ k : Fin (n + 1), Pi.π family k.val ≫ lowerEntry (n + 1) k) =
      (2 : ℕ) • Pi.π family n := by
  classical
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [lowerEntry, ite_true, Preadditive.comp_nsmul, Category.comp_id, Fin.val_last]
  · intro k hk hne
    simp only [lowerEntry, if_neg hne, comp_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- The native projections give the full original lower-triangular row equation. -/
theorem Φ_rows (n : ℕ) : Φ ≫ Pi.π family n = Pi.π family n ≫ (diagonal n).hom +
    ∑ k : Fin n, Pi.π family k.val ≫ lowerEntry n k := by
  cases n with
  | zero => simpa [diagonal] using Φ_π_zero
  | succ n =>
    simpa only [diagonal, Iso.refl_hom, Category.comp_id, lowerEntry_sum] using Φ_π_succ n

/-- The original countable product occurs in every integer degree with zero differential. -/
def productComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := P
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [comp_zero]

/-- The actual original triangular map acts in every integer complex degree. -/
def complexMap : productComplex ⟶ productComplex where
  f _ := Φ
  comm' _ _ _ := by
    change Φ ≫ (0 : P ⟶ P) = (0 : P ⟶ P) ≫ Φ
    simp only [comp_zero, zero_comp]

/-- The general arbitrary-shape criterion earns invertibility of the original complex map. -/
theorem complexMap_isIso : IsIso complexMap := by
  apply HomologicalComplex.isIso_of_lowerTriangular_pi_rows complexMap
    (fun _ => family) (fun _ => family) (fun _ => Iso.refl P) (fun _ => Iso.refl P)
    (fun _ n => diagonal n) (fun _ n => lowerEntry n)
  intro i n
  change Φ ≫ (𝟙 P) ≫ Pi.π family n =
    (𝟙 P) ≫ (Pi.π family n ≫ (diagonal n).hom +
      ∑ k : Fin n, Pi.π family k.val ≫ lowerEntry n k)
  simpa only [Category.id_comp] using Φ_rows n

/-- The actual native core isomorphism on these specific diagonal and earlier-row entries. -/
def triangularIso : P ≅ P := Pi.lowerTriangularIso family family diagonal lowerEntry

/-- The core's prescribed forward map is the original identity-plus-shift morphism. -/
theorem triangularIso_hom_eq : triangularIso.hom = Φ := by
  apply Pi.hom_ext
  intro n
  simpa only [triangularIso, Pi.lowerTriangularIso_hom_π] using (Φ_rows n).symm

/-- The explicit periodic preimage is the actual core inverse applied to the original input. -/
theorem periodicPreimage_eq_inverse : periodicPreimage = allOnes ≫ triangularIso.inv := by
  apply (Iso.eq_comp_inv triangularIso).mpr
  rw [triangularIso_hom_eq]
  exact periodicPreimage_comp_Φ

/-- The original all-ones input under the actual recursively earned core inverse. -/
def inverseInput : P := triangularIso.inv (allOnes (1 : ℤ))

/-- Native product projections compute every inverse coordinate using the periodic preimage. -/
theorem inverseInput_π (n : ℕ) :
    Pi.π family n inverseInput = periodicCoefficient n • (1 : ZMod 6) := by
  have hi := congrArg (fun f : integers ⟶ P => Pi.π family n (f (1 : ℤ)))
    periodicPreimage_eq_inverse
  have hp := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ))
    (Pi.lift_comp_π (fun j => periodicCoefficient j • unitCoefficient) n)
  change Pi.π family n (periodicPreimage (1 : ℤ)) =
    periodicCoefficient n • unitCoefficient (1 : ℤ) at hp
  change Pi.π family n (periodicPreimage (1 : ℤ)) = Pi.π family n inverseInput at hi
  rw [← hi]
  have hu : unitCoefficient (1 : ℤ) = (1 : ZMod 6) := by
    simpa only [Int.cast_one] using unitCoefficient_apply (1 : ℤ)
  rw [hu] at hp
  exact hp

/-- The actual inverse on the original input has the three coordinates 1, 5, 3. -/
theorem inverseInput_first_three :
    Pi.π family 0 inverseInput = 1 ∧ Pi.π family 1 inverseInput = 5 ∧
      Pi.π family 2 inverseInput = 3 := by
  constructor
  · rw [inverseInput_π]
    norm_num [periodicCoefficient, nsmul_eq_mul]
  · constructor
    · rw [inverseInput_π]
      norm_num [periodicCoefficient, nsmul_eq_mul]
    · rw [inverseInput_π]
      norm_num [periodicCoefficient, nsmul_eq_mul]

end MathlibExtTest.CountableTriangularZModSix
