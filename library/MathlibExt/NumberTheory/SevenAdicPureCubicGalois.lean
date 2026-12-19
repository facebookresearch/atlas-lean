/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.NumberTheory.CyclotomicThreeRootsFiveSevenAdic
import MathlibExt.NumberTheory.RealCubeRootTwoEmbeddingsAutomorphisms
import MathlibExt.NumberTheory.SevenAdicCubicLines
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The two Galois behaviors of the pure cubic of radicand two

Modulo seven, 2 is not a cube, while 2 is a simple root of the third cyclotomic
polynomial. Thus the local cubic stays a field but acquires the missing conjugates.
Over the rationals the abstract root field embeds in the reals, which have only one
cube root of a given number.
-/

namespace MathlibExt.NumberTheory
open Polynomial AdjoinRoot

local instance sapcgInst1 : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Two is not a cube in `ℚ_[7]`: its cube class is nontrivial in main's classification.
private lemma noCube (x : ℚ_[7]) : x^3≠2 := by
  intro h
  obtain ⟨⟨c, -, ker, -, two, -⟩, -⟩ :=
    MetaMathlibExt.the_four_cyclic_cubic_extensions_of_the_seven_adic_field
  have x0 : x≠0 := by rintro rfl; norm_num at h
  have mem : Units.mk0 (2:ℚ_[7]) (by norm_num) ∈ c.ker :=
    ker ▸ ⟨Units.mk0 x x0, Units.ext (by simpa using h)⟩
  rw [MonoidHom.mem_ker, two] at mem
  exact absurd (congrArg (fun v => v.2.toAdd) mem) (by decide)
-- The root of the third cyclotomic polynomial lifting `2`, from main's
-- `cyclotomic_three_roots_five_seven_adic`.
private lemma third : ∃ z : ℤ_[7], PadicInt.toZMod z=2 ∧ IsPrimitiveRoot (z:ℚ_[7]) 3 := by
  obtain ⟨-, z, _, -, hz, -, -, -, all⟩ :=
    MetaMathlibExt.cyclotomic_three_roots_five_seven_adic
  have modz : PadicInt.toZMod z=2 := by
    have k : z-2 ∈ RingHom.ker (PadicInt.toZModPow (p := 7) 1) := by
      rw [RingHom.mem_ker, map_sub, hz, map_ofNat, sub_self]
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at k
    rwa [map_ofNat] at k
  have zq : (z:ℚ_[7])^2+z+1=0 := by
    have b : z^2+z+1=0 := (all z).mpr (Or.inl rfl)
    exact congrArg (fun t : ℤ_[7] ↦ (t:ℚ_[7])) b
  refine ⟨z,modz,IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime
    (by linear_combination ((z:ℚ_[7])-1)*zq) ?_)⟩
  intro e; have ez : z=1 := Subtype.ext e; rw [ez,map_one] at modz; contradiction

/-- **The pure cubic of radicand two is Galois over the seven-adics but not over the rationals.**
The polynomial $X^3-2$ is irreducible over both fields, so each quotient is a cubic
field. A primitive cube root of unity lifts the class of $2$ modulo seven; the local
root field is a splitting field, whereas the rational root field is not Galois.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 11,
Example 11.21, p. 7, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf>.
This is the contrast between the two root fields, not the subsequent global-base change. -/
public theorem seven_adic_pure_cubic_galois :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let f (F : Type) [Field F] : F[X] := (X^3-C (2:F))
    ∃ (h : Irreducible (f ℚ)) (k : Irreducible (f ℚ_[7])),
      letI : Fact (Irreducible (f ℚ)) := ⟨h⟩
      letI : Fact (Irreducible (f ℚ_[7])) := ⟨k⟩
      (¬IsGalois ℚ (AdjoinRoot (f ℚ))) ∧ IsGalois ℚ_[7] (AdjoinRoot (f ℚ_[7])) ∧
      (f ℚ_[7]).IsSplittingField ℚ_[7] (AdjoinRoot (f ℚ_[7])) ∧
      ∃ z : ℤ_[7], PadicInt.toZMod z=2 ∧ IsPrimitiveRoot (z:ℚ_[7]) 3 := by
  intro f
  have k : Irreducible (f ℚ_[7]) := irreducible_X_pow_sub_C_of_prime Nat.prime_three noCube
  have h : Irreducible (f ℚ) := irreducible_X_pow_sub_C_of_prime Nat.prime_three (fun x hx ↦
    noCube (x:ℚ_[7]) (by exact_mod_cast hx))
  let : Fact (Irreducible (f ℚ)) := ⟨h⟩; let : Fact (Irreducible (f ℚ_[7])) := ⟨k⟩
  obtain ⟨z,modz,hz⟩ := third
  have roots : (primitiveRoots 3 ℚ_[7]).Nonempty := ⟨z,(mem_primitiveRoots (by decide)).mpr hz⟩
  let sp : (f ℚ_[7]).IsSplittingField ℚ_[7] (AdjoinRoot (f ℚ_[7])) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C roots k
  refine ⟨h,k,?_,isGalois_of_isSplittingField_X_pow_sub_C roots k _,sp,z,modz,hz⟩
  -- Not Galois: transport main's non-normality of the real cube-root field.
  intro gal
  let u := (2:ℝ)^(1/3:ℝ)
  have hu : u^3=2 := by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  have hroot : aeval u (f ℚ)=0 := by simp [f,hu]
  have hmon : (f ℚ).Monic := monic_X_pow_sub_C _ (by decide)
  have hm : f ℚ=minpoly ℚ u := minpoly.eq_of_irreducible_of_monic h hroot hmon
  let e : AdjoinRoot (f ℚ) ≃ₐ[ℚ] IntermediateField.adjoin ℚ {u} :=
    (AdjoinRoot.algEquivOfEq ℚ _ _ hm).trans
      (IntermediateField.adjoinRootEquivAdjoin ℚ ⟨f ℚ,hmon,hroot⟩)
  exact (MetaMathlibExt.real_cube_root_two_embeddings_automorphisms u hu).2.2.2
    (e.transfer_galois.mp gal).to_normal

end MathlibExt.NumberTheory
