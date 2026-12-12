/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-!
# A rational point of order eight and its four halves
-/

namespace WeierstrassCurve
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open IntermediateField
open scoped IntermediateField
private instance halfElevenPrime : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private instance halfThirteenPrime : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private abbrev model : WeierstrassCurve ℤ :=
  ⟨0, 337, 0, 20736, 0⟩

private noncomputable abbrev E :=
  model⁄ℚ

private lemma eqn {K : Type*} [Field K] (x y : K) :
    (model⁄K).Equation x y ↔ y ^ 2 = x * (x + 81) * (x + 256) := by
  change (model.map (Int.castRingHom K)).toAffine.Equation x y ↔ _
  rw [Affine.equation_iff]; dsimp [model, WeierstrassCurve.map]; push_cast
  constructor <;> intro h <;> linear_combination h

private lemma ns (x y : ℚ) (h : y ^ 2 = x * (x + 81) * (x + 256)) : E.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (W := E)
        (by
          change (model.map (Int.castRingHom ℚ)).Δ ≠ 0; rw [map_Δ]
          change (model.Δ : ℚ) ≠ 0; exact_mod_cast (by decide +kernel : model.Δ ≠ 0))).mp
    ((eqn ..).mpr h)

private noncomputable abbrev pt (x y : ℚ) (h : y ^ 2 = x * (x + 81) * (x + 256)) :
    E.Point :=
  .some _ _ (ns _ _ h)

private noncomputable abbrev P : E.Point :=
  pt 864 30240 (by norm_num)

private noncomputable abbrev Q : E.Point :=
  pt 144 3600 (by norm_num)

private noncomputable abbrev T : E.Point :=
  pt 0 0 (by norm_num)

private noncomputable abbrev S : E.Point :=
  pt (-81) 0 (by norm_num)

private lemma twice : 2 • P = Q ∧ 2 • Q = T ∧ 2 • T = 0 ∧ 2 • S = 0 := by
  simp only [two_nsmul]; refine ⟨?_, ?_, ?_, ?_⟩
  · unfold P Q pt
    rw [add_self_of_Y_ne (by norm_num [E, model, Affine.negY, WeierstrassCurve.map]),
      some.injEq]
    norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY, E,
      model, WeierstrassCurve.map]
  · unfold Q T pt
    rw [add_self_of_Y_ne (by norm_num [E, model, Affine.negY, WeierstrassCurve.map]),
      some.injEq]
    norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY, E,
      model, WeierstrassCurve.map]
  · exact add_self_of_Y_eq (by norm_num [Affine.negY, E, model, WeierstrassCurve.map])
  · exact add_self_of_Y_eq (by norm_num [Affine.negY, E, model, WeierstrassCurve.map])

private lemma fourP : (4 : ℕ) • P = T := by
  rw [show 4 = 2 * 2 by decide, mul_nsmul, twice.1, twice.2.1]

private lemma ord : addOrderOf P = 8 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul
  · rw [show 8 = 4 * 2 by decide, mul_nsmul, fourP, twice.2.2.1]
  · intro p hp h
    have z : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))
    rw [z]; exact fun f => some_ne_zero _ (fourP ▸ f)

private lemma good (p : ℕ) [Fact p.Prime] (hp : p = 11 ∨ p = 13) : ¬(p : ℤ) ∣ model.Δ :=
  by rcases hp with rfl | rfl <;> decide +kernel

private lemma elevenCard :
    Fintype.card
          { xy : ZMod 11 × ZMod 11 // xy.2 ^ 2 = xy.1 * (xy.1 + 81) * (xy.1 + 256) } +
        1 =
      16 :=
  by decide +kernel

private lemma thirteenCard :
    Fintype.card
          { xy : ZMod 13 × ZMod 13 // xy.2 ^ 2 = xy.1 * (xy.1 + 81) * (xy.1 + 256) } +
        1 =
      16 :=
  by decide +kernel

private lemma count (p : ℕ) [Fact p.Prime] (hp : p = 11 ∨ p = 13) :
    Nat.card (model⁄(ZMod p)).Point = 16 := by
  have el : (model⁄(ZMod p)).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    change (model.map (Int.castRingHom (ZMod p))).Δ ≠ 0; rw [map_Δ]
    exact fun h => good p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one]
  let e :
    { xy : ZMod p × ZMod p // (model⁄(ZMod p)).Equation xy.1 xy.2 } ≃
      { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 * (xy.1 + 81) * (xy.1 + 256) } :=
    Equiv.subtypeEquivRight fun z => eqn ..
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; rcases hp with rfl | rfl
  · exact elevenCard
  · exact thirteenCard

private lemma divAt {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13) (a : E.Point)
    (cp : p.Coprime (addOrderOf a)) : addOrderOf a ∣ 16 := by
  let n := addOrderOf a; let R := reduceRationalTorsion model p (good p hp) (m := n) cp
  let f :=
    ((Submodule.torsionBy ℤ (model⁄(ZMod p)).Point (n : ℤ)).subtype.toAddMonoidHom).comp R
  let i : Submodule.torsionBy ℤ E.Point (n : ℤ) :=
    ⟨a, by change (n : ℤ) • a = 0; rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero a⟩
  have h :=
    addOrderOf_injective f
      (Subtype.val_injective.comp (reduceRationalTorsion_injective ..)) i
  have g :=
    addOrderOf_injective (Submodule.torsionBy ℤ E.Point (n : ℤ)).subtype.toAddMonoidHom
      Subtype.val_injective i
  have z := addOrderOf_dvd_natCard (f i); rw [count p hp, h, ← g] at z; exact z

private lemma div16 (a : E.Point) (h : IsOfFinAddOrder a) : addOrderOf a ∣ 16 := by
  have pos := addOrderOf_pos_iff.mpr h; by_cases bad : 11 ∣ addOrderOf a
  · obtain ⟨k, hk⟩ := bad; have kn : k ≠ 0 := by omega
    have kd : k ∣ addOrderOf a := hk ▸ dvd_mul_left _ _
    have o := addOrderOf_nsmul_of_dvd kn kd
    rw [hk, Nat.mul_div_cancel _ (by omega : 0 < k)] at o
    have dv := divAt (p := 13) (Or.inr rfl) (k • a) (by rw [o]; decide); rw [o] at dv
    omega
  · exact
      divAt (p := 11) (Or.inl rfl) a
        ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr bad)

private noncomputable def cycHom {G : Type*} [AddCommGroup G] (n : ℕ) (x : G)
    (hx : n • x = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G x, by change (n : ℤ) • x = 0; rwa [natCast_zsmul]⟩

private lemma cycVal {G : Type*} [AddCommGroup G] (n : ℕ) [NeZero n] (x : G)
    (hx : n • x = 0) (i : ZMod n) : cycHom n x hx i = i.val • x := by
  have h :=
    ZMod.lift_coe (n := n) (f :=
      ⟨zmultiplesHom G x, by change (n : ℤ) • x = 0; rwa [natCast_zsmul]⟩) (i.val : ℤ)
  change cycHom n x hx ((i.val : ℤ) : ZMod n) = (i.val : ℤ) • x at h
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, natCast_zsmul] at h; exact h

private noncomputable abbrev eightZero : (8 : ℕ) • P = 0 :=
  ord ▸ addOrderOf_nsmul_eq_zero _

private noncomputable def generators : ZMod 8 × ZMod 2 →+ E.Point :=
  (cycHom 8 P eightZero).coprod (cycHom 2 S twice.2.2.2)

private lemma genInj : Function.Injective generators := by
  apply (injective_iff_map_eq_zero generators).mpr; rintro ⟨i, j⟩ h
  change cycHom 8 P eightZero i + cycHom 2 S twice.2.2.2 j = 0 at h
  rw [cycVal, cycVal] at h
  have two := congrArg (fun x : E.Point => (2 : ℕ) • x) h
  change 2 • (i.val • P + j.val • S) = (2 : ℕ) • (0 : E.Point) at two
  rw [nsmul_add, smul_comm (2 : ℕ) j.val, twice.2.2.2, nsmul_zero, add_zero, nsmul_zero, ←
    mul_nsmul] at two
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr two; rw [ord] at dvd
  have iv := i.val_lt; have ij : i.val = 0 ∨ i.val = 4 := by omega
  have jv := j.val_lt
  rcases ij with zi | fi
  · have iz : i = 0 := by simpa using zi
    subst i; simp only [ZMod.val_zero, zero_nsmul, zero_add] at h
    have z : j.val = 0 := by
      by_contra ne
      rw [show j.val = 1 by omega, one_nsmul] at h
      exact some_ne_zero _ h
    exact Prod.ext rfl (show j = 0 by simpa using z)
  · rw [fi, fourP] at h; rcases (show j.val = 0 ∨ j.val = 1 by omega) with zj | oj
    · rw [zj, zero_nsmul, add_zero] at h; exact (some_ne_zero _ h).elim
    · rw [oj, one_nsmul] at h; have e := eq_neg_of_add_eq_zero_left h; change T = -S at e
      rw [show -S = S from
          (eq_neg_of_add_eq_zero_left
              (show S + S = 0 from (two_nsmul S) ▸ twice.2.2.2)).symm] at e
      have q := Affine.Point.some.inj e; norm_num at q

private lemma allTorsion (a : E.Point) : IsOfFinAddOrder a ↔ a ∈ generators.range := by
  classical
  let H : AddSubgroup E.Point := (Submodule.torsionBy ℤ E.Point (16 : ℤ)).toAddSubgroup
  have hh (b : E.Point) : b ∈ H ↔ (16 : ℕ) • b = 0 := Iff.rfl
  have sub : generators.range ≤ H := by
    rintro _ ⟨⟨i, j⟩, rfl⟩; apply (hh _).mpr; rw [← map_nsmul]
    have z : (16 : ℕ) • (i, j) = 0 :=
      (by decide +kernel : ∀ x : ZMod 8 × ZMod 2, (16 : ℕ) • x = 0) _
    rw [z, _root_.map_zero]
  let U := Submodule.torsionBy ℤ (model⁄(ZMod 11)).Point (16 : ℤ)
  have bound : Nat.card H ≤ Nat.card U :=
    Nat.card_le_card_of_injective
      (reduceRationalTorsion model 11 (good 11 (Or.inl rfl)) (m := 16) (by decide))
      (reduceRationalTorsion_injective ..)
  have ub := Nat.card_le_card_of_injective U.subtype Subtype.val_injective
  rw [count 11 (Or.inl rfl)] at ub
  let _halfFiniteTorsion : Finite H :=
    Finite.of_injective
      (reduceRationalTorsion model 11 (good 11 (Or.inl rfl)) (m := 16) (by decide))
      (reduceRationalTorsion_injective ..)
  have c : Nat.card generators.range = 16 :=
    (Nat.card_congr (Equiv.ofInjective generators genInj)).symm.trans
      (by norm_num [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card])
  have eq : generators.range = H :=
    AddSubgroup.eq_of_le_of_card_ge sub (c ▸ bound.trans ub)
  rw [eq, hh]
  exact
    ⟨fun h => addOrderOf_dvd_iff_nsmul_eq_zero.mp (div16 a h), fun h =>
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨16, by decide, h⟩⟩

private lemma notSqRat {n : ℕ} (hn : ¬IsSquare n) : ¬IsSquare (n : ℚ) := fun h =>
  hn (Rat.isSquare_natCast_iff.mp h)

private instance halfSixNonSquare : Fact (¬IsSquare (6 : ℚ)) :=
  ⟨notSqRat (n := 6) (by decide +kernel)⟩

private abbrev K6 :=
  QuadraticAlgebra ℚ 6 0

private lemma no105 (x : K6) : x ^ 2 ≠ 105 := by
  intro eq; have r := congrArg QuadraticAlgebra.re eq
  have i := congrArg QuadraticAlgebra.im eq
  simp only [pow_two] at r i; norm_num at r i
  change x.re * x.re + 6 * x.im * x.im = 105 at r
  change x.re * x.im + x.im * x.re = 0 at i
  have z : x.re * x.im = 0 := by linarith
  rcases mul_eq_zero.mp z with h | h
  · have sq : IsSquare (70 : ℚ) := ⟨2 * x.im, by rw [h] at r; nlinarith⟩
    exact notSqRat (n := 70) (by decide +kernel) sq
  · have sq : IsSquare (105 : ℚ) := ⟨x.re, by rw [h] at r; linarith⟩
    exact notSqRat (n := 105) (by decide +kernel) sq

private lemma simpleDegree {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : ¬IsSquare n)
    {u : K} (us : u ^ 2 = n) : Module.finrank ℚ ℚ⟮u⟯ = 2 ∧ FiniteDimensional ℚ ℚ⟮u⟯ := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (n : ℚ)
  have mon : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have ir : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (by intro r hr; exact notSqRat hn ⟨r, by simpa [pow_two] using hr.symm⟩)
  have root : Polynomial.aeval u f = 0 := by simp [f, us]
  have integ : _root_.IsIntegral ℚ u := ⟨f, mon, root⟩
  have me : minpoly ℚ u = f := (minpoly.eq_of_irreducible_of_monic ir root mon).symm
  exact
    ⟨by rw [adjoin.finrank integ, me]; exact Polynomial.natDegree_X_pow_sub_C _,
      adjoin.finiteDimensional integ⟩

private lemma fieldData {K : Type*} [Field K] [CharZero K] {u v : K} (us : u ^ 2 = 6)
    (vs : v ^ 2 = 105) :
    let L := ℚ⟮u⟯ ⊔ ℚ⟮v⟯
    Module.finrank ℚ L = 4 ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) = 4 := by
  let A := ℚ⟮u⟯; let B := ℚ⟮v⟯; intro L
  obtain ⟨da, fa⟩ := simpleDegree (u := u) (n := 6) (by decide +kernel) (by exact us)
  obtain ⟨db, fb⟩ := simpleDegree (u := v) (n := 105) (by decide +kernel) (by exact vs)
  let _halfQuadSix : Algebra.IsQuadraticExtension ℚ A := ⟨da⟩
  let _halfQuad105 : Algebra.IsQuadraticExtension ℚ B := ⟨db⟩
  have gal : IsGalois ℚ L := inferInstanceAs (IsGalois ℚ (A ⊔ B : IntermediateField ℚ K))
  have fin : FiniteDimensional ℚ L :=
    inferInstanceAs (FiniteDimensional ℚ (A ⊔ B : IntermediateField ℚ K))
  let f : K6 →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨u, by simp [Algebra.smul_def, ← sq, us]⟩
  have incl : A ≤ f.fieldRange :=
    IntermediateField.adjoin_simple_le_iff.mpr
      ⟨(⟨0, 1⟩ : K6), by change (0 : ℚ) • (1 : K) + (1 : ℚ) • u = u; simp⟩
  have outside : v ∉ A := by
    intro hv; obtain ⟨x, hx⟩ := incl hv; apply no105 x
    apply f.injective; rw [map_pow, map_ofNat, hx, vs]
  have ub := finrank_sup_le A B
  change Module.finrank ℚ L ≤ Module.finrank ℚ A * Module.finrank ℚ B at ub
  rw [da, db] at ub
  have dvd := finrank_dvd_of_le_right (show A ≤ L from le_sup_left); rw [da] at dvd
  have lb : 2 < Module.finrank ℚ L := by
    by_contra! h
    have eq : A = L := IntermediateField.eq_of_le_of_finrank_le le_sup_left (da ▸ h)
    exact outside (eq ▸ (le_sup_right : B ≤ L) (mem_adjoin_simple_self ℚ v))
  have four : Module.finrank ℚ L = 4 := by omega
  exact ⟨four, gal, (IsGalois.card_aut_eq_finrank ℚ L).trans four⟩

private noncomputable abbrev baseP (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    (model⁄K).Point :=
  Affine.Point.map (W' := model.toAffine) (Algebra.ofId ℚ K) P

private abbrev half (K : Type*) [Field K] [CharZero K] [DecidableEq K] :=
  { h : (model⁄K).Point // (2 : ℕ) • h = baseP K }

private lemma baseOrder (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    addOrderOf (baseP K) = 8 :=
  (addOrderOf_injective (Affine.Point.map (W' := model.toAffine) (Algebra.ofId ℚ K))
        (Affine.Point.map_injective _) P).trans
    ord

private lemma ordHalf {K : Type*} [Field K] [CharZero K] [DecidableEq K] (h : half K) :
    addOrderOf h.val = 16 := by
  have eight := baseOrder K
  have sixteen : (16 : ℕ) • h.val = 0 := by
    rw [show 16 = 2 * 8 by decide, mul_nsmul, h.2, ← eight, addOrderOf_nsmul_eq_zero]
  have neq : (8 : ℕ) • h.val ≠ 0 := by
    intro hz; have four : (4 : ℕ) • baseP K = 0 := by rw [← h.2, ← mul_nsmul]; exact hz
    have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr four; rw [eight] at d; omega
  have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr sixteen
  rcases
    (by decide +kernel : ∀ d : Fin 17, d.val ∣ 16 → d.val ∣ 8 ∨ d.val = 16)
      ⟨addOrderOf h.val, by have := Nat.le_of_dvd (by decide : 0 < 16) d; omega⟩ d with
    small | done
  · exact (neq (addOrderOf_dvd_iff_nsmul_eq_zero.mp small)).elim
  · exact done

private lemma rootMem {K : Type*} [Field K] [CharZero K] (M : IntermediateField ℚ K)
    {r : K} {d c k : ℕ} (h : r ^ 2 = d) (cn : c ≠ 0) (num : k = c ^ 2 * d) :
    IsSquare (k : M) ↔ r ∈ M := by
  have ne : (c : K) ≠ 0 := by exact_mod_cast cn
  constructor
  · rintro ⟨z, hz⟩
    have eq : (z.val) ^ 2 = ((c : K) * r) ^ 2 := by
      rw [mul_pow, h]
      exact_mod_cast
        (show z ^ 2 = (c : M) ^ 2 * d by
          rw [← Nat.cast_pow, ← Nat.cast_mul, ← num, pow_two, ← hz])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same | neg
    · have a := M.div_mem z.prop (M.natCast_mem c)
      rw [same, mul_div_cancel_left₀ _ ne] at a; exact a
    · have a := M.div_mem (M.neg_mem z.prop) (M.natCast_mem c)
      rw [neg, neg_neg, mul_div_cancel_left₀ _ ne] at a; exact a
  · intro mem; let t : M := ⟨r, mem⟩
    have hs : t ^ 2 = (d : M) := Subtype.ext (by change r ^ 2 = (d : K); exact h)
    refine ⟨(c : M) * t, ?_⟩; rw [← sq, mul_pow, hs, num]; push_cast; rfl

private lemma criterion {K : Type*} [Field K] [CharZero K] (M : IntermediateField ℚ K)
    {r s : K} (hr : r ^ 2 = 6) (hs : s ^ 2 = 105) :
    (IsSquare (864 : M) ∧ IsSquare (945 : M) ∧ IsSquare (1120 : M)) ↔ ℚ⟮r⟯ ⊔ ℚ⟮s⟯ ≤ M := by
  have t : (r * s / 3) ^ 2 = 70 := by rw [div_pow, mul_pow, hr, hs]; norm_num
  have a := rootMem (r := r) (k := 864) (d := 6) (c := 12) M hr (by decide) (by decide)
  have b := rootMem (r := s) (k := 945) (d := 105) (c := 3) M hs (by decide) (by decide)
  have e :=
    rootMem (r := r * s / 3) (k := 1120) (d := 70) (c := 4) M t (by decide) (by decide)
  rw [sup_le_iff, adjoin_simple_le_iff, adjoin_simple_le_iff]; change (_ ∧ _ ∧ _) ↔ _ ∧ _
  exact
    ⟨fun h => ⟨a.mp h.1, b.mp h.2.1⟩, fun h =>
      ⟨a.mpr h.1, b.mpr h.2, e.mpr (M.div_mem (M.mul_mem h.1 h.2) (M.natCast_mem 3))⟩⟩

private lemma nsK {K : Type*} [Field K] [CharZero K] (x y : K)
    (h : y ^ 2 = x * (x + 81) * (x + 256)) : (model⁄K).Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (W := model⁄K)
        (by
          change (model.map (Int.castRingHom K)).Δ ≠ 0; rw [map_Δ]
          change (model.Δ : K) ≠ 0; exact_mod_cast (by decide +kernel : model.Δ ≠ 0))).mp
    ((eqn ..).mpr h)

private noncomputable def roots2 (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    Fin 4 → (model⁄K).Point :=
  ![0, .some 0 0 (nsK _ _ (by ring)), .some (-81) 0 (nsK _ _ (by ring)),
    .some (-256) 0 (nsK _ _ (by ring))]

private lemma killedTwo {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (h : (model⁄K).Point) (kill : (2 : ℕ) • h = 0) : ∃ i : Fin 4, roots2 K i = h := by
  cases h with
  | zero => exact ⟨0, rfl⟩
  | some x y hn =>
    rw [two_nsmul] at kill; have eq := eq_neg_of_add_eq_zero_left kill
    rw [neg_some] at eq; have y0 := (some.inj eq).2
    change y = -y - (algebraMap ℤ K 0) * x - algebraMap ℤ K 0 at y0
    have z : y = 0 := by simp at y0; linear_combination y0 / 2
    subst y; have q := (eqn ..).mp hn.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at q
    rcases mul_eq_zero.mp q.symm with x2 | x3
    · rcases mul_eq_zero.mp x2 with x1 | x2
      · subst x; exact ⟨1, rfl⟩
      · have e : x = -81 := by linear_combination x2
        subst x; exact ⟨2, rfl⟩
    · have e : x = -256 := by linear_combination x3
      subst x; exact ⟨3, rfl⟩

private lemma few {K : Type*} [Field K] [CharZero K] [DecidableEq K] (h : half K) :
    Finite (half K) ∧ Nat.card (half K) ≤ 4 := by
  classical
  have diff (b : half K) : (2 : ℕ) • (b.val - h.val) = 0 := by
    rw [nsmul_sub, b.2, h.2, sub_self]
  choose idx eq using fun b : half K => killedTwo (b.val - h.val) (diff b)
  have inj : Function.Injective idx := by
    intro a b e; apply Subtype.ext
    apply sub_left_injective (b := h.val)
    exact (eq a).symm.trans ((congrArg (roots2 K) e).trans (eq b))
  exact
    ⟨Finite.of_injective idx inj, by simpa using Nat.card_le_card_of_injective idx inj⟩

private lemma mapBase {K J : Type*} [Field K] [Field J] [CharZero K] [CharZero J]
    [DecidableEq K] [DecidableEq J] (f : K →ₐ[ℚ] J) :
    Affine.Point.map (W' := model.toAffine) f (baseP K) = baseP J := by
  unfold baseP
  rw [Affine.Point.map_map,
    show f.comp (Algebra.ofId ℚ K) = Algebra.ofId ℚ J from Subsingleton.elim _ _]

private noncomputable def moveHalf {K J : Type*} [Field K] [Field J] [CharZero K]
    [CharZero J] [DecidableEq K] [DecidableEq J] (f : K →ₐ[ℚ] J) (b : half K) : half J :=
  ⟨Affine.Point.map f b.val, by rw [← map_nsmul, b.2, mapBase]⟩

private abbrev kummer (K : Type*) [Field K] [CharZero K] [DecidableEq K] :=
  Nonempty (half K) ↔ IsSquare (864 : K) ∧ IsSquare (945 : K) ∧ IsSquare (1120 : K)

private noncomputable def equalField {K : Type*} [Field K] [CharZero K]
    (f g : K ≃ₐ[ℚ] K) : IntermediateField ℚ K :=
  { f.toAlgHom.equalizer g.toAlgHom,
    f.toRingEquiv.toRingHom.eqLocusField g.toRingEquiv.toRingHom with }

private lemma regularOrbit {K : Type} [Field K] [CharZero K] [DecidableEq K] (b : half K)
    (minimal : ∀ M : IntermediateField ℚ K, Nonempty (half M) → M = ⊤)
    (deg : Nat.card (K ≃ₐ[ℚ] K) = 4) :
    Function.Bijective (fun σ : K ≃ₐ[ℚ] K => moveHalf σ.toAlgHom b) := by
  classical
  have inj : Function.Injective (fun σ : K ≃ₐ[ℚ] K => moveHalf σ.toAlgHom b) := by
    intro f g e; let M := equalField f g; have inM {x : K} : x ∈ M ↔ f x = g x := Iff.rfl
    have ranges :
      ∃ v : (model⁄M).Point, Affine.Point.map (W' := model.toAffine) M.val v = b.val := by
      have he := congrArg Subtype.val e
      change Affine.Point.map f.toAlgHom b.val = Affine.Point.map g.toAlgHom b.val at he
      cases hb : b.val with
      | zero => exact ⟨0, rfl⟩
      | some x y
        ns =>
        rw [hb, Affine.Point.map_some, Affine.Point.map_some,
          Affine.Point.some.injEq] at he
        let x' : M := ⟨x, inM.mpr he.1⟩; let y' : M := ⟨y, inM.mpr he.2⟩
        have hn : (model⁄M).Nonsingular x' y' :=
          (model.toAffine.baseChange_nonsingular (f := M.val) M.val.injective x' y').mp ns
        exact ⟨.some _ _ hn, rfl⟩
    obtain ⟨v, hv⟩ := ranges
    have eq : M = ⊤ :=
      minimal M
        ⟨⟨v, by
            apply Affine.Point.map_injective (W' := model.toAffine) M.val
            rw [map_nsmul, hv, b.2, mapBase]⟩⟩
    ext x; exact inM.mp (eq ▸ (show x ∈ (⊤ : IntermediateField ℚ K) from trivial))
  obtain ⟨fin, le⟩ := few b; exact inj.bijective_of_nat_card_le (deg ▸ le)

private lemma halvingFields {K : Type} [Field K] [CharZero K] [DecidableEq K] (r s : K)
    (hr : r ^ 2 = 6) (hs : s ^ 2 = 105)
    (input : ∀ (J : Type) [Field J] [CharZero J] [DecidableEq J], kummer J) :
    let L := ℚ⟮r⟯ ⊔ ℚ⟮s⟯
    (∀ M : IntermediateField ℚ K, Nonempty (half M) ↔ L ≤ M) ∧
      Module.finrank ℚ L = 4 ∧
        IsGalois ℚ L ∧
          Nat.card (L ≃ₐ[ℚ] L) = 4 ∧
            Nonempty (half L) ∧
              Nat.card (half L) = 4 ∧
                (∀ b : half L,
                    Function.Bijective (fun σ : L ≃ₐ[ℚ] L => moveHalf σ.toAlgHom b)) ∧
                  Function.Bijective (moveHalf L.val) := by
  classical
  intro L
  have existsM (M : IntermediateField ℚ K) : Nonempty (half M) ↔ L ≤ M :=
    (input M).trans (criterion M hr hs)
  have has := (existsM L).mpr le_rfl; obtain ⟨dim, gal, deg⟩ := fieldData hr hs
  let r' : L := ⟨r, (le_sup_left : ℚ⟮r⟯ ≤ L) (mem_adjoin_simple_self ℚ r)⟩
  let s' : L := ⟨s, (le_sup_right : ℚ⟮s⟯ ≤ L) (mem_adjoin_simple_self ℚ s)⟩
  have rr : r' ^ 2 = 6 := Subtype.ext hr; have ss : s' ^ 2 = 105 := Subtype.ext hs
  have gendim : Module.finrank ℚ (ℚ⟮r'⟯ ⊔ ℚ⟮s'⟯ : IntermediateField ℚ L) = 4 :=
    (fieldData rr ss).1
  have dimL : Module.finrank ℚ L = 4 := dim
  let _halfTopFinite : FiniteDimensional ℚ L :=
    FiniteDimensional.of_finrank_pos (by rw [dimL]; decide : 0 < Module.finrank ℚ L)
  have minimal (M : IntermediateField ℚ L) (hb : Nonempty (half M)) : M = ⊤ := by
    have le := ((input M).trans (criterion M rr ss)).mp hb
    have ge := IntermediateField.finrank_le_of_le_right le
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top']; exact (dimL.trans gendim.symm).le.trans ge
  have orbit (b : half L) :
    Function.Bijective (fun σ : L ≃ₐ[ℚ] L => moveHalf σ.toAlgHom b) :=
    regularOrbit b minimal deg
  have card : Nat.card (half L) = 4 :=
    (Nat.card_congr (Equiv.ofBijective _ (orbit has.some))).symm.trans deg
  have inc : Function.Injective (moveHalf L.val) := fun x y h =>
    Subtype.ext (Affine.Point.map_injective L.val (congrArg Subtype.val h))
  obtain ⟨fin, le⟩ := few (moveHalf L.val has.some)
  exact
    ⟨existsM, dim, gal, deg, has, card, orbit, inc.bijective_of_nat_card_le (card ▸ le)⟩

/-- **Rational torsion and a degree-four field for the halves of a point of order eight.**
On $y^2=x(x+81)(x+256)$ the point $(864,30240)$ doubles to $(144,3600)$ and doubles
again to $(0,0)$. Together with $(-81,0)$ it generates all the rational torsion, a direct
product of cyclic groups of orders eight and two. The good reductions at eleven and
thirteen both have sixteen points.

For the assertion about halves, use the full rational two-torsion halving criterion:
over each characteristic-zero field the first point is a double exactly when its three
abscissa differences $864,945,1120$ are squares. In any ambient field containing square
roots of 6 and 105, the smallest subfield over the rationals containing even one half is
the compositum of those two quadratic fields. It contains all four halves, each of order
sixteen, and its four automorphisms act simply transitively on them. This describes the
halves of this particular point, not the full sixteen-torsion field.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf),
second edition, II, Exercise 5.13, last row, p. 69; IV, two-descent, pp. 115–116.
The halving field and the action on its four points are deductions. -/
public theorem two_by_eight_torsion_and_biquadratic_halving_field :
    let W : WeierstrassCurve ℤ := ⟨0, 337, 0, 20736, 0⟩
    ∃ (hP : (W⁄ℚ).Nonsingular 864 30240) (hQ : (W⁄ℚ).Nonsingular 144 3600) (hT :
      (W⁄ℚ).Nonsingular 0 0) (hS : (W⁄ℚ).Nonsingular (-81) 0),
      let p : (W⁄ℚ).Point := .some _ _ hP
      let q : (W⁄ℚ).Point := .some _ _ hQ
      let t : (W⁄ℚ).Point := .some _ _ hT
      let s : (W⁄ℚ).Point := .some _ _ hS
      2 • p = q ∧
        2 • q = t ∧
          addOrderOf p = 8 ∧
            (∃ f : ZMod 8 × ZMod 2 →+ (W⁄ℚ).Point,
                Function.Injective f ∧
                  f (1, 0) = p ∧ f (0, 1) = s ∧ ∀ a, IsOfFinAddOrder a ↔ a ∈ f.range) ∧
              (∀ (l : ℕ) [Fact l.Prime],
                  l = 11 ∨ l = 13 → ¬(l : ℤ) ∣ W.Δ ∧ Nat.card (W⁄(ZMod l)).Point = 16) ∧
                let H (F : Type) [Field F] [CharZero F] [DecidableEq F] :=
                  { a : (W⁄F).Point //
                    (2 : ℕ) • a =
                      Affine.Point.map (W' := W.toAffine) (Algebra.ofId ℚ F) p }
                (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
                    Nonempty (H F) ↔
                      IsSquare (864 : F) ∧ IsSquare (945 : F) ∧ IsSquare (1120 : F)) →
                  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (u v : K),
                    u ^ 2 = 6 →
                      v ^ 2 = 105 →
                        let L := ℚ⟮u⟯ ⊔ ℚ⟮v⟯
                        (∀ M : IntermediateField ℚ K, Nonempty (H M) ↔ L ≤ M) ∧
                          Module.finrank ℚ L = 4 ∧
                            IsGalois ℚ L ∧
                              Nat.card (L ≃ₐ[ℚ] L) = 4 ∧
                                Nonempty (H L) ∧
                                  Nat.card (H L) = 4 ∧
                                    (∀ a : H K, addOrderOf a.val = 16) ∧
                                      (∀ a b : H L,
                                          ∃! σ : L ≃ₐ[ℚ] L,
                                            Affine.Point.map (W' := W.toAffine) σ.toAlgHom
                                                a.val =
                                              b.val) ∧
                                        ∀ b : H K,
                                          ∃! a : H L,
                                            Affine.Point.map (W' := W.toAffine) L.val
                                                a.val =
                                              b.val := by
  intro W
  refine
    ⟨ns _ _ (by norm_num), ns _ _ (by norm_num), ns _ _ (by norm_num),
      ns _ _ (by norm_num), ?_⟩
  intro p q t s
  refine
    ⟨twice.1, twice.2.1, ord, ⟨generators, genInj, ?_, ?_, allTorsion⟩, fun l _ h =>
      ⟨good l h, count l h⟩, ?_⟩
  · change cycHom 8 P eightZero 1 + cycHom 2 S twice.2.2.2 0 = P
    rw [cycVal, _root_.map_zero, add_zero]; exact one_nsmul _
  · change cycHom 8 P eightZero 0 + cycHom 2 S twice.2.2.2 1 = S
    rw [_root_.map_zero, zero_add, cycVal]; exact one_nsmul _
  · intro H input K _ _ _ u v hu hv L
    obtain ⟨minimal, dim, gal, deg, has, n, orb, inc⟩ := halvingFields u v hu hv input
    refine ⟨minimal, dim, gal, deg, has, n, fun a => ordHalf a, ?_, ?_⟩
    · intro a b; obtain ⟨σ, h⟩ := (orb a).surjective b
      exact
        ⟨σ, congrArg Subtype.val h, fun τ eq =>
          (orb a).injective ((Subtype.ext eq).trans h.symm)⟩
    · intro b; obtain ⟨a, h⟩ := inc.surjective b
      exact
        ⟨a, congrArg Subtype.val h, fun a' eq =>
          inc.injective ((Subtype.ext eq).trans h.symm)⟩


end WeierstrassCurve
