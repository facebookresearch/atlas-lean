/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-! # The two quadratic-character factors at conductor twenty-one -/

namespace MetaMathlibExt
namespace GaussTwentyOne
open Polynomial Finset IntermediateField
private abbrev phi {R : Type*} [CommRing R] (z : R) :=
  z ^ 12 - z ^ 11 + z ^ 9 - z ^ 8 + z ^ 6 - z ^ 4 + z ^ 3 - z + 1

private abbrev gg {R : Type*} [CommRing R] (z : R) :=
  z ^ 20 - z ^ 19 + z ^ 17 + z ^ 16 - z ^ 13 - z ^ 11 - z ^ 10 - z ^ 8 + z ^ 5 + z ^ 4 -
      z ^ 2 +
    z

private abbrev aa {R : Type*} [CommRing R] (z : R) :=
  2 * z ^ 6 - z ^ 5 + 5 * z ^ 4 - 7 * z ^ 3 + 5 * z ^ 2 - z + 2

private abbrev bb {R : Type*} [CommRing R] (z : R) :=
  -z ^ 5 + z ^ 4 - z ^ 3 + z ^ 2 - z

private abbrev chi (n : ℕ) :=
  jacobiSym n 21

private lemma periodic (n : ℕ) : chi n = chi (n % 21) := by
  unfold chi;
  rw [jacobiSym.mod_left (n : ℤ) 21]; norm_cast

private abbrev val (a : ℕ) : ℤ :=
  if a ∈ ([1, 4, 5, 16, 17, 20] : List ℕ) then 1 else if a.Coprime 21 then -1 else 0

private lemma chiVals (i : Fin 21) :
    chi i.val =
      (if i.val ∈ ([1, 4, 5, 16, 17, 20] : List ℕ) then 1
      else if i.val.Coprime 21 then -1 else 0) :=
  by fin_cases i <;> norm_num [chi]

private lemma gsum {R : Type*} [CommRing R] (z : R) :
    (∑ a ∈ range 21, (chi a : R) * z ^ a) = gg z := by
  have table (a : ℕ) (A : a ∈ range 21) : chi a = val a := chiVals ⟨a, mem_range.mp A⟩
  rw [sum_congr rfl (g := fun a ↦ (val a : R) * z ^ a)
      (fun a h ↦ congrArg (fun t : ℤ ↦ (t : R) * z ^ a) (table a h))];
  norm_num [val, sum_range_succ, gg]; ring

private lemma relation {R : Type*} [Field R] (z : R) (Z : IsPrimitiveRoot z 21) : phi z = 0 := by
  have h7 : z ^ 7 - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : ¬21 ∣ 7) (Z.dvd_of_pow_eq_one _ h));
  have h3 : z ^ 3 ≠ 1 := fun h ↦ (by decide : ¬21 ∣ 3) (Z.dvd_of_pow_eq_one _ h)
  have T : (z ^ 7 - 1) * (z ^ 14 + z ^ 7 + 1) = 0 := by linear_combination Z.pow_eq_one
  have U : z ^ 2 + z + 1 ≠ 0 := by intro h; apply h3; linear_combination (z - 1) * h
  apply
    (mul_eq_zero.mp
          (show (z ^ 2 + z + 1) * phi z = 0 from by
            dsimp [phi];
            linear_combination (mul_eq_zero.mp T).resolve_left h7)).resolve_left
      U

private lemma square {R : Type*} [Field R] (z : R) (Z : IsPrimitiveRoot z 21) :
    gg z ^ 2 = 21 := by
  have H := relation z Z; dsimp [gg, phi] at *;
  linear_combination
    (z ^ 28 - z ^ 27 + z ^ 25 + 3 * z ^ 24 - z ^ 22 - 2 * z ^ 21 + 5 * z ^ 20 + z ^ 19 -
                                          2 * z ^ 18 -
                                        7 * z ^ 17 -
                                      6 * z ^ 16 -
                                    5 * z ^ 15 -
                                  6 * z ^ 14 -
                                7 * z ^ 13 -
                              2 * z ^ 12 +
                            z ^ 11 +
                          5 * z ^ 10 +
                        19 * z ^ 9 +
                      20 * z ^ 8 +
                    21 * z ^ 7 +
                  3 * z ^ 6 +
                z ^ 5 -
              z ^ 3 -
            20 * z ^ 2 -
          21 * z -
        21) *
      H

private lemma rootEq {R : Type*} [Field R] (z : R) (Z : IsPrimitiveRoot z 21) :
    aa z + gg z * bb z = 0 := by
  have H := relation z Z; dsimp [gg, aa, bb, phi] at *;
  linear_combination
    (-z ^ 13 + z ^ 12 - z ^ 11 + z ^ 10 - 3 * z ^ 9 - z ^ 7 + 3 * z ^ 6 - 2 * z ^ 5 +
                2 * z ^ 4 -
              2 * z ^ 3 +
            5 * z ^ 2 +
          z +
        2) *
      H

private lemma action {R : Type*} [Field R] (z : R) (Z : IsPrimitiveRoot z 21) (t : ℕ)
    (T : t.Coprime 21) : gg (z ^ t) = (chi t : R) * gg z := by
  let i : Fin 21 := ⟨t % 21, Nat.mod_lt _ (by decide)⟩;
  rw [pow_eq_pow_mod t Z.pow_eq_one, periodic]; change gg (z ^ i.val) = (chi i.val : R) * gg z
  have C : i.val.Coprime 21 := (Nat.mod_modEq t 21).gcd_eq.trans T
  have reduce (a b : ℕ) (e : a % 21 = b) : z ^ a = z ^ b :=
    (pow_eq_pow_mod a Z.pow_eq_one).trans (congrArg (z ^ ·) e)
  revert C; generalize i = j; intro C; rw [chiVals]; fin_cases j
  · exact (by decide +kernel : ¬Nat.Coprime 0 21) C |>.elim
  · norm_num
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 22 1 (by decide), reduce 26 5 (by decide), reduce 32 11 (by decide),
      reduce 34 13 (by decide), reduce 38 17 (by decide), reduce 40 19 (by decide)]
    ring
  · exact (by decide +kernel : ¬Nat.Coprime 3 21) C |>.elim
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 32 11 (by decide), reduce 40 19 (by decide), reduce 44 2 (by decide),
      reduce 52 10 (by decide), reduce 64 1 (by decide), reduce 68 5 (by decide),
      reduce 76 13 (by decide), reduce 80 17 (by decide)]
    ring
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 25 4 (by decide), reduce 40 19 (by decide), reduce 50 8 (by decide),
      reduce 55 13 (by decide), reduce 65 2 (by decide), reduce 80 17 (by decide),
      reduce 85 1 (by decide), reduce 95 11 (by decide), reduce 100 16 (by decide)]
    ring
  · exact (by decide +kernel : ¬Nat.Coprime 6 21) C |>.elim
  · exact (by decide +kernel : ¬Nat.Coprime 7 21) C |>.elim
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 32 11 (by decide), reduce 40 19 (by decide), reduce 64 1 (by decide),
      reduce 80 17 (by decide), reduce 88 4 (by decide), reduce 104 20 (by decide),
      reduce 128 2 (by decide), reduce 136 10 (by decide), reduce 152 5 (by decide),
      reduce 160 13 (by decide)]
    ring
  · exact (by decide +kernel : ¬Nat.Coprime 9 21) C |>.elim
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 40 19 (by decide), reduce 50 8 (by decide), reduce 80 17 (by decide),
      reduce 100 16 (by decide), reduce 110 5 (by decide), reduce 130 4 (by decide),
      reduce 160 13 (by decide), reduce 170 2 (by decide), reduce 190 1 (by decide),
      reduce 200 11 (by decide)]
    ring
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 22 1 (by decide), reduce 44 2 (by decide), reduce 55 13 (by decide),
      reduce 88 4 (by decide), reduce 110 5 (by decide), reduce 121 16 (by decide),
      reduce 143 17 (by decide), reduce 176 8 (by decide), reduce 187 19 (by decide),
      reduce 209 20 (by decide), reduce 220 10 (by decide)]
    ring
  · exact (by decide +kernel : ¬Nat.Coprime 12 21) C |>.elim
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 26 5 (by decide), reduce 52 10 (by decide), reduce 65 2 (by decide),
      reduce 104 20 (by decide), reduce 130 4 (by decide), reduce 143 17 (by decide),
      reduce 169 1 (by decide), reduce 208 19 (by decide), reduce 221 11 (by decide),
      reduce 247 16 (by decide), reduce 260 8 (by decide)]
    ring
  · exact (by decide +kernel : ¬Nat.Coprime 14 21) C |>.elim
  · exact (by decide +kernel : ¬Nat.Coprime 15 21) C |>.elim
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 32 11 (by decide), reduce 64 1 (by decide), reduce 80 17 (by decide),
      reduce 128 2 (by decide), reduce 160 13 (by decide), reduce 176 8 (by decide),
      reduce 208 19 (by decide), reduce 256 4 (by decide), reduce 272 20 (by decide),
      reduce 304 10 (by decide), reduce 320 5 (by decide)]
    ring
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 34 13 (by decide), reduce 68 5 (by decide), reduce 85 1 (by decide),
      reduce 136 10 (by decide), reduce 170 2 (by decide), reduce 187 19 (by decide),
      reduce 221 11 (by decide), reduce 272 20 (by decide), reduce 289 16 (by decide),
      reduce 323 8 (by decide), reduce 340 4 (by decide)]
    ring
  · exact (by decide +kernel : ¬Nat.Coprime 18 21) C |>.elim
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 38 17 (by decide), reduce 76 13 (by decide), reduce 95 11 (by decide),
      reduce 152 5 (by decide), reduce 190 1 (by decide), reduce 209 20 (by decide),
      reduce 247 16 (by decide), reduce 304 10 (by decide), reduce 323 8 (by decide),
      reduce 361 4 (by decide), reduce 380 2 (by decide)]
    ring
  · norm_num
    dsimp only [gg]
    simp only [← pow_mul]
    norm_num
    simp only [
      reduce 40 19 (by decide), reduce 80 17 (by decide), reduce 100 16 (by decide),
      reduce 160 13 (by decide), reduce 200 11 (by decide), reduce 220 10 (by decide),
      reduce 260 8 (by decide), reduce 320 5 (by decide), reduce 340 4 (by decide),
      reduce 380 2 (by decide), reduce 400 1 (by decide)]
    ring

private lemma phiPoly {R : Type*} [Field R] : cyclotomic 21 R = phi X := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P := cyclotomic 1 R * cyclotomic 3 R * cyclotomic 7 R;
  have N : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cyclotomic_ne_zero 1 R) (cyclotomic_ne_zero 3 R))
      (cyclotomic_ne_zero 7 R)
  apply mul_left_cancel₀ N;
  have H := prod_cyclotomic_eq_X_pow_sub_one (n := 21) (by decide) R;
  rw [show (21 : ℕ).divisors = { 1, 3, 7, 21 } by decide] at H; norm_num [prod_insert] at H;
  dsimp [P]; rw [cyclotomic_one, cyclotomic_prime R 3, cyclotomic_prime R 7] at *;
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero] at *; dsimp [phi];
  linear_combination H

private noncomputable abbrev sext {R : Type*} [Field R] (h : R) : R[X] :=
  X ^ 6 - C h * X ^ 5 + C (h + 2) * X ^ 4 - C (h + 3) * X ^ 3 + C (h + 2) * X ^ 2 - C h * X +
    1

private lemma mon {R : Type*} [Field R] (h : R) : (sext h).Monic := by dsimp [sext]; monicity!

private lemma deg {R : Type*} [Field R] (h : R) : (sext h).natDegree = 6 := by
  dsimp [sext];
  compute_degree!

private lemma evalS {R : Type*} [Field R] (H : (2 : R) ≠ 0) (t x : R) :
    2 * (sext ((1 + t) / 2)).eval x = aa x + t * bb x := by
  simp only [sext, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
  dsimp [aa, bb]; field_simp; ring

private lemma prodS {R : Type*} [Field R] (H : (2 : R) ≠ 0) (t : R) (T : t ^ 2 = 21) :
    sext ((1 + t) / 2) * sext ((1 - t) / 2) = cyclotomic 21 R := by
  rw [phiPoly]; have K := congrArg (C : R → R[X]) T; change C (t ^ 2) = C 21 at K;
  rw [map_pow] at K; norm_num only [map_ofNat] at K
  have B (w : R) : 2 * sext w = aa X + (2 * C w - 1) * bb X := by
    dsimp [sext, aa, bb];
    simp only [map_add, map_ofNat]; ring
  have U (v : R) : 2 * C ((1 + v) / 2) - 1 = C v := by
    rw [← C_ofNat (R := R) 2, ← map_mul, show (2 : R) * ((1 + v) / 2) = 1 + v by field_simp,
      map_add, map_one];
    ring
  have L : (2 : R[X]) ≠ 0 := by simpa only [← C_ofNat, C_ne_zero] using H
  apply mul_left_cancel₀ (mul_ne_zero L L);
  rw [show
      (2 : R[X]) * 2 * (sext ((1 + t) / 2) * sext ((1 - t) / 2)) =
        (2 * sext ((1 + t) / 2)) * (2 * sext ((1 + -t) / 2))
      by rw [← sub_eq_add_neg]; ring,
    B, B, U, U, map_neg];
  dsimp [aa, bb, phi]; linear_combination -(bb (X : R[X])) ^ 2 * K

open Classical in
private lemma quad {K L : Type*} [Field K] [Field L] [Algebra K L] (a : K) (t : L)
    (T : t ^ 2 = algebraMap K L a) :
    IsIntegral K t ∧ Module.finrank K K⟮t⟯ = (if IsSquare a then 1 else 2) := by
  classical
  let f : K[X] := X ^ 2 - C a; have M : f.Monic := monic_X_pow_sub_C _ (by decide);
  have E : aeval t f = 0 := by simp [f, T]
  have I : IsIntegral K t := ⟨f, M, E⟩; refine ⟨I, ?_⟩; split_ifs with S
  · obtain ⟨r, H⟩ := IsSquare.exists_sq _ S; rw [H, map_pow] at T;
    apply IntermediateField.finrank_eq_one_iff.mpr;
    apply IntermediateField.adjoin_simple_eq_bot_iff.mpr; rw [IntermediateField.mem_bot];
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp T with W | W
    · exact ⟨r, W.symm⟩
    · exact ⟨-r, by rw [map_neg, W]⟩
  · have irr : Irreducible f :=
      irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun b H ↦ S ⟨b, by rw [← H, pow_two]⟩);
    rw [IntermediateField.adjoin.finrank I, ← minpoly.eq_of_irreducible_of_monic irr E M];
    exact natDegree_X_pow_sub_C _

private lemma mapS {K L : Type*} [Field K] [Field L] (f : K →+* L) (t : K) :
    (sext t).map f = sext (f t) := by simp [sext, map_ofNat]

private lemma orientation {R : Type*} [Field R] (H : (2 : R) ≠ 0) (z : R)
    (Z : IsPrimitiveRoot z 21) (n : ℕ) (N : n.Coprime 21) :
    (sext ((1 + (chi n : R) * gg z) / 2)).IsRoot (z ^ n) := by
  rw [IsRoot.def];
  apply mul_left_cancel₀ H; rw [mul_zero, evalS H, ← action z Z n N];
  exact rootEq _ (Z.pow_of_coprime n N)

private lemma fieldResult {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [IsCyclotomicExtension { 21 } ℚ L] (z : L) (Z : IsPrimitiveRoot z 21) :
    let K := ℚ⟮gg z⟯;
    let t : K := ⟨gg z, IntermediateField.mem_adjoin_simple_self ℚ (gg z)⟩
    Module.finrank ℚ K = 2 ∧
      Irreducible (sext ((1 + t) / 2)) ∧ Irreducible (sext ((1 - t) / 2)) := by
  intro K t; have Q := quad (K := ℚ) 21 (gg z) (by simpa only [map_ofNat] using square z Z);
  have N : ¬IsSquare (21 : ℚ) := by
    exact fun h ↦ (by decide +kernel : ¬IsSquare (21 : ℕ)) (Rat.isSquare_natCast_iff.mp h)
  rw [ite_eq_right N] at Q;
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional Q.1;
  refine ⟨Q.2, ?_⟩
  have irr (w : L) (W : IsPrimitiveRoot w 21) (b : K) (B : (sext (b : L)).IsRoot w) :
    Irreducible (sext b) := by
    have E : aeval w (sext b) = 0 := by rw [aeval_def, eval₂_eq_eval_map, mapS]; exact B
    have iw : IsIntegral ℚ w := (W.isIntegral (by decide)).tower_top;
    have iw' : IsIntegral K w := iw.tower_top
    have top0 : ℚ⟮w⟯ = ⊤ := by
      apply IntermediateField.toSubalgebra_injective;
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic iw.isAlgebraic,
        IntermediateField.top_toSubalgebra, ← W.powerBasis_gen ℚ];
      exact (W.powerBasis ℚ).adjoin_gen_eq_top
    have topK :=
      @IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ _ (↥K) _ _ L _ _ _ _ { w } top0
    have D := Module.finrank_mul_finrank ℚ (↥K) L;
    change Module.finrank ℚ K * Module.finrank K L = _ at D;
    rw [show Module.finrank ℚ K = 2 from Q.2,
      IsCyclotomicExtension.finrank (n := 21) L (cyclotomic.irreducible_rat (by decide)),
      show Nat.totient 21 = 12 by decide +kernel] at D
    have md : 6 ≤ (minpoly K w).natDegree := by
      rw [← IntermediateField.adjoin.finrank iw', topK,
        (IntermediateField.topEquiv (F := ↥K) (E := L)).toLinearEquiv.finrank_eq];
      omega
    rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic iw') (mon b) (minpoly.dvd _ _ E)
        (by rw [deg]; exact md)];
    exact minpoly.irreducible iw'
  have H : (2 : L) ≠ 0 := by norm_num
  refine ⟨irr z Z _ ?_, irr (z ^ 2) (Z.pow_of_coprime 2 (by decide)) _ ?_⟩
  · simpa [chi, t, show ((2 : K) : L) = 2 from map_ofNat K.val 2] using
      orientation H z Z 1 (by decide)
  · have V := orientation H z Z 2 (by decide); rw [show chi 2 = -1 by norm_num [chi]] at V;
    simpa [t, sub_eq_add_neg, show ((2 : K) : L) = 2 from map_ofNat K.val 2] using V

private lemma reciprocal (p : ℕ) [P : Fact p.Prime] (O : p ≠ 2) : chi p = legendreSym p 21 :=
  by
  rw [jacobiSym.legendreSym.to_jacobiSym];
  exact
    (jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 21 % 4 = 1)
        (P.out.odd_of_ne_two O)).symm

private abbrev fr (p : ℕ) :=
  if chi p = 1 then 1 else 2

private lemma finiteFieldDeg (p : ℕ) [P : Fact p.Prime] (O : p ≠ 2) (D : p.Coprime 21)
    {R : Type*} [Field R] [Algebra (ZMod p) R] (t : R) (T : t ^ 2 = 21) :
    Module.finrank (ZMod p) (ZMod p)⟮t⟯ = fr p := by
  have Z : (21 : ZMod p) ≠ 0 := by
    intro H;
    exact P.out.coprime_iff_not_dvd.mp D ((ZMod.natCast_eq_zero_iff 21 p).mp H)
  have C := quad (K := ZMod p) 21 t (by simpa only [map_ofNat] using T);
  have H : IsSquare (21 : ZMod p) ↔ chi p = 1 := by
    rw [reciprocal p O];
    simpa only [Int.cast_ofNat] using
      (legendreSym.eq_one_iff p (a := 21) (by simpa using Z)).symm
  simpa only [fr, H] using C.2

private lemma og (p : ℕ) (D : p.Coprime 21) :
    (orderOf (ZMod.unitOfCoprime p D)).gcd (fr p) = fr p := by
  let i : Fin 21 := ⟨p % 21, Nat.mod_lt _ (by decide)⟩; have H := periodic p;
  change chi p = chi i.val at H; rw [fr, H, chiVals];
  have eq :
    ZMod.unitOfCoprime p D = ZMod.unitOfCoprime i.val ((Nat.mod_modEq p 21).gcd_eq.trans D) :=
    Units.ext (by simp [i]);
  rw [eq];
  have V :
    ∀ j : Fin 21,
      ∀ h : j.val.Coprime 21,
        (orderOf (ZMod.unitOfCoprime j.val h)).gcd (if val j.val = 1 then 1 else 2) =
          (if val j.val = 1 then 1 else 2) := by
    intro j h;
    have pow (n a : ℕ) (P : n.Coprime 21) (H : 0 < a) (A : (ZMod.unitOfCoprime n P) ^ a = 1)
      (B : ∀ m : Fin a, 0 < m.val → (ZMod.unitOfCoprime n P) ^ m.val ≠ 1) :
      orderOf (ZMod.unitOfCoprime n P) = a :=
      (orderOf_eq_iff H).mpr ⟨A, fun m M V ↦ B ⟨m, M⟩ V⟩
    fin_cases j
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 0 21) h)
    · rw [pow 1 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · rw [pow 2 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 3 21) h)
    · rw [pow 4 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · rw [pow 5 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 6 21) h)
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 7 21) h)
    · rw [pow 8 2 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 9 21) h)
    · rw [pow 10 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · rw [pow 11 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 12 21) h)
    · rw [pow 13 2 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 14 21) h)
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 15 21) h)
    · rw [pow 16 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · rw [pow 17 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · exact False.elim ((by decide +kernel : ¬Nat.Coprime 18 21) h)
    · rw [pow 19 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
    · rw [pow 20 2 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)];
      decide +kernel
  exact V i _

open scoped Classical in
private lemma residue {K : Type*} [Field K] [Fintype K] (p : ℕ) [P : Fact p.Prime]
    (H : Fintype.card K = p ^ (fr p)) (D : p.Coprime 21) (t : K) (T : t ^ 2 = 21)
    (O : p ≠ 2) :
    let v := sext ((1 + t) / 2);
    let δ := orderOf (ZMod.unitOfCoprime p D) / fr p
    (∀ q : K[X], Irreducible q → q ∣ v → q.natDegree = δ) ∧
      Squarefree v ∧
        ∃ factors : Multiset K[X],
          factors.Nodup ∧
            factors.prod = v ∧ (∀ a ∈ factors, Irreducible a) ∧ factors.card * δ = 6 := by
  classical
  intro v δ; let _ : CharP K p := charP_of_card_eq_prime_pow H;
  have N : (2 : K) ≠ 0 := by
    intro Z;
    have A := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using Z);
    exact O ((Nat.prime_dvd_prime_iff_eq P.out Nat.prime_two).mp A)
  let _ : NeZero (21 : K) :=
    ⟨fun E ↦ P.out.coprime_iff_not_dvd.mp D ((CharP.cast_eq_zero_iff K p 21).mp E)⟩;
  have V : v ∣ cyclotomic 21 K := ⟨sext ((1 - t) / 2), (prodS N t T).symm⟩
  have U :
    ZMod.unitOfCoprime (p ^ (fr p)) (D.pow_left _) = (ZMod.unitOfCoprime p D) ^ (fr p) :=
    Units.ext (by simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_pow])
  have W (q : K[X]) (I : Irreducible q) (A : q ∣ v) : q.natDegree = δ := by
    rw [natDegree_of_dvd_cyclotomic_of_irreducible H D (A.trans V) I, U, orderOf_pow, og]
  have Z := (mon ((1 + t) / 2)).ne_zero;
  let F := UniqueFactorizationMonoid.normalizedFactors v;
  have G :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors Z).mp
      ((squarefree_cyclotomic 21 K).squarefree_of_dvd V)
  have B :=
    natDegree_eq_of_degree_eq
      (degree_eq_degree_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors Z));
  change F.prod.natDegree = v.natDegree at B;
  rw [natDegree_multiset_prod _ (UniqueFactorizationMonoid.zero_notMem_normalizedFactors v),
    deg] at B
  have E : F.map Polynomial.natDegree = F.map (fun _ ↦ δ) :=
    Multiset.map_congr rfl
      (fun q h ↦
        W q (UniqueFactorizationMonoid.irreducible_of_normalized_factor q h)
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h));
  rw [E, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at B;
  refine
    ⟨W, (squarefree_cyclotomic 21 K).squarefree_of_dvd V, F, G, ?_, fun a h ↦
      UniqueFactorizationMonoid.irreducible_of_normalized_factor a h, B⟩;
  rw [show F.prod = normalize v from UniqueFactorizationMonoid.prod_normalizedFactors_eq Z,
    (mon _).normalize_eq_self]

private lemma frob {R : Type*} [Field R] (p : ℕ) [P : Fact p.Prime] [CharP R p] (z : R)
    (Z : IsPrimitiveRoot z 21) (D : p.Coprime 21) : gg z ^ p = (chi p : R) * gg z := by
  change frobenius R p (gg z) = _; have V (f : R →+* R) : f (gg z) = gg (f z) := by simp [gg]
  rw [V, frobenius_def, action z Z p D]

end GaussTwentyOne
open GaussTwentyOne Polynomial IntermediateField Finset
/-- **The two character factors of the twenty-first cyclotomic polynomial.**

In the cyclotomic extension of $\mathbb{Q}$, for a primitive twenty-first root of unity, weight its
powers by the quadratic character of conductor twenty-one. The resulting Gauss sum has square
$21$, and each multiplier $a$ coprime to $21$
acts on it by the sign $(a/3)(a/7)$. Over the field generated by the sum there are two
irreducible sextics. Writing $h=(1+G)/2$ for the Gauss sum $G$, the positive-character
sextic is $X^6-hX^5+(h+2)X^4-(h+3)X^3+(h+2)X^2-hX+1$; replacing $G$ by $-G$ gives
the other. The positive exponents are $1,4,5,16,17,20$ and the negative exponents are
$2,8,10,11,13,19$.

Source: Keith Conrad, [*Gauss and Jacobi Sums on Finite Fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf#page=6),
Definition 3.1, p. 4, Lemma 3.10, pp. 6–7, and Corollary 3.14, p. 8. The explicit
irreducible factors and their orientation are derived here. -/
public theorem oriented_quadratic_gauss_factors_twenty_one {L : Type*} [Field L] [CharZero L]
    [Algebra ℚ L] [IsCyclotomicExtension { 21 } ℚ L] (z : L) (Z : IsPrimitiveRoot z 21) :
    let G (x : L) := ∑ a ∈ Finset.range 21, (jacobiSym a 21 : L) * x ^ a
    let K := ℚ⟮G z⟯;
    let t : K := ⟨G z, IntermediateField.mem_adjoin_simple_self ℚ _⟩
    let Q (h : K) :=
      X ^ 6 - C h * X ^ 5 + C (h + 2) * X ^ 4 - C (h + 3) * X ^ 3 + C (h + 2) * X ^ 2 -
          C h * X +
        1
    (G z) ^ 2 = 21 ∧
      Module.finrank ℚ K = 2 ∧
        Q ((1 + t) / 2) * Q ((1 - t) / 2) = cyclotomic 21 K ∧
          Irreducible (Q ((1 + t) / 2)) ∧
            Irreducible (Q ((1 - t) / 2)) ∧
              (∀ σ : L ≃ₐ[ℚ] L,
                let e := IsCyclotomicExtension.autEquivPow L
                  (cyclotomic.irreducible_rat (by decide : 0 < 21)) σ
                σ (G z) = (jacobiSym (e.val.val : ℤ) 21 : L) * G z) ∧
              ∀ a : ℕ,
                a.Coprime 21 →
                  G (z ^ a) = (jacobiSym a 21 : L) * G z ∧
                    ((Q ((1 + (jacobiSym a 21 : K) * t) / 2)).map (algebraMap K L)).IsRoot
                      (z ^ a) := by
  let goal (G : L → L) : Prop :=
    let K := ℚ⟮G z⟯;
    let t : K := ⟨G z, IntermediateField.mem_adjoin_simple_self ℚ _⟩
    let Q (h : ↥K) := sext h
    (G z) ^ 2 = 21 ∧
      Module.finrank ℚ K = 2 ∧
        Q ((1 + t) / 2) * Q ((1 - t) / 2) = cyclotomic 21 K ∧
          Irreducible (Q ((1 + t) / 2)) ∧
            Irreducible (Q ((1 - t) / 2)) ∧
              (∀ σ : L ≃ₐ[ℚ] L,
                let e := IsCyclotomicExtension.autEquivPow L
                  (cyclotomic.irreducible_rat (by decide : 0 < 21)) σ
                σ (G z) = (jacobiSym (e.val.val : ℤ) 21 : L) * G z) ∧
              ∀ a : ℕ,
                a.Coprime 21 →
                  G (z ^ a) = (jacobiSym a 21 : L) * G z ∧
                    ((Q ((1 + (jacobiSym a 21 : K) * t) / 2)).map (algebraMap K L)).IsRoot
                      (z ^ a)
  change goal (fun x : L ↦ ∑ a ∈ Finset.range 21, (jacobiSym a 21 : L) * x ^ a)
  rw [show (fun x : L ↦ ∑ a ∈ Finset.range 21, (jacobiSym a 21 : L) * x ^ a) = gg from
      funext gsum];
  dsimp only [goal]
  let K := ℚ⟮gg z⟯; let t : K := ⟨gg z, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  obtain ⟨D, I, J⟩ := fieldResult z Z; have T : t ^ 2 = 21 := Subtype.ext (square z Z);
  refine ⟨square z Z, D, prodS (by norm_num : (2 : K) ≠ 0) t T, I, J, ?_, ?_⟩
  · intro σ
    let e := IsCyclotomicExtension.autEquivPow L
      (cyclotomic.irreducible_rat (by decide : 0 < 21)) σ
    have H := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L
      (cyclotomic.irreducible_rat (by decide : 0 < 21)) σ Z.pow_eq_one
    change σ z = z ^ e.val.val at H
    have M : σ (gg z) = gg (σ z) := by simp only [gg, map_add, map_sub, map_pow]
    rw [M, H]; exact action z Z e.val.val (ZMod.val_coe_unit_coprime e)
  · intro a A;
    refine ⟨action z Z a A, ?_⟩; change ((sext ((1 + (chi a : K) * t) / 2)).map _).IsRoot _;
    rw [mapS];
    simpa [t, show ((2 : K) : L) = 2 from map_ofNat K.val 2] using
      orientation (by norm_num : (2 : L) ≠ 0) z Z a A

open scoped Classical in
/-- **Frobenius on the two factors at conductor twenty-one.**

For an odd prime $p$ not dividing $21$, arithmetic Frobenius on the Gauss sum multiplies
it by $(21/p)=(p/3)(p/7)$. Its coefficient field over the prime field has residue degree
$f=1$ for positive sign and $f=2$ for negative sign. Each sextic is squarefree there, and
every irreducible factor has degree $\mathrm{ord}_{21}(p)/f$. Thus at five each sextic is
irreducible; at eleven Frobenius exchanges the sextics, each a product of two distinct cubics
over the field of $121$ elements.

Source: Keith Conrad, [*Gauss and Jacobi Sums on Finite Fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf#page=8),
Lemma 3.10 and Corollary 3.14, pp. 6–8. The conductor-specific reciprocity and factor
counts in residue fields are derived here. -/
public theorem frobenius_quadratic_sextic_factors_twenty_one (p : ℕ) [P : Fact p.Prime]
    (O : p ≠ 2) (D : p.Coprime 21) {R : Type*} [Field R] [Algebra (ZMod p) R] [CharP R p]
    (z : R) (Z : IsPrimitiveRoot z 21) :
    let G := ∑ a ∈ Finset.range 21, (jacobiSym a 21 : R) * z ^ a
    let f := if jacobiSym p 21 = 1 then 1 else 2
    let K := (ZMod p)⟮G⟯;
    let t : K := ⟨G, IntermediateField.mem_adjoin_simple_self (ZMod p) _⟩
    let Q (h : K) :=
      X ^ 6 - C h * X ^ 5 + C (h + 2) * X ^ 4 - C (h + 3) * X ^ 3 + C (h + 2) * X ^ 2 -
          C h * X +
        1
    (let _ : Fact (Nat.Prime 3) := ⟨by decide⟩;
      let _ : Fact (Nat.Prime 7) := ⟨by decide⟩;
      legendreSym p 21 = legendreSym 3 p * legendreSym 7 p) ∧
      G ^ p = (legendreSym p 21 : R) * G ∧
        Nat.card K = p ^ f ∧
          ∀ v ∈ [t, -t],
            let q := Q ((1 + v) / 2);
            let δ := orderOf (ZMod.unitOfCoprime p D) / f
            q.map (frobenius K p) = Q ((1 + (legendreSym p 21 : K) * v) / 2) ∧
            (∀ a : K[X], Irreducible a → a ∣ q → a.natDegree = δ) ∧
              Squarefree q ∧
                ∃ factors : Multiset K[X],
                  factors.Nodup ∧
                    factors.prod = q ∧
                      (∀ a ∈ factors, Irreducible a) ∧ factors.card * δ = 6 := by
  intro G f K t Q; have T : G ^ 2 = 21 := (congrArg (· ^ 2) (gsum z)).trans (square z Z);
  have I := quad (K := ZMod p) 21 G (by simpa only [map_ofNat] using T);
  let _ : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional I.1;
  have rank : Module.finrank (ZMod p) K = f := finiteFieldDeg p O D G T
  have F : Nat.card K = p ^ f := by
    let B := Module.finBasis (ZMod p) K;
    rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, rank]
  let _ : Finite K :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card K from F ▸ pow_pos P.out.pos _)).2;
  let _ : Fintype K := Fintype.ofFinite K; refine ⟨?_, ?_, F, ?_⟩
  · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; let _ : Fact (Nat.Prime 7) := ⟨by decide⟩;
    change legendreSym p 21 = legendreSym 3 p * legendreSym 7 p;
    rw [← reciprocal p O, jacobiSym.legendreSym.to_jacobiSym 3,
      jacobiSym.legendreSym.to_jacobiSym 7];
    exact jacobiSym.mul_right (p : ℤ) 3 7
  · rw [← reciprocal p O]; change (∑ a ∈ range 21, (chi a : R) * z ^ a) ^ p = _; rw [gsum];
    change _ = (chi p : R) * (∑ a ∈ range 21, (chi a : R) * z ^ a); rw [gsum];
    exact frob p z Z D
  · intro v V;
    have S : v ^ 2 = 21 := by
      rcases List.mem_cons.mp V with rfl | V
      · exact Subtype.ext T
      · have E := List.mem_singleton.mp V; rw [E, neg_sq]; exact Subtype.ext T
    have h := residue p ((Nat.card_eq_fintype_card).symm.trans F) D v S O
    refine ⟨?_, h⟩
    have gt : (frobenius K p) t = (legendreSym p 21 : K) * t := by
      apply Subtype.ext
      change G ^ p = (legendreSym p 21 : R) * G
      rw [← reciprocal p O]; change (∑ a ∈ range 21, (chi a : R) * z ^ a) ^ p = _
      simpa only [G, gsum] using frob p z Z D
    have gv : (frobenius K p) v = (legendreSym p 21 : K) * v := by
      rcases List.mem_cons.mp V with rfl | V
      · exact gt
      · rw [List.mem_singleton.mp V, map_neg, gt, mul_neg]
    change (sext _).map _ = sext _
    rw [mapS, map_div₀, map_add, map_one, map_ofNat, gv]

private instance primeElevenForSextics : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance primeFiveForSextics : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **The two sextics at five and eleven.**

At five, the two signs of the square root give irreducible sextics over the prime field.
At eleven, Frobenius exchanges the two signs. Over the field of order $121$, each sextic
is the product of two distinct irreducible cubics.

Source: Keith Conrad, [*Gauss and Jacobi Sums on Finite Fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf#page=8),
Corollary 3.14, p. 8. These two residue-field factorizations specialize the derived
conductor twenty-one formula. -/
public theorem gauss_sextic_reductions_five_eleven {K : Type*} [Field K] [Fintype K]
    [CharP K 11] (H : Fintype.card K = 121) (t : K) (T : t ^ 2 = 21) :
    let Q (h : ZMod 5) := X ^ 6 - C h * X ^ 5 + C (h + 2) * X ^ 4 - C (h + 3) * X ^ 3 +
      C (h + 2) * X ^ 2 - C h * X + 1
    let S (h : K) := X ^ 6 - C h * X ^ 5 + C (h + 2) * X ^ 4 - C (h + 3) * X ^ 3 +
      C (h + 2) * X ^ 2 - C h * X + 1
    Irreducible (Q 1) ∧ Irreducible (Q 0) ∧
      ∀ v ∈ [t, -t], (S ((1 + v) / 2)).map
        (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩; frobenius K 11) = S ((1 - v) / 2) ∧
        ∃ a b : K[X], a ≠ b ∧ Irreducible a ∧ Irreducible b ∧ a.natDegree = 3 ∧
          b.natDegree = 3 ∧ S ((1 + v) / 2) = a * b := by
  intro Q S
  have ord (n : ℕ) (h : n.Coprime 21) (A : (ZMod.unitOfCoprime n h) ^ 6 = 1)
      (B : ∀ j : Fin 6, 0 < j.val → (ZMod.unitOfCoprime n h) ^ j.val ≠ 1) :
      orderOf (ZMod.unitOfCoprime n h) = 6 :=
    (orderOf_eq_iff (by decide)).mpr ⟨A, fun m M N ↦ B ⟨m, M⟩ N⟩
  have d5 := ord 5 (by decide) (by decide +kernel) (by decide +kernel)
  have d11 := ord 11 (by decide) (by decide +kernel) (by decide +kernel)
  have A : Q 1 * Q 0 = cyclotomic 21 (ZMod 5) := by
    have B := prodS (R := ZMod 5) (by decide) (1 : ZMod 5) (by decide +kernel)
    rw [show (1 + (1 : ZMod 5)) / 2 = 1 by decide +kernel,
      show (1 - (1 : ZMod 5)) / 2 = 0 by decide +kernel] at B
    exact B
  have I (h : ZMod 5) (D : Q h ∣ cyclotomic 21 (ZMod 5)) : Irreducible (Q h) := by
    apply Polynomial.irreducible_of_dvd_cyclotomic_of_natDegree (K := ZMod 5) (n := 21)
      (p := 5) (f := 1)
      (by simp) (by decide) D
    change (sext h).natDegree = _
    rw [deg]; exact d5.symm
  refine ⟨I 1 ⟨_, A.symm⟩, I 0 ⟨_, (mul_comm ..).trans A |>.symm⟩, ?_⟩
  intro v M
  have V : v ^ 2 = 21 := by
    rcases List.mem_cons.mp M with rfl | M
    · exact T
    · rw [List.mem_singleton.mp M, neg_sq, T]
  have E : (21 : K) = -1 := by
    let _ : Algebra (ZMod 11) K := ZMod.algebra _ _
    simpa only [map_ofNat, map_neg, map_one] using
      congrArg (algebraMap (ZMod 11) K) (by decide +kernel : (21 : ZMod 11) = -1)
  have F : (frobenius K 11) v = -v := by
    rw [frobenius_def, show 11 = 2 * 5 + 1 by decide, pow_succ, pow_mul, V, E]; ring
  refine ⟨?_, ?_⟩
  · change (sext _).map _ = sext _
    rw [mapS, map_div₀, map_add, map_one, map_ofNat, F, sub_eq_add_neg]
  · have f11 : fr 11 = 2 := by norm_num [fr, chi]
    have U := residue 11 (K := K) (by rw [f11, H]; decide) (by decide) v V (by decide)
    obtain ⟨degrees, _, m, no, prod, irr, size⟩ := U
    have card : m.card = 2 := by rw [f11, d11] at size; omega
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp card
    have ha : a ∈ ({a, b} : Multiset K[X]) := by simp
    have hb : b ∈ ({a, b} : Multiset K[X]) := by simp
    have pe : a * b = sext ((1 + v) / 2) := (by simpa using prod)
    have dA := degrees a (irr a ha) ⟨b, pe.symm⟩
    have dB := degrees b (irr b hb) ⟨a, (mul_comm ..).trans pe |>.symm⟩
    exact ⟨a, b, by simpa using no, irr a ha, irr b hb, by simpa only [f11, d11] using dA,
      by simpa only [f11, d11] using dB, pe.symm⟩

end MetaMathlibExt
