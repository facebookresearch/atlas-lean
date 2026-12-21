/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModThree
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos

/-! # Lucas pseudoprime candidates with unit second parameter

For nondegenerate parameters with `Q = ±1` and `m ≥ 5` an odd prime or a Lucas pseudoprime
for `(P, Q)`, with `gcd(m, PD) = 1` and `3 ∤ m` when `P` is odd, this module proves that
`D > 0`, that `U_{2m}/P` is coprime to `PD`, and that `3 ∤ U_{2m}/P` when `P` is odd.
When `P` is odd, or `P` is even and `Q = -1`, its absolute value is a Lucas pseudoprime.
The proof transports the Jacobi symbol by quadratic reciprocity and uses Lucas congruences
at the input index.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.6.
-/

namespace MetaMathlibExt

private theorem unit_q_parameters (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1) :
    L.p ≠ 0 ∧ 0 < L.p ^ 2 - 4 * L.q ∧ Int.gcd L.p L.q = 1 := by
  have hP : L.p ≠ 0 := by
    intro hp
    rcases hQ with hq | hq
    · apply hL.2 Complex.I (-Complex.I)
      · simp [hp]
      · simp [hq, ← pow_two, Complex.I_sq]
      · apply isOfFinOrder_iff_pow_eq_one.mpr
        refine ⟨2, by decide, ?_⟩
        field_simp
    · apply hL.2 1 (-1)
      · simp [hp]
      · simp [hq]
      · apply isOfFinOrder_iff_pow_eq_one.mpr
        exact ⟨2, by decide, by norm_num⟩
  have hD : 0 < L.p ^ 2 - 4 * L.q := by
    rcases hQ with hq | hq
    · rw [hq]
      by_contra hd
      have hsquare : L.p ^ 2 = 0 ∨ L.p ^ 2 = 1 ∨ L.p ^ 2 = 4 := by
        have hlo : -2 ≤ L.p := by nlinarith
        have hhi : L.p ≤ 2 := by nlinarith
        have hc : L.p = -2 ∨ L.p = -1 ∨ L.p = 0 ∨ L.p = 1 ∨ L.p = 2 := by omega
        rcases hc with h | h | h | h | h <;> rw [h] <;> norm_num
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
        ((L.p : ℂ) ^ 2 - 4) (by decide : 0 < 2)
      let α : ℂ := ((L.p : ℂ) + s) / 2
      let β : ℂ := ((L.p : ℂ) - s) / 2
      have hsum : α + β = (L.p : ℂ) := by dsimp [α, β]; ring
      have hprod : α * β = 1 := by dsimp [α, β]; linear_combination -hs / 4
      have hβ : β ≠ 0 := by intro h; simp [h] at hprod
      let z := α / β
      have hpoly : z ^ 2 - ((L.p : ℂ) ^ 2 - 2) * z + 1 = 0 := by
        dsimp [z]
        rw [← hsum]
        field_simp
        linear_combination -(α ^ 2 + 2 * α * β + β ^ 2) * hprod
      apply hL.2 α β hsum (by simpa [hq] using hprod)
      apply isOfFinOrder_iff_pow_eq_one.mpr
      rcases hsquare with h | h | h
      · have hp0 : L.p = 0 := by nlinarith
        exact (hP hp0).elim
      · have hc : (L.p : ℂ) ^ 2 = 1 := by exact_mod_cast h
        rw [hc] at hpoly
        refine ⟨3, by decide, ?_⟩
        change z ^ 3 = 1
        linear_combination (z - 1) * hpoly
      · have hc : (L.p : ℂ) ^ 2 = 4 := by exact_mod_cast h
        rw [hc] at hpoly
        have hz : z = 1 := by
          have hzsq : (z - 1) ^ 2 = 0 := by linear_combination hpoly
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzsq)
        exact ⟨1, by decide, by change z ^ 1 = 1; simp [hz]⟩
    · rw [hq]
      nlinarith [sq_nonneg L.p]
  have hcop : Int.gcd L.p L.q = 1 := by rcases hQ with h | h <;> simp [h]
  exact ⟨hP, hD, hcop⟩

private theorem prime_lucas_test (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (p : ℕ) (hp : p.Prime) (hpodd : Odd p)
    (hcop : Int.gcd p (L.p * (L.p ^ 2 - 4 * L.q)) = 1) :
    (p : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L p) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  have hDcop := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_right_right
  have hDzero : (L.p ^ 2 - 4 * L.q : K) ≠ 0 := by
    have hz : (L.p ^ 2 - 4 * L.q : ZMod p) ≠ 0 := by
      have hu : IsUnit (L.p ^ 2 - 4 * L.q : ZMod p) := by
        simpa only [Int.cast_natCast, ZMod.natCast_self, isCoprime_zero_left, Int.cast_sub,
          Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using
          hDcop.intCast (R := ZMod p)
      exact hu.ne_zero
    simpa only [map_sub, map_pow, map_mul, map_intCast, map_ofNat, map_zero] using
      (map_ne_zero f).mpr hz
  have htwoZ : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one
    subst p
    exact (by decide : ¬ Odd (2 : ℕ)) hpodd
  have htwo : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero f).mpr htwoZ
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    ((L.p : K) ^ 2 - 4 * L.q) (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hDzero (by simpa using hr.symm)
  have heuler : ((L.p : K) ^ 2 - 4 * L.q) ^ (p / 2) =
      (jacobiSym (L.p ^ 2 - 4 * L.q) p : K) := by
    have he := legendreSym.eq_pow p (L.p ^ 2 - 4 * L.q)
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    have h := congrArg f he.symm
    simpa only [map_pow, map_intCast, Int.cast_sub, Int.cast_pow, Int.cast_mul,
      Int.cast_ofNat, map_sub, map_mul, map_ofNat] using h
  have hpsplit : p = 2 * (p / 2) + 1 := by
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hrpow : r ^ p = (jacobiSym (L.p ^ 2 - 4 * L.q) p : K) * r := by
    calc
      r ^ p = r ^ (2 * (p / 2) + 1) := congrArg (fun n : ℕ => r ^ n) hpsplit
      _ = _ := by rw [pow_add, pow_mul, hr, heuler, pow_one]
  have hfp (a : ℤ) : (a : K) ^ p = a := by
    have h := congrArg f (ZMod.pow_card (a : ZMod p))
    simpa only [map_pow, map_intCast] using h
  have hfp2 : (2 : K) ^ p = 2 := by simpa only [Int.cast_ofNat] using hfp 2
  let α : K := ((L.p : K) + r) / 2
  let β : K := ((L.p : K) - r) / 2
  have hsum : α + β = (L.p : K) := by dsimp [α, β]; field_simp; ring
  have hprod : α * β = (L.q : K) := by
    dsimp [α, β]
    field_simp
    linear_combination -hr
  have hQ0 : (L.q : K) ≠ 0 := by rcases hQ with h | h <;> simp [h]
  have hα : α ≠ 0 := mul_ne_zero_iff.mp (hprod.trans_ne hQ0) |>.1
  have hβ : β ≠ 0 := mul_ne_zero_iff.mp (hprod.trans_ne hQ0) |>.2
  have hne : α ≠ β := by
    intro h
    have hdiff : α - β = r := by dsimp [α, β]; field_simp; ring
    rw [h, sub_self] at hdiff
    exact hr0 hdiff.symm
  have hαpow : α ^ p = ((L.p : K) + (jacobiSym (L.p ^ 2 - 4 * L.q) p : K) * r) / 2 := by
    dsimp [α]
    rw [div_pow]
    have hadd : ((L.p : K) + r) ^ p = (L.p : K) ^ p + r ^ p :=
      (frobenius K p).map_add _ _
    rw [hadd, hfp, hrpow, hfp2]
  have hβpow : β ^ p = ((L.p : K) - (jacobiSym (L.p ^ 2 - 4 * L.q) p : K) * r) / 2 := by
    dsimp [β]
    rw [div_pow]
    have hsub : ((L.p : K) - r) ^ p = (L.p : K) ^ p - r ^ p :=
      (frobenius K p).map_sub _ _
    rw [hsub, hfp, hrpow, hfp2]
  have hdelta : jacobiSym (L.p ^ 2 - 4 * L.q) p = 1 ∨
      jacobiSym (L.p ^ 2 - 4 * L.q) p = -1 :=
    jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hDcop.symm)
  have hUzero : (lucasU L (lucasPseudoprimeIndex L p) : K) = 0 := by
    rw [((lucas_binet_formulas_of_field L α β hsum hprod).1 hne _).1]
    apply div_eq_zero_iff.mpr
    left
    apply sub_eq_zero.mpr
    rcases hdelta with hd | hd
    · have hi : lucasPseudoprimeIndex L p = p - 1 := by
        simp only [lucasPseudoprimeIndex, hd]
        omega
      rw [hi]
      have hap : α ^ p = α := by simpa [hd, α] using hαpow
      have hbp : β ^ p = β := by simpa [hd, β] using hβpow
      have ha1 : α ^ (p - 1) = 1 := by
        apply mul_right_cancel₀ hα
        simpa only [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, one_mul] using hap
      have hb1 : β ^ (p - 1) = 1 := by
        apply mul_right_cancel₀ hβ
        simpa only [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, one_mul] using hbp
      rw [ha1, hb1]
    · have hi : lucasPseudoprimeIndex L p = p + 1 := by
        simp only [lucasPseudoprimeIndex, hd]
        omega
      rw [hi, pow_succ, pow_succ]
      have hap : α ^ p = β := by
        rw [hd] at hαpow
        simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, β] using hαpow
      have hbp : β ^ p = α := by simpa [hd, α] using hβpow
      rw [hap, hbp, mul_comm]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  apply f.injective
  simpa only [map_intCast, map_zero] using hUzero

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
private theorem quotient_modEq_of_lucas_test (L : LucasSequenceParams)
    (hQ : L.q = 1 ∨ L.q = -1) (m : ℕ) (hm : Odd m) (hm1 : 1 < m)
    (hcop : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1)
    (ht : (m : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L m)) :
    lucasU L (2 * m) / L.p ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD m] := by
  have hmP : IsCoprime (m : ℤ) L.p :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_right_left
  have hmD : Int.gcd (L.p ^ 2 - 4 * L.q) m = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_right_right.symm
  have hdelta := jacobiSym.eq_one_or_neg_one hmD
  have hdelta_sq : jacobiSym (L.p ^ 2 - 4 * L.q) m ^ 2 = 1 := by
    rcases hdelta with h | h <;> rw [h] <;> norm_num
  have hV : lucasV L m ≡
      jacobiSym (L.p ^ 2 - 4 * L.q) m * L.p * lucasU L m [ZMOD m] := by
    rw [lucasV_eq_two_mul_lucasU_add_one_sub]
    rcases hdelta with hd | hd
    · have hi : lucasPseudoprimeIndex L m = m - 1 := by
        simp only [lucasPseudoprimeIndex, hd]
        omega
      have hz : lucasU L (m - 1) ≡ 0 [ZMOD (m : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (hi ▸ ht)
      have hrec := lucasU_add_two L (m - 1)
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hrec
      have hnext : lucasU L (m + 1) ≡ L.p * lucasU L m [ZMOD m] := by
        rw [hrec]
        simpa using (Int.ModEq.refl (L.p * lucasU L m)).sub (hz.mul_left L.q)
      rw [hd]
      convert (hnext.mul_left 2).sub (Int.ModEq.refl (L.p * lucasU L m)) using 1
      ring
    · have hi : lucasPseudoprimeIndex L m = m + 1 := by
        simp only [lucasPseudoprimeIndex, hd]
        omega
      have hz : lucasU L (m + 1) ≡ 0 [ZMOD (m : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (hi ▸ ht)
      rw [hd]
      convert (hz.mul_left 2).sub (Int.ModEq.refl (L.p * lucasU L m)) using 1; ring
  have hqpow : L.q ^ m = L.q := by
    rcases hQ with h | h
    · simp [h]
    · rw [h, hm.neg_one_pow]
  have hsquare : lucasU L m ^ 2 ≡ 1 [ZMOD (m : ℤ)] := by
    have hv_sq : lucasV L m ^ 2 ≡ L.p ^ 2 * lucasU L m ^ 2 [ZMOD m] := by
      convert hV.pow 2 using 1
      rw [mul_pow, mul_pow, hdelta_sq, one_mul]
    have hfour : 4 * L.q ≡ 4 * L.q * lucasU L m ^ 2 [ZMOD m] := by
      have h := hv_sq.sub (Int.ModEq.refl ((L.p ^ 2 - 4 * L.q) * lucasU L m ^ 2))
      rw [lucasV_sq_eq, hqpow] at h
      convert h using 1 <;> ring
    have hd : (m : ℤ) ∣ 4 * L.q * (lucasU L m ^ 2 - 1) := by
      convert Int.modEq_iff_dvd.mp hfour using 1; ring
    have hmq : IsCoprime (m : ℤ) L.q := by
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      rcases hQ with h | h <;> simp [h]
    have hmfour : IsCoprime (m : ℤ) (4 * L.q) := by
      have htwo := (Int.odd_natCast m).mpr hm |>.isCoprime_two
      convert (htwo.mul_right htwo).mul_right hmq using 1; norm_num
    apply Int.modEq_iff_dvd.mpr
    simpa only [neg_sub] using dvd_neg.mpr (hmfour.dvd_of_dvd_mul_left hd)
  have hquot : L.p * (lucasU L (2 * m) / L.p) ≡
      L.p * jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD m] := by
    rw [Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m),
      (lucasU_two_mul_and_lucasU_dvd L).1 m]
    calc
      lucasU L m * lucasV L m ≡
          lucasU L m * (jacobiSym (L.p ^ 2 - 4 * L.q) m * L.p * lucasU L m) [ZMOD m] :=
        hV.mul_left _
      _ = (L.p * jacobiSym (L.p ^ 2 - 4 * L.q) m) * lucasU L m ^ 2 := by ring
      _ ≡ (L.p * jacobiSym (L.p ^ 2 - 4 * L.q) m) * 1 [ZMOD m] := hsquare.mul_left _
      _ = L.p * jacobiSym (L.p ^ 2 - 4 * L.q) m := mul_one _
  apply Int.modEq_iff_dvd.mpr
  apply hmP.dvd_of_dvd_mul_left
  convert Int.modEq_iff_dvd.mp hquot using 1; ring

private theorem quotient_pos (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : 0 < m) :
    0 < lucasU L (2 * m) / L.p := by
  have hquot := Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)
  by_cases hp : 0 < L.p
  · have hU := (lucas_abs_strictMono_of_discr_pos L hP hD).2.2.1 hp |>.1 (2 * m) (by omega)
    nlinarith
  · have hp' : 0 < -L.p := by omega
    have hD' : 0 < (-L.p) ^ 2 - 4 * L.q := by simpa only [neg_sq] using hD
    have hU := (lucas_abs_strictMono_of_discr_pos ⟨-L.p, L.q, L.q_ne_zero⟩
      (neg_ne_zero.mpr hP) hD').2.2.1 hp' |>.1 (2 * m) (by omega)
    have hneg := (lucasU_lucasV_neg_p L (2 * m)).1
    have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
    rw [hodd.neg_one_pow, neg_one_mul] at hneg
    rw [hneg] at hU
    nlinarith

/-- For Lucas parameters with `P ≠ 0`, the quotients `W n = U_{2n}/P` satisfy
`W (n+2) = (P² - 2Q) W (n+1) - Q² W n` for every natural `n`. -/
public theorem lucasU_two_mul_div_add_two (L : LucasSequenceParams) (hP : L.p ≠ 0) (n : ℕ) :
    lucasU L (2 * (n + 2)) / L.p =
      (L.p ^ 2 - 2 * L.q) * (lucasU L (2 * (n + 1)) / L.p) -
        L.q ^ 2 * (lucasU L (2 * n) / L.p) := by
  have hquot (j : ℕ) : L.p * (lucasU L (2 * j) / L.p) = lucasU L (2 * j) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 j)
  have hs := (subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L)
    2 0 (by decide)).1 n
  have hv2 : lucasV L 2 = L.p ^ 2 - 2 * L.q := by simp only [lucasV]; ring
  simp only [Nat.add_zero, hv2] at hs
  apply mul_left_cancel₀ hP
  rw [hquot, mul_sub, ← mul_assoc, mul_comm L.p (L.p ^ 2 - 2 * L.q),
    mul_assoc, hquot, ← mul_assoc, mul_comm L.p (L.q ^ 2), mul_assoc, hquot]
  exact hs

private theorem quotient_modEq_discriminant (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hQ : L.q = 1 ∨ L.q = -1) (m : ℕ) (hm : Odd m) :
    lucasU L (2 * m) / L.p ≡ m [ZMOD L.p ^ 2 - 4 * L.q] := by
  let W (n : ℕ) := lucasU L (2 * n) / L.p
  have hrec (n : ℕ) : W (n + 2) = (L.p ^ 2 - 2 * L.q) * W (n + 1) - L.q ^ 2 * W n :=
    lucasU_two_mul_div_add_two L hP n
  have h0 : W 0 = 0 := by simp [W, lucasU_zero]
  have h1 : W 1 = 1 := by simp [W, lucasU_two, hP]
  have hC : L.p ^ 2 - 2 * L.q ≡ 2 * L.q [ZMOD L.p ^ 2 - 4 * L.q] := by
    apply Int.modEq_iff_dvd.mpr
    convert dvd_neg.mpr (dvd_refl (L.p ^ 2 - 4 * L.q)) using 1; ring
  have hformula (n : ℕ) : W (n + 1) ≡ (n + 1 : ℕ) * L.q ^ n [ZMOD L.p ^ 2 - 4 * L.q] := by
    induction n using Nat.twoStepInduction with
    | zero => simp [h1]
    | one => simpa [hrec 0, h0, h1] using hC
    | more n ih0 ih1 =>
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, hrec]
      have h := (hC.mul ih1).sub (ih0.mul_left (L.q ^ 2))
      convert h using 1; push_cast; ring
  obtain ⟨k, hk⟩ := hm
  have hm1 : 1 ≤ m := by omega
  have he : Even (m - 1) := ⟨k, by omega⟩
  have hqpow : L.q ^ (m - 1) = 1 := by
    rcases hQ with h | h
    · simp [h]
    · rw [h, he.neg_one_pow]
  simpa only [Nat.sub_add_cancel hm1, hqpow, mul_one] using hformula (m - 1)

private theorem jacobi_transport (d : ℕ) (hd : d % 4 = 1) (m N : ℕ)
    (hm : Odd m) (hN : Odd N) (hmod : (N : ℤ) ≡ m [ZMOD d]) :
    jacobiSym (d : ℤ) N = jacobiSym (d : ℤ) m := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hd hN,
    jacobiSym.quadratic_reciprocity_one_mod_four hd hm,
    jacobiSym.mod_left (N : ℤ) d, jacobiSym.mod_left (m : ℤ) d]
  change (N : ℤ) % d = (m : ℤ) % d at hmod
  rw [hmod]

private theorem quotient_jacobi (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hQ : L.q = 1 ∨ L.q = -1) (hD : 0 < L.p ^ 2 - 4 * L.q)
    (m : ℕ) (hm : Odd m) (hN : Odd (lucasU L (2 * m) / L.p))
    (hpar : Odd L.p ∨ (Even L.p ∧ L.q = -1)) :
    jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L (2 * m) / L.p).natAbs =
      jacobiSym (L.p ^ 2 - 4 * L.q) m := by
  let N := (lucasU L (2 * m) / L.p).natAbs
  have hmpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hNz : (N : ℤ) = lucasU L (2 * m) / L.p :=
    Int.natAbs_of_nonneg (quotient_pos L hP hD m hmpos).le
  have hNodd : Odd N := hN.natAbs
  have hmod : (N : ℤ) ≡ m [ZMOD L.p ^ 2 - 4 * L.q] := by
    rw [hNz]
    exact quotient_modEq_discriminant L hP hQ m hm
  have transport (d : ℤ) (hdpos : 0 < d) (hd : d % 4 = 1)
      (hdd : d ∣ L.p ^ 2 - 4 * L.q) : jacobiSym d N = jacobiSym d m := by
    have hdz : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hdpos.le
    have hdNat : d.natAbs % 4 = 1 := by
      have h : (d.natAbs : ℤ) % 4 = 1 := by rw [hdz]; exact hd
      exact_mod_cast h
    have hm' : (N : ℤ) ≡ m [ZMOD d.natAbs] := by
      rw [hdz]
      exact Int.ModEq.of_dvd hdd hmod
    simpa only [hdz] using jacobi_transport d.natAbs hdNat m N hm hNodd hm'
  rcases hpar with hpodd | ⟨hpeven, hq⟩
  · obtain ⟨k, hk⟩ := hpodd
    have hd4 : (L.p ^ 2 - 4 * L.q) % 4 = 1 := by
      have he : L.p ^ 2 - 4 * L.q = 4 * (k ^ 2 + k - L.q) + 1 := by rw [hk]; ring
      rw [he]
      omega
    exact transport _ hD hd4 (dvd_refl _)
  · obtain ⟨r, hr⟩ := hpeven
    have hDform : L.p ^ 2 - 4 * L.q = 4 * (r ^ 2 + 1) := by rw [hr, hq]; ring
    have hfour (n : ℕ) (hn : Odd n) : jacobiSym (4 : ℤ) n = 1 := by
      have hc := (Int.odd_natCast n).mpr hn |>.isCoprime_two.symm
      simpa using jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hc)
    rcases Int.even_or_odd r with heven | hodd
    · obtain ⟨k, hk⟩ := heven
      have hd4 : (r ^ 2 + 1) % 4 = 1 := by rw [hk]; ring_nf; omega
      have ht := transport (r ^ 2 + 1) (by nlinarith [sq_nonneg r]) hd4
        (by rw [hDform]; exact dvd_mul_left _ _)
      change jacobiSym _ N = _
      rw [hDform, jacobiSym.mul_left, jacobiSym.mul_left, hfour N hNodd, hfour m hm,
        one_mul, one_mul, ht]
    · obtain ⟨k, hk⟩ := hodd
      let d : ℤ := 2 * (k ^ 2 + k) + 1
      have hdform : r ^ 2 + 1 = 2 * d := by dsimp [d]; rw [hk]; ring
      have hdpos : 0 < d := by nlinarith [sq_nonneg r]
      have hd4 : d % 4 = 1 := by
        obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
        have he : d = 4 * t + 1 := by dsimp [d]; nlinarith [ht]
        rw [he]
        omega
      have hdD : d ∣ L.p ^ 2 - 4 * L.q := by
        rw [hDform, hdform]
        exact ⟨8, by ring⟩
      have ht := transport d hdpos hd4 hdD
      have hmod8 : (N : ℤ) ≡ m [ZMOD 8] := by
        apply Int.ModEq.of_dvd _ hmod
        rw [hDform, hdform]
        exact ⟨d, by ring⟩
      have hnatmod8 : N % 8 = m % 8 := by
        change (N : ℤ) % 8 = (m : ℤ) % 8 at hmod8
        exact_mod_cast hmod8
      have htwo : jacobiSym (2 : ℤ) N = jacobiSym (2 : ℤ) m := by
        rw [jacobiSym.mod_right 2 hNodd, jacobiSym.mod_right 2 hm]
        change jacobiSym 2 (N % 8) = jacobiSym 2 (m % 8)
        rw [hnatmod8]
      change jacobiSym _ N = _
      simp only [hDform, hdform, jacobiSym.mul_left, hfour N hNodd, hfour m hm,
        one_mul, htwo, ht]

private theorem quotient_candidate_properties (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (m : ℕ) (hm5 : 5 ≤ m) (hm : Odd m)
    (hmD : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → ¬ 3 ∣ m) :
    0 < L.p ^ 2 - 4 * L.q ∧
      Int.gcd (lucasU L (2 * m) / L.p) (L.p * (L.p ^ 2 - 4 * L.q)) = 1 ∧
      (Odd L.p → ¬ 3 ∣ lucasU L (2 * m) / L.p) ∧
      Odd (lucasU L (2 * m) / L.p) ∧
      1 < (lucasU L (2 * m) / L.p).natAbs ∧
      ¬ (lucasU L (2 * m) / L.p).natAbs.Prime := by
  obtain ⟨hP, hD, hcop⟩ := unit_q_parameters L hL hQ
  have hmc : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
    rcases hQ with h | h <;> simpa [h, mul_assoc] using hmD
  have hmP : Int.gcd m L.p = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hmD).of_mul_right_left
  have hNP := gcd_lucasU_two_mul_div_p_eq_one L hcop hP m (by omega) hmP
  obtain ⟨_, hodd, _, hND⟩ := odd_lucasU_coprime_discr L hcop hP m hm hmc
    (fun hp _ => h3 hp)
  have hNPD : Int.gcd (lucasU L (2 * m) / L.p) (L.p * (L.p ^ 2 - 4 * L.q)) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      ((Int.isCoprime_iff_gcd_eq_one.mpr hNP).mul_right
        (Int.isCoprime_iff_gcd_eq_one.mpr hND))
  have hn3 : Odd L.p → ¬ 3 ∣ lucasU L (2 * m) / L.p := by
    intro hpodd hn
    by_cases hp3 : 3 ∣ L.p
    · have hd := Int.dvd_gcd hn hp3
      rw [hNP] at hd
      norm_num at hd
    · have hU3 : 3 ∣ lucasU L (2 * m) := by
        rw [← Int.mul_ediv_cancel'
          ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)]
        exact dvd_mul_of_dvd_right hn _
      have hmod := lucasU_mod_three L (by rw [hcop]; decide)
      rcases hQ with hq | hq
      · have hi := (hmod.2.2.2.2 hp3 (by rw [hq])).1 (2 * m) |>.mp hU3
        have hm3 := h3 hpodd
        omega
      · have hi := hmod.2.2.2.1 hp3 (by rw [hq]) (2 * m) |>.mp hU3
        obtain ⟨k, hk⟩ := hm
        omega
  have hcomposite := (lucasU_composite_of_discr_pos L hcop hP hD m hm5 hm).2
  exact ⟨hD, hNPD, hn3, hodd, hcomposite⟩

/-- Let `Q = ±1`, with `(P,Q)` nondegenerate and either `P` odd or `P` even and `Q = -1`.
Suppose `m` is an odd prime or a Lucas pseudoprime for `(P,Q)`, coprime to `PD` where
`D = P² - 4Q`. If `W = U_{2m}/P` is odd, then `N = |W|` equals `W`, the Jacobi symbols
`(D/N)` and `(D/m)` agree, and `2m` divides the Lucas pseudoprime index of `N`. -/
public theorem lucasU_two_mul_div_index (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (m : ℕ) (hm : (m.Prime ∧ Odd m) ∨ IsLucasPseudoprime L m)
    (hmD : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1)
    (hNodd : Odd (lucasU L (2 * m) / L.p)) (hpar : Odd L.p ∨ (Even L.p ∧ L.q = -1)) :
    let N := (lucasU L (2 * m) / L.p).natAbs
    (N : ℤ) = lucasU L (2 * m) / L.p ∧
      jacobiSym (L.p ^ 2 - 4 * L.q) N = jacobiSym (L.p ^ 2 - 4 * L.q) m ∧
      2 * m ∣ lucasPseudoprimeIndex L N := by
  obtain ⟨hP, hD, -⟩ := unit_q_parameters L hL hQ
  have hm1 : 1 < m := hm.elim (fun h => h.1.one_lt) (fun h => h.2.1)
  have hmodd : Odd m := hm.elim And.right And.left
  have hpos := quotient_pos L hP hD m (by omega)
  let N := (lucasU L (2 * m) / L.p).natAbs
  have hNz : (N : ℤ) = lucasU L (2 * m) / L.p :=
    Int.natAbs_of_nonneg hpos.le
  have htest : (m : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L m) := by
    rcases hm with hp | hp
    · exact prime_lucas_test L hQ m hp.1 hp.2 hmD
    · exact hp.2.2.2.2
  have hcong := quotient_modEq_of_lucas_test L hQ m hmodd hm1 hmD htest
  have hjac : jacobiSym (L.p ^ 2 - 4 * L.q) N =
      jacobiSym (L.p ^ 2 - 4 * L.q) m :=
    quotient_jacobi L hP hQ hD m hmodd hNodd hpar
  have hdelta := jacobiSym.eq_one_or_neg_one
    (Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hmD).of_mul_right_right.symm)
  have hidx : (lucasPseudoprimeIndex L N : ℤ) =
      (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) m := by
    simp only [lucasPseudoprimeIndex, hjac]
    apply Int.toNat_of_nonneg
    rcases hdelta with h | h <;> rw [h] <;> omega
  have hdivm : (m : ℤ) ∣ (lucasPseudoprimeIndex L N : ℤ) := by
    have hd := dvd_neg.mpr (Int.modEq_iff_dvd.mp hcong)
    rw [← hNz] at hd
    simpa only [hidx, neg_sub] using hd
  have hdivtwo : (2 : ℤ) ∣ (lucasPseudoprimeIndex L N : ℤ) := by
    rw [hidx]
    apply even_iff_two_dvd.mp
    apply ((Int.odd_natCast N).mpr hNodd.natAbs).sub_odd
    rcases hdelta with h | h
    · rw [h]; exact odd_one
    · rw [h]; exact odd_one.neg
  have hindex : 2 * m ∣ lucasPseudoprimeIndex L N := by
    have hd := ((Int.odd_natCast m).mpr hmodd).isCoprime_two.mul_dvd hdivm hdivtwo
    have hn : m * 2 ∣ lucasPseudoprimeIndex L N := by exact_mod_cast hd
    simpa only [mul_comm] using hn
  exact ⟨hNz, hjac, hindex⟩

/-- **$|U_{2m}/P|$ is a Lucas pseudoprime when $Q = \pm 1$.** Let $P$ and $Q$ be integers with
$Q = 1$ or $Q = -1$ such that the Lucas pair $(P, Q)$ is nondegenerate, let $U_n$ be the Lucas
sequence $U(P, Q)$, and let $D = P^2 - 4Q$. Let $m \ge 5$ be either an odd prime or a Lucas
pseudoprime for $(P, Q)$, with $\gcd(m, PD) = 1$ and with $3 \nmid m$ if $P$ is odd, and put
$N_2 = U_{2m}/P$. Then $D > 0$, $\gcd(N_2, PD) = 1$, and $3 \nmid N_2$ if $P$ is odd; and if $P$
is odd, or $P$ is even and $Q = -1$, then $|N_2|$ is a Lucas pseudoprime for $(P, Q)$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.6 (`integers-2025-A107-thm-6-6`). -/
public theorem lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (m : ℕ)
    (hm5 : 5 ≤ m) (hm : (m.Prime ∧ Odd m) ∨ IsLucasPseudoprime L m)
    (hmD : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1) (h3 : Odd L.p → ¬ 3 ∣ m) :
    0 < L.p ^ 2 - 4 * L.q ∧
      Int.gcd (lucasU L (2 * m) / L.p) (L.p * (L.p ^ 2 - 4 * L.q)) = 1 ∧
      (Odd L.p → ¬ 3 ∣ lucasU L (2 * m) / L.p) ∧
      (Odd L.p ∨ (Even L.p ∧ L.q = -1) →
        IsLucasPseudoprime L (lucasU L (2 * m) / L.p).natAbs)
    := by
  have hmodd : Odd m := by
    rcases hm with h | h
    · exact h.2
    · exact h.1
  obtain ⟨hD, hNPD, hn3, hNodd, hN1, hNprime⟩ :=
    quotient_candidate_properties L hL hQ m hm5 hmodd hmD h3
  refine ⟨hD, hNPD, hn3, ?_⟩
  intro hpar
  let N := (lucasU L (2 * m) / L.p).natAbs
  obtain ⟨hNz, -, hindex⟩ := lucasU_two_mul_div_index L hL hQ m hm hmD hNodd hpar
  have hND : Int.gcd (lucasU L (2 * m) / L.p) (L.p ^ 2 - 4 * L.q) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hNPD).of_mul_right_right
  have hNQD : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
    rw [hNz]
    rcases hQ with h | h <;>
      simpa only [h, one_mul, neg_one_mul, Int.gcd_neg] using hND
  refine ⟨hNodd.natAbs, hN1, hNprime, hNQD, ?_⟩
  have hNdiv : (N : ℤ) ∣ lucasU L (2 * m) := by
    have hd : (N : ℤ) ∣ lucasU L (2 * m) / L.p := by
      rw [← Int.dvd_natAbs]
    rw [← Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)]
    exact dvd_mul_of_dvd_right hd _
  exact hNdiv.trans ((lucasU_two_mul_and_lucasU_dvd L).2.2 _ _ hindex)

end MetaMathlibExt
