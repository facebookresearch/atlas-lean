/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality

/-! # Lucas pseudoprimes from even-index quotients

This module proves `isLucasPseudoprime_natAbs_lucasU_two_mul_div`. The proof
bounds the factors of the quotient, establishes coprimality, and uses quadratic
reciprocity and the Lucas congruences at `m` to prove divisibility at the pseudoprime index.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.5.
-/

namespace MetaMathlibExt

/-- A nondegenerate Lucas pair $(P,Q)$ with $P^2-4Q>0$ has $P\ne 0$. -/
public theorem nondegenerate_p_ne_zero (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hD : 0 < L.p ^ 2 - 4 * L.q) : L.p ≠ 0 := by
  intro hp
  have hq : (0 : ℝ) < -(L.q : ℝ) := by
    have h : L.q < 0 := by rw [hp] at hD; nlinarith
    exact_mod_cast neg_pos.mpr h
  let a : ℂ := Real.sqrt (-(L.q : ℝ))
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have hs : a ^ 2 = -(L.q : ℂ) := by
    dsimp [a]
    exact_mod_cast Real.sq_sqrt hq.le
  have hf : IsOfFinOrder (a / -a) := by
    rw [div_neg, div_self ha]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
  exact hL.2 a (-a) (by simp [hp]) (by linear_combination -hs) hf

private theorem lucasU_mod_q (L : LucasSequenceParams) (n : ℕ) :
    lucasU L (n + 1) ≡ L.p ^ n [ZMOD L.q] := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, lucasU_add_two]
    simpa only [sub_zero, pow_succ'] using
      (ih.mul_left L.p).sub ((dvd_mul_right L.q (lucasU L n)).modEq_zero_int)

private theorem coprime_lucasU_q (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (n : ℕ) (hn : 0 < n) : IsCoprime (lucasU L n) L.q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (lucasU_mod_q L k).symm
  have heq : lucasU L (k + 1) = L.p ^ k + L.q * t := by linear_combination ht
  rw [heq]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_pow_left_of_gcd_eq_one hcop)).add_mul_left_left t

private theorem quotient_recurrence (L : LucasSequenceParams) (hP : L.p ≠ 0) (n : ℕ) :
    lucasU L (2 * (n + 2)) / L.p =
      (L.p ^ 2 - 2 * L.q) * (lucasU L (2 * (n + 1)) / L.p) -
        L.q ^ 2 * (lucasU L (2 * n) / L.p) := by
  have h := (subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L) 2 0).1 n
  simp only [Nat.add_zero] at h
  have hv : lucasV L 2 = L.p ^ 2 - 2 * L.q := by simp [lucasV]; ring
  rw [hv] at h
  have he (k : ℕ) : L.p * (lucasU L (2 * k) / L.p) = lucasU L (2 * k) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 k)
  apply mul_left_cancel₀ hP
  rw [he]
  linear_combination h - (L.p ^ 2 - 2 * L.q) * he (n + 1) + L.q ^ 2 * he n

private theorem recurrence_growth (a b : ℤ) (w : ℕ → ℤ) (hb : 1 ≤ b)
    (ha : 2 * b + 1 ≤ a) (hw0 : w 0 = 1) (hw1 : b + 1 ≤ w 1)
    (hw : ∀ n, w (n + 2) = a * w (n + 1) - b ^ 2 * w n) (n : ℕ) :
    1 ≤ w n ∧ (b + 1) * w n ≤ w (n + 1) := by
  induction n with
  | zero => simpa only [hw0, mul_one] using And.intro (le_refl (1 : ℤ)) hw1
  | succ n ih =>
    have hn : 1 ≤ w (n + 1) := by nlinarith [mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ w n)]
    refine ⟨hn, ?_⟩
    rw [show n + 1 + 1 = n + 2 by omega, hw]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (by omega : 0 ≤ b)
    have hmul' := mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ w (n + 1))
    nlinarith [mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ w n)]

private theorem quotient_composite (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m) (hm : Odd m) :
    1 < lucasU L (2 * m) / L.p ∧
      1 < (lucasU L (2 * m) / L.p).natAbs ∧
      ¬ (lucasU L (2 * m) / L.p).natAbs.Prime := by
  let b := |L.q|
  let a := L.p ^ 2 - 2 * L.q
  have hb : 1 ≤ b := by
    have h := abs_pos.mpr L.q_ne_zero
    dsimp [b]
    omega
  have hp2 : 1 ≤ L.p ^ 2 := by have := sq_pos_of_ne_zero hP; omega
  have hbounds : 2 * b + 1 ≤ a ∧ b + 1 ≤ L.p ^ 2 - L.q ∧
      b + 1 ≤ L.p ^ 2 - 3 * L.q := by
    dsimp [a, b]
    rcases le_total 0 L.q with hq | hq
    · rw [abs_of_nonneg hq]
      constructor
      · omega
      · constructor <;> omega
    · rw [abs_of_nonpos hq]
      constructor
      · omega
      · constructor <;> omega
  let u (n : ℕ) := lucasU L (2 * n + 1)
  let v (n : ℕ) := lucasV L (2 * n + 1) / L.p
  have hv (n : ℕ) : L.p * v n = lucasV L (2 * n + 1) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).2 _ ⟨n, rfl⟩)
  have ha : lucasV L 2 = a := by dsimp [a]; simp [lucasV]; ring
  have hu0 : u 0 = 1 := rfl
  have hv0 : v 0 = 1 := by dsimp [v]; simp [lucasV, hP]
  have hu1 : b + 1 ≤ u 1 := by
    have he : u 1 = L.p ^ 2 - L.q := by dsimp [u]; simp [lucasU]; ring
    rw [he]
    exact hbounds.2.1
  have hv1 : b + 1 ≤ v 1 := by
    have he : v 1 = L.p ^ 2 - 3 * L.q := by
      apply mul_left_cancel₀ hP
      rw [hv]
      simp only [lucasV]
      ring
    rw [he]
    exact hbounds.2.2
  have huR (n : ℕ) : u (n + 2) = a * u (n + 1) - b ^ 2 * u n := by
    have h := (subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L) 2 1).1 n
    simpa only [u, ha, b, sq_abs] using h
  have hvR (n : ℕ) : v (n + 2) = a * v (n + 1) - b ^ 2 * v n := by
    have h := (subsequence_secondOrderRecurrence L (lucasV L) (lucasV_add_two L) 2 1).1 n
    rw [ha] at h
    apply mul_left_cancel₀ hP
    rw [hv]
    simp only [b, sq_abs]
    linear_combination h - a * hv (n + 1) + L.q ^ 2 * hv n
  obtain ⟨k, rfl⟩ := hm
  have hk : 1 ≤ k := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have huG := recurrence_growth a b u hb hbounds.1 hu0 hu1 huR j
  have hvG := recurrence_growth a b v hb hbounds.1 hv0 hv1 hvR j
  have huGt : 1 < u (j + 1) := by nlinarith
  have hvGt : 1 < v (j + 1) := by nlinarith
  have hfactor : lucasU L (2 * (2 * (j + 1) + 1)) / L.p = u (j + 1) * v (j + 1) := by
    apply mul_left_cancel₀ hP
    rw [Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 _),
      (lucasU_two_mul_and_lucasU_dvd L).1]
    dsimp [u]
    rw [mul_left_comm, hv]
  have hnat (x : ℤ) (hx : 0 ≤ x) : (x.natAbs : ℤ) = x := by
    simp only [Nat.cast_natAbs, Int.cast_id, abs_of_nonneg hx]
  rw [hfactor, Int.natAbs_mul]
  have huN : 1 < (u (j + 1)).natAbs := by exact_mod_cast (hnat _ (by omega : 0 ≤ u (j + 1)) ▸ huGt)
  have hvN : 1 < (v (j + 1)).natAbs := by exact_mod_cast (hnat _ (by omega : 0 ≤ v (j + 1)) ▸ hvGt)
  exact ⟨by nlinarith, by nlinarith, Nat.not_prime_mul (by omega) (by omega)⟩

private theorem quotient_mod_discr (L : LucasSequenceParams) (hP : L.p ≠ 0) (n : ℕ) :
    lucasU L (2 * (n + 1)) / L.p ≡ (n + 1 : ℕ) * L.q ^ n [ZMOD L.p ^ 2 - 4 * L.q] := by
  have hB : L.p ^ 2 - 2 * L.q ≡ 2 * L.q [ZMOD L.p ^ 2 - 4 * L.q] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by ring⟩
  have h0 : lucasU L 0 / L.p = 0 := by simp [lucasU]
  have h1 : lucasU L 2 / L.p = 1 := by simp [lucasU, hP]
  induction n using Nat.twoStepInduction with
  | zero => simp only [Nat.zero_add, Nat.cast_one, pow_zero, mul_one, h1]; rfl
  | one =>
    rw [quotient_recurrence L hP 0]
    simpa only [Nat.zero_add, h0, h1, mul_one, mul_zero, sub_zero, Nat.cast_ofNat,
      Nat.reduceAdd, pow_one] using hB
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, quotient_recurrence L hP (n + 1)]
    have h := (hB.mul ih1).sub (ih0.mul_left (L.q ^ 2))
    convert h using 1; push_cast; ring

private theorem jacobi_quotient_odd_discr (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0) (m : ℕ) (hm : Odd m)
    (hA : 0 ≤ lucasU L (2 * m) / L.p) (hodd : Odd (lucasU L (2 * m) / L.p).natAbs)
    (d : ℕ) (hd : d % 4 = 1) (hdD : (d : ℤ) ∣ L.p ^ 2 - 4 * L.q) :
    jacobiSym (d : ℤ) (lucasU L (2 * m) / L.p).natAbs = jacobiSym (d : ℤ) m := by
  have hQ : IsCoprime L.q (L.p ^ 2 - 4 * L.q) := by
    have h := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow_left (m := 2)
    convert (h.add_mul_left_left (-4)).symm using 1; ring
  have hQd := hQ.of_isCoprime_of_dvd_right hdD
  have hcast : ((lucasU L (2 * m) / L.p).natAbs : ℤ) = lucasU L (2 * m) / L.p := by
    simp only [Nat.cast_natAbs, Int.cast_id, abs_of_nonneg hA]
  have hmod : lucasU L (2 * m) / L.p ≡ (m : ℤ) * L.q ^ (m - 1) [ZMOD d] := by
    have h := (quotient_mod_discr L hP (m - 1)).of_dvd hdD
    have he : m - 1 + 1 = m := by have := hm.pos; omega
    simpa only [he] using h
  have hpow : jacobiSym (L.q ^ (m - 1)) d = 1 := by
    obtain ⟨k, hk⟩ := hm
    have he : m - 1 = 2 * k := by omega
    rw [he, mul_comm 2 k, pow_mul]
    exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp (hQd.pow_left (m := k)))
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hd hodd, hcast]
  calc
    jacobiSym (lucasU L (2 * m) / L.p) d = jacobiSym ((m : ℤ) * L.q ^ (m - 1)) d :=
      jacobiSym.mod_left' hmod
    _ = jacobiSym (m : ℤ) d := by rw [jacobiSym.mul_left, hpow, mul_one]
    _ = jacobiSym (d : ℤ) m := (jacobiSym.quadratic_reciprocity_one_mod_four hd hm).symm

private theorem quotient_jacobi (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : Odd m)
    (hA : 0 ≤ lucasU L (2 * m) / L.p) (hodd : Odd (lucasU L (2 * m) / L.p).natAbs)
    (hPQ : Odd L.p ∨ (L.p ≡ 0 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 4]) ∨
      (L.p ≡ 2 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 8])) :
    jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L (2 * m) / L.p).natAbs =
      jacobiSym (L.p ^ 2 - 4 * L.q) m := by
  let D := L.p ^ 2 - 4 * L.q
  let N := (lucasU L (2 * m) / L.p).natAbs
  change 0 < D at hD
  have hcastA : (N : ℤ) = lucasU L (2 * m) / L.p := by
    simp only [N, Nat.cast_natAbs, Int.cast_id, abs_of_nonneg hA]
  have hfour (n : ℕ) (hn : Odd n) : jacobiSym 4 n = 1 := by
    have hc : Int.gcd 2 n = 1 := by exact_mod_cast hn.coprime_two_left
    simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using jacobiSym.sq_one' hc
  rcases hPQ with hp | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hc : (D.natAbs : ℤ) = D := by simp only [Nat.cast_natAbs, Int.cast_id, abs_of_pos hD]
    have hd : D.natAbs % 4 = 1 := by
      have hs := Int.sq_emod_four_eq_one_of_odd hp
      have h : (D.natAbs : ℤ) % 4 = 1 := by rw [hc]; dsimp [D]; omega
      exact_mod_cast h
    have h := jacobi_quotient_odd_discr L hcop hP m hm hA hodd D.natAbs hd
      (by simpa only [hc] using dvd_refl D)
    simpa only [hc] using h
  · obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp hp
    obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hq
    let d : ℤ := 4 * k ^ 2 + 4 * s + 1
    have he : D = 4 * d := by dsimp [D, d]; rw [hk]; linear_combination 4 * hs
    have hdpos : 0 < d := by change 0 < D at hD; rw [he] at hD; omega
    have hc : (d.natAbs : ℤ) = d := by simp only [Nat.cast_natAbs, Int.cast_id, abs_of_pos hdpos]
    have hd : d.natAbs % 4 = 1 := by
      have h : (d.natAbs : ℤ) % 4 = 1 := by rw [hc]; dsimp [d]; omega
      exact_mod_cast h
    have hdD : (d.natAbs : ℤ) ∣ D := by rw [hc, he]; exact dvd_mul_left d 4
    have hj := jacobi_quotient_odd_discr L hcop hP m hm hA hodd d.natAbs hd hdD
    change jacobiSym D N = jacobiSym D m
    rw [he, jacobiSym.mul_left, jacobiSym.mul_left, hfour N hodd, hfour m hm,
      one_mul, one_mul]
    simpa only [hc] using hj
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hp
    have hr : Odd (1 - 2 * k) := ⟨-k, by ring⟩
    obtain ⟨t, ht⟩ := Int.eight_dvd_sq_sub_one_of_odd hr
    obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hq
    let d : ℤ := 4 * (t + s) + 1
    have he : D = 8 * d := by
      have hp' : L.p = 2 * (1 - 2 * k) := by linear_combination -hk
      dsimp [D, d]
      rw [hp']
      linear_combination 4 * ht + 4 * hs
    have hdpos : 0 < d := by change 0 < D at hD; rw [he] at hD; omega
    have hc : (d.natAbs : ℤ) = d := by simp only [Nat.cast_natAbs, Int.cast_id, abs_of_pos hdpos]
    have hd : d.natAbs % 4 = 1 := by
      have h : (d.natAbs : ℤ) % 4 = 1 := by rw [hc]; dsimp [d]; omega
      exact_mod_cast h
    have hdD : (d.natAbs : ℤ) ∣ D := by rw [hc, he]; exact dvd_mul_left d 8
    have hj := jacobi_quotient_odd_discr L hcop hP m hm hA hodd d.natAbs hd hdD
    have hmod : (N : ℤ) ≡ (m : ℤ) [ZMOD 8] := by
      rw [hcastA]
      have h := (quotient_mod_discr L hP (m - 1)).of_dvd
        (show (8 : ℤ) ∣ D from he ▸ dvd_mul_right 8 d)
      have hm1 : m - 1 + 1 = m := by have := hm.pos; omega
      have hme : Even (m - 1) := by obtain ⟨r, hr⟩ := hm; exact ⟨r, by omega⟩
      rw [hm1] at h
      have hqpow := (hq.pow (m - 1)).mul_left (m : ℤ)
      simpa only [hme.neg_one_pow, mul_one] using h.trans hqpow
    have hnatmod : N % 8 = m % 8 := by
      change (N : ℤ) % 8 = (m : ℤ) % 8 at hmod
      exact_mod_cast hmod
    have htwo : jacobiSym 2 N = jacobiSym 2 m := by
      rw [jacobiSym.at_two hodd, jacobiSym.at_two hm, ZMod.χ₈_nat_mod_eight N,
        ZMod.χ₈_nat_mod_eight m, hnatmod]
    change jacobiSym D N = jacobiSym D m
    rw [he, show (8 : ℤ) = 4 * 2 by norm_num]
    simp only [jacobiSym.mul_left, hfour N hodd, hfour m hm, one_mul, htwo]
    simpa only [hc] using congrArg (fun z : ℤ => jacobiSym 2 m * z) hj

private theorem prime_lucas_congruences (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (hD : Int.gcd p (L.p ^ 2 - 4 * L.q) = 1) :
    lucasU L p ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p [ZMOD p] ∧
      lucasV L p ≡ L.p [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) K
  have hi : Function.Injective ι := ι.injective
  have hι (z : ℤ) : ι (z : ZMod p) = (z : K) := map_intCast ι z
  let D := L.p ^ 2 - 4 * L.q
  have hDu : IsUnit (D : ZMod p) := by
    have hc := (Int.isCoprime_iff_gcd_eq_one.mpr hD).intCast (R := ZMod p)
    simpa only [Int.cast_natCast, ZMod.natCast_self, isCoprime_zero_left] using hc
  have hDK : (D : K) ≠ 0 := by
    rw [← hι]
    exact (hDu.map ι).ne_zero
  have hnot : p ≠ 2 := by
    intro hp2
    rw [hp2] at hodd
    exact (by decide : ¬ Odd (2 : ℕ)) hodd
  have htwoZ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hnot ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have htwo : (2 : K) ≠ 0 := by
    rw [← map_ofNat ι 2]
    simpa only [map_zero] using hi.ne htwoZ
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (D : K) (by decide : 0 < 2)
  have hwne : w ≠ 0 := by intro hz; rw [hz, zero_pow (by decide)] at hw; exact hDK hw.symm
  have hconst (z : ℤ) : (z : K) ^ p = z := by
    rw [← hι, ← map_pow, ZMod.pow_card]
  have heuler : (D : K) ^ (p / 2) = (legendreSym p D : K) := by
    rw [← hι, ← hι, ← map_pow, ← legendreSym.eq_pow]
  have hwp : w ^ p = (legendreSym p D : K) * w := by
    have he : p = 2 * (p / 2) + 1 := by have := Nat.odd_iff.mp hodd; omega
    calc
      w ^ p = w ^ (2 * (p / 2) + 1) := congrArg (w ^ ·) he
      _ = (legendreSym p D : K) * w := by rw [pow_succ, pow_mul, hw, heuler]
  have htwoPow : (2 : K) ^ p = 2 := by simpa only [Int.cast_ofNat] using hconst 2
  let α := ((L.p : K) + w) / 2
  let β := ((L.p : K) - w) / 2
  have hsum : α + β = L.p := by dsimp [α, β]; field_simp; ring
  have hprod : α * β = L.q := by
    have hw' : w ^ 2 = (L.p : K) ^ 2 - 4 * L.q := by
      simpa only [D, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using hw
    dsimp [α, β]
    field_simp
    linear_combination -hw'
  have hdiff : α - β = w := by dsimp [α, β]; field_simp; ring
  have hne : α ≠ β := by intro h; rw [h, sub_self] at hdiff; exact hwne hdiff.symm
  have hαp : α ^ p = ((L.p : K) + (legendreSym p D : K) * w) / 2 := by
    dsimp [α]
    rw [div_pow, add_pow_char, hconst, hwp, htwoPow]
  have hβp : β ^ p = ((L.p : K) - (legendreSym p D : K) * w) / 2 := by
    dsimp [β]
    rw [div_pow, sub_pow_char, hconst, hwp, htwoPow]
  have hbinet := (lucas_binet_formulas_of_field L α β hsum hprod).1 hne p
  have hU : (lucasU L p : K) = (legendreSym p D : K) := by
    rw [hbinet.1, hαp, hβp, hdiff]
    field_simp
    ring
  have hV : (lucasV L p : K) = (L.p : K) := by
    rw [hbinet.2, hαp, hβp]
    field_simp
    ring
  have hcong (x y : ℤ) (h : (x : K) = (y : K)) : x ≡ y [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff x y p).mp
    apply hi
    simpa only [hι] using h
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact ⟨hcong _ _ hU, hcong _ _ hV⟩

/-- **Lucas pseudoprimes from even-index Lucas terms divided by P.** Let $U$ be the Lucas sequence
with parameters $P$ and $Q$ forming a nondegenerate Lucas pair, with $\gcd(P, Q) = 1$ and
$D = P^2 - 4Q > 0$. Let $m \ge 5$ be either an odd prime or a Frobenius pseudoprime with
parameters $P, Q$, such that $\gcd(m, PQD) = 1$, and $3 \nmid m$ if $P$ and $Q$ are both odd.
Suppose that $P$ is odd, or $P \equiv 0 \pmod 4$ and $Q \equiv -1 \pmod 4$, or
$P \equiv 2 \pmod 4$ and $Q \equiv -1 \pmod 8$. Then $N_2 = |U_{2m}/P|$ is a Lucas pseudoprime
with parameters $P, Q$.

Here $U_{2m}/P$ is the integer quotient, exact because $P \mid U_{2m}$; by Lemma 6.1 it is
positive, so $N_2 = U_{2m}/P$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.5 (`integers-2025-A107-thm-6-5`). -/
public theorem isLucasPseudoprime_natAbs_lucasU_two_mul_div
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m)
    (hm : (m.Prime ∧ Odd m) ∨ IsLucasFrobeniusPseudoprime L m)
    (hmD : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m)
    (hPQ : Odd L.p ∨ (L.p ≡ 0 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 4]) ∨
      (L.p ≡ 2 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 8])) :
    IsLucasPseudoprime L (lucasU L (2 * m) / L.p).natAbs
 := by
  let A := lucasU L (2 * m) / L.p
  let N := A.natAbs
  have hP := nondegenerate_p_ne_zero L hL hD
  have hmOdd : Odd m := hm.elim And.right (fun h => h.2.1.1)
  have hcomp := quotient_composite L hP hD m hm5 hmOdd
  have hApos : 0 ≤ A := by dsimp [A]; omega
  have hNcast : (N : ℤ) = A := by simp only [N, Nat.cast_natAbs, Int.cast_id, abs_of_nonneg hApos]
  have hpar := odd_lucasU_coprime_discr L hcop hP m hmOdd hmD h3
  have hOddN : Odd N := hpar.2.1.natAbs
  have hquot : L.p * A = lucasU L (2 * m) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)
  have hAU : A ∣ lucasU L (2 * m) := ⟨L.p, by simpa only [mul_comm] using hquot.symm⟩
  have hAQ : IsCoprime A L.q :=
    (coprime_lucasU_q L hcop (2 * m) (by omega)).of_isCoprime_of_dvd_left hAU
  have hQD : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
    have h := Int.isCoprime_iff_gcd_eq_one.mp
      (hAQ.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hpar.2.2.2))
    simpa only [N, Int.gcd, Int.natAbs_natCast] using h
  have hcongs : lucasU L m ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD m] ∧
      lucasV L m ≡ L.p [ZMOD m] := by
    rcases hm with ⟨hp, ho⟩ | hf
    · exact prime_lucas_congruences L m hp ho
        (Int.isCoprime_iff_gcd_eq_one.mp
          (Int.isCoprime_iff_gcd_eq_one.mpr hmD).of_mul_right_right)
    · exact ⟨hf.2.2.1.2.2.2.2, hf.2.2.2.1.2.2.2.2⟩
  have hmodA : A ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD m] := by
    have h := hcongs.1.mul hcongs.2
    rw [← (lucasU_two_mul_and_lucasU_dvd L).1 m, ← hquot] at h
    have hd : (m : ℤ) ∣ (jacobiSym (L.p ^ 2 - 4 * L.q) m - A) * L.p := by
      convert Int.modEq_iff_dvd.mp h using 1; ring
    have hc := (Int.isCoprime_iff_gcd_eq_one.mpr hmD).of_mul_right_left.of_mul_right_left
    exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right hd)
  have hj := quotient_jacobi L hcop hP hD m hmOdd hApos hOddN hPQ
  have hmodN : (N : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) N [ZMOD m] := by
    rw [hNcast, hj]
    exact hmodA
  have hδ := jacobiSym.eq_one_or_neg_one
    (Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hQD).of_mul_right_right.symm)
  have hδOdd : Odd (jacobiSym (L.p ^ 2 - 4 * L.q) N) := by
    rcases hδ with h | h <;> rw [h] <;> decide
  have hOddNZ : Odd (N : ℤ) := by exact_mod_cast hOddN
  have hTwo : (2 : ℤ) ∣ (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N :=
    even_iff_two_dvd.mp (hOddNZ.sub_odd hδOdd)
  have hM : (m : ℤ) ∣ (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N :=
    Int.modEq_iff_dvd.mp hmodN.symm
  have hcTwo : IsCoprime (2 : ℤ) (m : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
    (by exact_mod_cast hmOdd.coprime_two_left)
  have hidxNonneg : 0 ≤ (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N := by
    rcases hδ with h | h <;> rw [h] <;> have := hcomp.2.1 <;> change 1 < N at this <;> omega
  have hidxCast : (lucasPseudoprimeIndex L N : ℤ) =
      (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N := Int.toNat_of_nonneg hidxNonneg
  have hidxDvd : 2 * m ∣ lucasPseudoprimeIndex L N := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Nat.cast_ofNat, hidxCast]
    exact hcTwo.mul_dvd hTwo hM
  refine ⟨hOddN, hcomp.2.1, hcomp.2.2, hQD, ?_⟩
  have hNU : (N : ℤ) ∣ lucasU L (2 * m) := hNcast ▸ hAU
  exact hNU.trans ((lucasU_two_mul_and_lucasU_dvd L).2.2 _ _ hidxDvd)

end MetaMathlibExt
