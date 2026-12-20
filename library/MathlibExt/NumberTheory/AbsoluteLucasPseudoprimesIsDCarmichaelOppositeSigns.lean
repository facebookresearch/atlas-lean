/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.Algebra.Polynomial.PrimeValueConditions
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimes
public import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.ThreePrimeDCarmichael
public import MathlibExt.NumberTheory.ThreePrimeDCarmichaelDivisibility
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bi-Carmichael numbers for opposite signs

The theorem `MetaMathlibExt.isDCarmichael_opposite_signs` proves that opposite global
Jacobi signs force opposite local signs, an odd number of prime factors, and exclusion of three.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma coprime_traces {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ∃ B : ℤ, ∀ t : ℤ, ∃ Q : ℤ,
      (B + 4 * D * t) ^ 2 - 4 * Q = D ∧ IsCoprime (B + 4 * D * t) Q := by
  let d := D / 4
  rcases hD with h | h
  · have hd : D = 4 * d := by dsimp [d]; omega
    refine ⟨2 * (1 + d), fun t => ?_⟩
    let u := 1 + d * (1 + 8 * t)
    have hu : 2 * (1 + d) + 4 * D * t = 2 * u := by rw [hd]; dsimp [u]; ring
    rw [hu]
    refine ⟨u ^ 2 - d, by rw [hd]; ring, IsCoprime.mul_left ?_ ?_⟩
    · rw [Int.isCoprime_two_left, Int.odd_iff]
      dsimp [u]
      have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hd2 with h2 | h2 <;> simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, h2]
    · have hc : IsCoprime u d := by simp [u, isCoprime_one_left]
      simpa only [pow_two, IsCoprime.mul_sub_left_right_iff] using hc
  · have hd : D = 4 * d + 1 := by dsimp [d]; omega
    refine ⟨1, fun t => ?_⟩
    let P := 1 + 4 * D * t
    let Q := -d + 2 * D * t + 4 * D ^ 2 * t ^ 2
    have hdisc : P ^ 2 - 4 * Q = D := by dsimp [P, Q]; linear_combination -hd
    refine ⟨Q, hdisc, ?_⟩
    have hc : IsCoprime P D := by
      dsimp [P]
      rw [show 4 * D * t = D * (4 * t) by ring]
      simp [isCoprime_one_left]
    obtain ⟨a, b, hab⟩ := hc
    refine ⟨a + b * P, -4 * b, ?_⟩
    linear_combination hab + b * hdisc

private lemma lucas_even_mod (s : LucasSequenceParams) {m : ℕ}
    (hP : (s.p : ZMod m) ^ 2 = 0) (k : ℕ) :
    (lucasU s (2 * k + 2) : ZMod m) = (k + 1 : ℕ) * s.p * (-s.q : ZMod m) ^ k ∧
      (s.p : ZMod m) * lucasU s (2 * k + 1) = s.p * (-s.q : ZMod m) ^ k := by
  induction k with
  | zero => simp [lucasU]
  | succ k ih =>
    have hO : (s.p : ZMod m) * lucasU s (2 * (k + 1) + 1) =
        s.p * (-s.q : ZMod m) ^ (k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, lucasU_add_two]
      push_cast
      calc
        _ = (s.p : ZMod m) ^ 2 * lucasU s (2 * k + 2) -
            s.q * (s.p * lucasU s (2 * k + 1)) := by ring
        _ = s.p * (-s.q : ZMod m) ^ (k + 1) := by rw [hP, ih.2, pow_succ]; ring
    refine ⟨?_, hO⟩
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, lucasU_add_two]
    push_cast
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, hO, ih.1]
    push_cast
    rw [pow_succ]
    ring

private lemma carmichael_squarefree {D : ℤ} {n : ℕ} (h : IsDCarmichael D n) :
    Squarefree n := by
  classical
  have hn : n ≠ 0 := by have := h.2.2.1; omega
  have hc := h.2.2.2.2.1
  have h4 : IsCoprime (4 : ℤ) n := by
    have ht : IsCoprime (2 : ℤ) n := Int.isCoprime_two_left.mpr (by exact_mod_cast h.2.1)
    simpa using ht.mul_left ht
  obtain ⟨B, hB⟩ := coprime_traces h.1
  obtain ⟨u, v, huv⟩ := h4.mul_left hc
  let r : ℤ := ∏ q ∈ n.primeFactors, (q : ℤ)
  let t := u * (r - B)
  let P := B + 4 * D * t
  have hPr : (n : ℤ) ∣ P - r := by
    refine ⟨-v * (r - B), ?_⟩
    dsimp [P, t]
    linear_combination (r - B) * huv
  have hqP (q : ℕ) (hq : q ∈ n.primeFactors) : (q : ℤ) ∣ P := by
    have hqr : (q : ℤ) ∣ r := Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hq
    have hqn : (q : ℤ) ∣ n := by exact_mod_cast Nat.dvd_of_mem_primeFactors hq
    exact (dvd_add (dvd_trans hqn hPr) hqr).trans (by simp)
  obtain ⟨Q, hdisc, hPQ⟩ := hB t
  have hQn : IsCoprime Q n := by
    apply IsCoprime.symm
    apply isCoprime_of_prime_dvd (by simp [hn])
    intro q hq hqn
    have hqp : q ∣ P := by
      have hp : q.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hq
      have hd : q.natAbs ∣ n := by simpa using Int.natAbs_dvd_natAbs.mpr hqn
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
      exact Int.natAbs_dvd.mp (hqP q.natAbs hmem)
    have hDq := hc.of_isCoprime_of_dvd_right hqn
    intro hd
    have : q ∣ D := by
      rw [← hdisc]
      exact dvd_sub (dvd_pow hqp (by decide)) (dvd_mul_of_dvd_right hd 4)
    exact hq.not_isUnit (hDq.isUnit_of_dvd' this dvd_rfl)
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, isCoprime_zero_left] at hQn
    have := Int.isUnit_iff.mp hQn
    have := h.2.2.1
    omega
  let s : LucasSequenceParams := ⟨P, Q, hQ0⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hpP : (p : ℤ) ∣ P := hqP p hmem
  have hppn : (p : ℤ) ^ 2 ∣ n := by
    simpa only [pow_two] using (show (p : ℤ) * p ∣ n by exact_mod_cast hpp)
  have hppP : ¬ (p : ℤ) ^ 2 ∣ P := by
    intro hd
    have hrr : (p : ℤ) ^ 2 ∣ r := by
      convert dvd_sub hd (dvd_trans hppn hPr) using 1
      ring
    have hr : r = p * ∏ q ∈ n.primeFactors.erase p, (q : ℤ) := by
      dsimp [r]
      exact (Finset.mul_prod_erase _ _ hmem).symm
    rw [hr, pow_two, mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)] at hrr
    have hco : IsCoprime (∏ q ∈ n.primeFactors.erase p, (q : ℤ)) p := by
      apply IsCoprime.prod_left
      intro q hq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase hq)) hp).mpr (Finset.ne_of_mem_erase hq)).isCoprime
    have := Int.isUnit_iff.mp (hco.isUnit_of_dvd' hrr dvd_rfl)
    have := hp.two_le
    omega
  have hP2 : (s.p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast pow_dvd_pow_of_dvd hpP 2
  have he := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hc)
  have hi : ∃ k : ℕ, (n : ℤ) - jacobiSym D n = 2 * (k + 1) := by
    obtain ⟨a, ha⟩ := h.2.1
    rcases he with he | he
    · refine ⟨a - 1, ?_⟩
      have := h.2.2.1
      rw [he]
      omega
    · refine ⟨a, ?_⟩
      rw [he]
      omega
  obtain ⟨k, hk⟩ := hi
  have hidx : ((n : ℤ) - jacobiSym D n).toNat = 2 * k + 2 := by omega
  have hU := h.2.2.2.2.2 s hPQ hdisc hQn
  rw [hidx] at hU
  have hz : (lucasU s (2 * k + 2) : ZMod (p ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans (by simpa using hppn) hU)
  rw [(lucas_even_mod s hP2 k).1] at hz
  have hd : (p : ℤ) ^ 2 ∣ (k + 1 : ℕ) * P * (-Q) ^ k := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((k + 1 : ℕ) * P * (-Q) ^ k) (p ^ 2)).mp (by push_cast; simpa [s] using hz)
  obtain ⟨a, ha⟩ := hpP
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hda
    apply hppP
    rw [ha, pow_two]
    exact mul_dvd_mul_left _ hda
  have hd' : (p : ℤ) ∣ (k + 1 : ℕ) * a * (-Q) ^ k := by
    rw [ha, pow_two] at hd
    apply (mul_dvd_mul_iff_left (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp
    convert hd using 1; ring
  have hcp : IsCoprime Q (p : ℤ) :=
    hQn.of_isCoprime_of_dvd_right (by exact_mod_cast hpn)
  have hd'' : (p : ℤ) ∣ (k + 1 : ℕ) * a := hcp.symm.neg_right.pow_right.dvd_of_dvd_mul_right hd'
  have hdK : (p : ℤ) ∣ (k + 1 : ℕ) :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd'').resolve_right hpa
  have hdidx : (p : ℤ) ∣ (n : ℤ) - jacobiSym D n := by
    rw [hk]
    exact dvd_mul_of_dvd_right hdK 2
  have hdSign : (p : ℤ) ∣ jacobiSym D n := by
    convert dvd_sub (show (p : ℤ) ∣ (n : ℤ) by exact_mod_cast hpn) hdidx using 1
    ring
  have hdOne : (p : ℤ) ∣ 1 := by
    rcases he with he | he <;> simpa only [he, dvd_neg] using hdSign
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hdOne)

private lemma local_divisibility {D : ℤ} {n p : ℕ} (h : IsDCarmichael D n)
    (hsf : Squarefree n) (hp : p ∈ n.primeFactors) :
    (p : ℤ) - jacobiSym D p ∣ (n : ℤ) - jacobiSym D n := by
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hn : n / p * p = n := Nat.div_mul_cancel hpn
  have hcop : (n / p).Coprime p := Nat.coprime_of_squarefree_mul (by rwa [hn])
  have hd := threeQR_isDCarmichael_iff.cofactor_dvd (Nat.prime_of_mem_primeFactors hp)
    hcop (by rwa [hn])
  have hm0 : n / p ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hn
    exact hsf.ne_zero hn.symm
  have hj := jacobiSym.mul_right' D hm0 (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hn] at hj
  rw [hj]
  conv_rhs => lhs; rw [← hn, Nat.cast_mul]
  convert dvd_add (dvd_mul_left ((p : ℤ) - jacobiSym D p) ((n / p : ℕ) : ℤ))
    (dvd_mul_of_dvd_left hd (jacobiSym D p)) using 1
  ring

private lemma local_sign {D : ℤ} {n p : ℕ} (h : IsDCarmichael D n)
    (hp : p ∈ n.primeFactors) : jacobiSym D p = 1 ∨ jacobiSym D p = -1 := by
  exact jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp
    (h.2.2.2.2.1.of_isCoprime_of_dvd_right
      (by exact_mod_cast Nat.dvd_of_mem_primeFactors hp)))

private lemma equal_sign_prime {D D' : ℤ} {n p : ℕ} (h : IsDCarmichael D n)
    (h' : IsDCarmichael D' n) (hs : jacobiSym D n ≠ jacobiSym D' n)
    (hsf : Squarefree n) (hp : p ∈ n.primeFactors)
    (he : jacobiSym D p = jacobiSym D' p) : p = 3 := by
  have hd := local_divisibility h hsf hp
  have hd' := local_divisibility h' hsf hp
  rw [← he] at hd'
  have hsub := dvd_sub hd hd'
  have hsign := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp h.2.2.2.2.1)
  have hsign' := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp h'.2.2.2.2.1)
  have hd2 : (p : ℤ) - jacobiSym D p ∣ 2 := by
    rcases hsign with ha | ha <;> rcases hsign' with hb | hb <;>
      simp only [ha, hb] at hs hsub
    · exact (hs rfl).elim
    · convert dvd_neg.mpr hsub using 1; ring
    · convert hsub using 1; ring
    · exact (hs rfl).elim
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hd2
  have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp2 := h.2.1.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  rcases local_sign h hp with he | he <;> rw [he] at hle <;> omega

private lemma excludes_three {D D' : ℤ} {n : ℕ} (h : IsDCarmichael D n)
    (h' : IsDCarmichael D' n) (hs : jacobiSym D n ≠ jacobiSym D' n)
    (hsf : Squarefree n) : ¬ 3 ∣ n := by
  classical
  intro h3
  have hm3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, h3, hsf.ne_zero⟩
  have hex : ∃ p ∈ n.primeFactors, p ≠ 3 := by
    by_contra! hall
    have hf : n.primeFactors = {3} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hm3, hall⟩
    have hn := Nat.prod_primeFactors_of_squarefree hsf
    rw [hf] at hn
    simp only [Finset.prod_singleton] at hn
    exact h.2.2.2.1 (hn ▸ Nat.prime_three)
  obtain ⟨p, hp, hp3⟩ := hex
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he : jacobiSym D p ≠ jacobiSym D' p :=
    fun he => hp3 (equal_sign_prime h h' hs hsf hp he)
  have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hn3 : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hpp).mp hd with he | he <;> omega
    omega
  have hd := local_divisibility h hsf hp
  have hd' := local_divisibility h' hsf hp
  have hdiv : (3 : ℤ) ∣ (n : ℤ) - jacobiSym D n ∨
      (3 : ℤ) ∣ (n : ℤ) - jacobiSym D' n := by
    have hmod : (p : ℤ) % 3 = 1 ∨ (p : ℤ) % 3 = 2 := by exact_mod_cast hpmod
    rcases local_sign h hp with ha | ha <;> rcases local_sign h' hp with hb | hb <;>
      rcases hmod with hm | hm <;> simp only [ha, hb] at he hd hd' <;>
      try contradiction
    all_goals first
      | exact Or.inl (dvd_trans (by omega) hd)
      | exact Or.inr (dvd_trans (by omega) hd')
  have hn3 : (3 : ℤ) ∣ n := by exact_mod_cast h3
  rcases hdiv with hd | hd
  · have hsig : (3 : ℤ) ∣ jacobiSym D n := by
      convert dvd_sub hn3 hd using 1; ring
    rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp h.2.2.2.2.1)
      with ha | ha <;> rw [ha] at hsig <;> norm_num at hsig
  · have hsig : (3 : ℤ) ∣ jacobiSym D' n := by
      convert dvd_sub hn3 hd using 1; ring
    rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp h'.2.2.2.2.1)
      with ha | ha <;> rw [ha] at hsig <;> norm_num at hsig

private lemma jacobi_prime_product (D : ℤ) (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    jacobiSym D (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym D p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      jacobiSym.mul_right' D (hp p (by simp)).ne_zero
        (Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q (by simp [hq])).ne_zero)),
      ih (fun q hq => hp q (by simp [hq]))]

end Helpers

/-- **Bi-Carmichael numbers for signatures of opposite signs.** Let $D$ and $D'$ be integers and
let $n$ be both a $D$-Carmichael and a $D'$-Carmichael number whose Jacobi symbols satisfy
$\left(\frac{D}{n}\right) \ne \left(\frac{D'}{n}\right)$. Then
$\left(\frac{D'}{p}\right) = -\left(\frac{D}{p}\right)$ for every prime $p \mid n$, the number of
distinct prime factors of $n$ is odd, and $3 \nmid n$.

This reads the paper's $n \in C(\sigma) \cap C(\sigma')$ as $n$ being $D$-Carmichael with
signature $\sigma$ and $D'$-Carmichael with signature $\sigma'$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 12 (`integers-2026-A102-thm-12`). -/
public theorem isDCarmichael_opposite_signs {D D' : ℤ} {n : ℕ} (h : IsDCarmichael D n)
    (h' : IsDCarmichael D' n)
    (hs : jacobiSym D n ≠ jacobiSym D' n) :
    (∀ p ∈ n.primeFactors, jacobiSym D' p = -jacobiSym D p) ∧ Odd n.primeFactors.card ∧
      ¬ 3 ∣ n
    := by
  classical
  have hsf := carmichael_squarefree h
  have hn3 := excludes_three h h' hs hsf
  have hlocal : ∀ p ∈ n.primeFactors, jacobiSym D' p = -jacobiSym D p := by
    intro p hp
    have he : jacobiSym D p ≠ jacobiSym D' p := by
      intro he
      have hp3 := equal_sign_prime h h' hs hsf hp he
      exact hn3 (hp3 ▸ Nat.dvd_of_mem_primeFactors hp)
    rcases local_sign h hp with ha | ha <;> rcases local_sign h' hp with hb | hb <;>
      simp_all
  refine ⟨hlocal, ?_, hn3⟩
  have hj (E : ℤ) : jacobiSym E n = ∏ p ∈ n.primeFactors, jacobiSym E p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact jacobi_prime_product E _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hprod : jacobiSym D' n = (-1 : ℤ) ^ n.primeFactors.card * jacobiSym D n := by
    rw [hj D', hj D]
    rw [Finset.prod_congr rfl hlocal]
    exact Finset.prod_neg _
  by_contra ho
  have hev : Even n.primeFactors.card := Nat.not_odd_iff_even.mp ho
  rw [hev.neg_one_pow] at hprod
  exact hs (by simpa using hprod.symm)

end

end MetaMathlibExt
