/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.Data.ZMod.Units

/-! # From strong Lucas to Frobenius pseudoprimes when $Q = \pm 1$

This module proves `isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime`: if $(P, Q)$ is a
nondegenerate Lucas pair with $Q = \pm 1$ and $D = P^2 - 4Q$, then every strong Lucas pseudoprime
$N$ with parameters $P, Q$ and $\gcd(N, PD) = 1$ is a Frobenius pseudoprime with parameters
$P, Q$.

The proof first shows that every strong Lucas pseudoprime is an Euler–Lucas pseudoprime
(`isEulerLucasPseudoprime_of_isStrongLucasPseudoprime`, the source's Theorem 3.12).
For an odd prime $p$ not dividing $QD$
and $2k = p - (D/p)$, a computation in $\mathbb{F}_p[\sqrt{D}]$ with the Frobenius map and
Euler's criterion gives $p \mid U_k$ when $(Q/p) = 1$ and $p \mid V_k$ when $(Q/p) = -1$.
Write $N - (D/N) = 2^s d$ with $d$ odd. If $N \mid U_d$, the rank of appearance of every prime
factor $p$ of $N$ is odd, so $(Q/p) = 1$ and $(Q/N) = 1$. If $N \mid V_{2^r d}$ with $r < s$, the
rank of appearance of $p$ is $2^{r+1}$ times an odd number, which fixes $p$ modulo $2^{r+2}$ in
terms of $(D/p)$ and $(Q/p)$; multiplying these congruences over the prime factors of $N$ shows
that $(Q/N) = -1$ exactly when $r = s - 1$. Since $Q = \pm 1$, $N$ is also an Euler pseudoprime
to the base $Q$, and Theorem 3.18 (`isLucasFrobeniusPseudoprime_of_isEulerLucasPseudoprime`)
gives the conclusion.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25
  (2025), Article A107, pp. 1–32, Theorem 3.12, Theorem 3.18 and Theorem 3.19.
-/

namespace MetaMathlibExt

/-- If $a + b = P$ and $ab = Q$ in a commutative ring, then $U_n (a - b) = a^n - b^n$ and
$V_n = a^n + b^n$. -/
private theorem lucas_binet {R : Type*} [CommRing R] (L : LucasSequenceParams) (a b : R)
    (hab : a + b = L.p) (hmul : a * b = L.q) (n : ℕ) :
    (lucasU L n : R) * (a - b) = a ^ n - b ^ n ∧ (lucasV L n : R) = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU, lucasV, one_add_one_eq_two]
  | one =>
    simp only [lucasU, lucasV]
    push_cast
    exact ⟨by ring, by linear_combination -hab⟩
  | more n ih0 ih1 =>
    have hV : lucasV L (n + 2) = L.p * lucasV L (n + 1) - L.q * lucasV L n := rfl
    rw [lucasU_add_two, hV]
    push_cast
    constructor
    · linear_combination (L.p : R) * ih1.1 - (L.q : R) * ih0.1 -
        (a ^ (n + 1) - b ^ (n + 1)) * hab + (a ^ n - b ^ n) * hmul
    · linear_combination (L.p : R) * ih1.2 - (L.q : R) * ih0.2 -
        (a ^ (n + 1) + b ^ (n + 1)) * hab + (a ^ n + b ^ n) * hmul

/-- Euler's criterion for Lucas sequences: for an odd prime $p$ not dividing $QD$ and
$2k = p - (D/p)$, $p \mid U_k$ if $(Q/p) = 1$ and $p \mid V_k$ if $(Q/p) = -1$. The proof works
in $\mathbb{F}_p[w]$ with $w^2 = D$, where $\alpha, \beta = (P \pm w)/2$ and
$w^p = (D/p) w$. -/
private theorem prime_dvd_lucas_half (L : LucasSequenceParams) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) (hD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q) (k : ℕ)
    (hk : 2 * (k : ℤ) = p - legendreSym p (L.p ^ 2 - 4 * L.q)) :
    (legendreSym p L.q = 1 → (p : ℤ) ∣ lucasU L k) ∧
      (legendreSym p L.q = -1 → (p : ℤ) ∣ lucasV L k) := by
  set D := L.p ^ 2 - 4 * L.q with hDdef
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C (D : ZMod p)
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    norm_num
  have : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdeg
  let ι := algebraMap (ZMod p) (AdjoinRoot f)
  have hinj : Function.Injective ι := ι.injective
  have : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap hinj p
  set w := AdjoinRoot.root f
  have hw : w ^ 2 = (D : AdjoinRoot f) := by
    have h := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    rw [sub_eq_zero] at h
    rw [h]
    exact map_intCast _ _
  have hw' : w ^ 2 = (L.p : AdjoinRoot f) ^ 2 - 4 * L.q := by
    rw [hw, hDdef]
    push_cast
    ring
  have hι (z : ℤ) : ι (z : ZMod p) = (z : AdjoinRoot f) := map_intCast ι z
  have hcard (z : ℤ) : (z : AdjoinRoot f) ^ p = z := by
    rw [← hι, ← map_pow, ZMod.pow_card]
  have h2K : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  set h := ι (2 : ZMod p)⁻¹
  have h2 : h * 2 = 1 := by
    rw [← map_ofNat ι 2, ← map_mul, inv_mul_cancel₀ h2K, map_one]
  have hhp : h ^ p = h := by rw [← map_pow, ZMod.pow_card]
  set α := h * ((L.p : AdjoinRoot f) + w)
  set β := h * ((L.p : AdjoinRoot f) - w)
  have hsum : α + β = L.p := by linear_combination (L.p : AdjoinRoot f) * h2
  have hmul : α * β = L.q := by
    linear_combination (-h ^ 2) * hw' + (L.q : AdjoinRoot f) * (h * 2 + 1) * h2
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp_eq : p = 2 * (p / 2) + 1 := by have := Nat.odd_iff.mp hpodd; omega
  have heuler (z : ℤ) : (z : AdjoinRoot f) ^ (p / 2) = (legendreSym p z : AdjoinRoot f) := by
    rw [← hι, ← hι, ← map_pow, ← legendreSym.eq_pow]
  have hwp : w ^ p = (legendreSym p D : AdjoinRoot f) * w := by
    calc w ^ p = w ^ (2 * (p / 2) + 1) := congrArg (w ^ ·) hp_eq
      _ = (w ^ 2) ^ (p / 2) * w := by rw [pow_succ, pow_mul]
      _ = (legendreSym p D : AdjoinRoot f) * w := by rw [hw, heuler]
  have hαp : α ^ p = h * ((L.p : AdjoinRoot f) + (legendreSym p D : AdjoinRoot f) * w) := by
    rw [mul_pow, add_pow_char, hhp, hcard, hwp]
  have hDK : (D : ZMod p) ≠ 0 := fun h0 => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)
  have hQK : (L.q : ZMod p) ≠ 0 := fun h0 => hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd L.q p).mp h0)
  have hQu : IsUnit (L.q : AdjoinRoot f) := hι L.q ▸ (isUnit_iff_ne_zero.mpr hQK).map ι
  have hDu : IsUnit (D : AdjoinRoot f) := hι D ▸ (isUnit_iff_ne_zero.mpr hDK).map ι
  have hαu : IsUnit α := isUnit_of_mul_isUnit_left (hmul ▸ hQu)
  have hwu : IsUnit w := isUnit_of_mul_isUnit_left (show IsUnit (w * w) by rw [← sq, hw]; exact hDu)
  have hkey : β ^ k = (legendreSym p L.q : AdjoinRoot f) * α ^ k := by
    rcases legendreSym.eq_one_or_neg_one p hDK with hδ | hδ
    · rw [hδ] at hk hαp
      have hk' : k = p / 2 := by omega
      have hαp' : α * α ^ (2 * k) = α * 1 := by
        rw [← pow_succ', show 2 * k + 1 = p by omega, hαp]
        push_cast
        ring
      have hA : α ^ k * α ^ k = 1 := by
        rw [← pow_add, ← two_mul]
        exact hαu.mul_left_cancel hαp'
      have hQk : α ^ k * β ^ k = (legendreSym p L.q : AdjoinRoot f) := by
        rw [← mul_pow, hmul, hk', heuler]
      linear_combination (-β ^ k) * hA + α ^ k * hQk
    · rw [hδ] at hk hαp
      have hk' : k = p / 2 + 1 := by omega
      have hA : α ^ k * α ^ k = L.q := by
        rw [← pow_add, show k + k = p + 1 by omega, pow_succ, hαp, ← hmul]
        push_cast
        ring
      have hQk : α ^ k * β ^ k = (legendreSym p L.q : AdjoinRoot f) * L.q := by
        rw [← mul_pow, hmul, hk', pow_succ, heuler]
      have h0 : (L.q : AdjoinRoot f) * (β ^ k - (legendreSym p L.q : AdjoinRoot f) * α ^ k) =
          0 := by
        linear_combination (-β ^ k) * hA + α ^ k * hQk
      exact sub_eq_zero.mp ((hQu.mul_right_eq_zero).mp h0)
  have hbinet := lucas_binet L α β hsum hmul k
  have hdiff : α - β = w := by linear_combination w * h2
  have hcast (z : ℤ) (hz : (z : AdjoinRoot f) = 0) : (p : ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hinj (by rw [hι, hz, map_zero])
  refine ⟨fun hl => hcast _ ?_, fun hl => hcast _ ?_⟩
  · rw [hl] at hkey
    have h0 : (lucasU L k : AdjoinRoot f) * w = 0 := by
      rw [← hdiff, hbinet.1, hkey]
      push_cast
      ring
    exact (hwu.mul_left_eq_zero).mp h0
  · rw [hl] at hkey
    rw [hbinet.2, hkey]
    push_cast
    ring

/-- If $\gcd(m, Q) = 1$ and $m$ divides some $U_x$ with $x > 0$, then $m \mid U_y$ exactly
when the rank of appearance of $m$ divides $y$. -/
private theorem dvd_lucasU_iff_rank_dvd (L : LucasSequenceParams) {m x : ℕ}
    (hm : Int.gcd m L.q = 1) (hx : 0 < x) (hmx : (m : ℤ) ∣ lucasU L x) (y : ℕ) :
    (m : ℤ) ∣ lucasU L y ↔ lucasRankOfAppearance L m ∣ y := by
  have hQ : IsCoprime (m : ℤ) L.q := Int.isCoprime_iff_gcd_eq_one.mpr hm
  set r := lucasRankOfAppearance L m
  obtain ⟨hr, hUr⟩ := lucasRankOfAppearance_spec L ⟨x, hx, hmx⟩
  have hQunit : IsUnit (L.q : ZMod m) := (ZMod.isUnit_intCast_iff_isCoprime _ _).2 hQ
  have hunit : IsUnit (lucasU L (r + 1) : ZMod m) := by
    have hzero : (lucasU L r : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hUr
    have hc := congrArg (fun z : ℤ => (z : ZMod m)) (lucasU_cassini L r)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, hzero, zero_mul, sub_zero] at hc
    rw [← isUnit_pow_succ_iff (n := 1), hc]
    exact hQunit.pow r
  have hperiod : Function.Periodic (fun i => (m : ℤ) ∣ lucasU L i) r := by
    intro i
    have hs := (ZMod.intCast_eq_intCast_iff _ _ m).2
      (lucas_recurrence_add_modEq_of_dvd_lucasU L (lucasU L) (lucasU_add_two L) r m hUr i)
    simp only [Int.cast_mul] at hs
    apply propext
    change (m : ℤ) ∣ lucasU L (i + r) ↔ (m : ℤ) ∣ lucasU L i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hs, hunit.mul_right_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmod : ((m : ℤ) ∣ lucasU L y) = ((m : ℤ) ∣ lucasU L (y % r)) :=
    (hperiod.map_mod_nat y).symm
  rw [hmod, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_contra hne
    exact Nat.not_le_of_lt (Nat.mod_lt _ hr)
      (lucasRankOfAppearance_le_of_dvd L (Nat.pos_of_ne_zero hne) h)
  · intro h
    rw [h]
    simp [lucasU]

/-- An odd prime not dividing $Q$ cannot divide both $U_y$ and $V_y$. -/
private theorem not_dvd_lucasU_of_dvd_lucasV (L : LucasSequenceParams) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) {y : ℕ} (hV : (p : ℤ) ∣ lucasV L y) :
    ¬ (p : ℤ) ∣ lucasU L y := by
  intro hU
  have h4 : (p : ℤ) ∣ 4 * L.q ^ y := by
    have h : 4 * L.q ^ y = lucasV L y ^ 2 - (L.p ^ 2 - 4 * L.q) * lucasU L y ^ 2 := by
      rw [lucasV_sq_eq]
      ring
    rw [h]
    exact dvd_sub (dvd_pow hV two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hU two_ne_zero) _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd h4 with h | h
  · have h2 : (p : ℤ) ∣ 2 := hpZ.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)
    have := Int.le_of_dvd two_pos h2
    have := hp.two_le
    omega
  · exact hQ (hpZ.dvd_of_dvd_pow h)

/-- If $\rho \mid 2^{r+1} d$ and $\rho \nmid 2^r d$ with $d$ odd, then $\rho = 2^{r+1} c$
with $c$ odd. -/
private theorem eq_two_pow_mul_odd_of_dvd {ρ r d : ℕ} (hd : Odd d) (h1 : ρ ∣ 2 ^ (r + 1) * d)
    (h2 : ¬ ρ ∣ 2 ^ r * d) : ∃ c, Odd c ∧ ρ = 2 ^ (r + 1) * c := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at h1
    simp [hd.pos.ne'] at h1
  obtain ⟨a, c, hc, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hρ
  have hcd : c ∣ d :=
    (hc.coprime_two_right.pow_right (r + 1)).dvd_of_dvd_mul_left (dvd_of_mul_left_dvd h1)
  have ha : a ≤ r + 1 := by
    have h := (Nat.Coprime.pow_left a (Nat.coprime_comm.mp
      hd.coprime_two_right)).dvd_of_dvd_mul_right (dvd_of_mul_right_dvd h1)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h
  refine ⟨c, hc, ?_⟩
  rcases Nat.lt_or_ge a (r + 1) with h | h
  · exact absurd (mul_dvd_mul (pow_dvd_pow 2 (by omega)) hcd) h2
  · rw [show a = r + 1 by omega]

/-- For an odd prime $p$ and $a$ not divisible by $p$, $p - (a/p)$ is even. -/
private theorem exists_two_mul_eq_sub_legendreSym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) : ∃ k : ℕ, 2 * (k : ℤ) = p - legendreSym p a := by
  have hpodd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  rcases legendreSym.eq_one_or_neg_one p ha with h | h
  · exact ⟨p / 2, by rw [h]; omega⟩
  · exact ⟨p / 2 + 1, by rw [h]; omega⟩

/-- An odd prime $p$ not dividing $QD$ that divides $U_d$ for an odd $d$ has $(Q/p) = 1$. -/
private theorem legendreSym_q_eq_one_of_dvd_lucasU (L : LucasSequenceParams) (p : ℕ)
    [Fact p.Prime] (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) (hD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    {d : ℕ} (hd : Odd d) (hU : (p : ℤ) ∣ lucasU L d) : legendreSym p L.q = 1 := by
  have hp : p.Prime := Fact.out
  have hgcd : Int.gcd p L.q = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 hQ)
  have hQK : (L.q : ZMod p) ≠ 0 := fun h0 => hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hDK : ((L.p ^ 2 - 4 * L.q : ℤ) : ZMod p) ≠ 0 :=
    fun h0 => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  obtain ⟨k, hk⟩ := exists_two_mul_eq_sub_legendreSym p hp2 hDK
  rcases legendreSym.eq_one_or_neg_one p hQK with hl | hl
  · exact hl
  · exfalso
    have hiff := dvd_lucasU_iff_rank_dvd L hgcd hd.pos hU
    have hV := (prime_dvd_lucas_half L p hp2 hQ hD k hk).2 hl
    have hU2 : (p : ℤ) ∣ lucasU L (2 * k) := by
      rw [lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact dvd_mul_of_dvd_right hV _
    have hodd : Odd (lucasRankOfAppearance L p) := Odd.of_dvd_nat hd ((hiff d).mp hU)
    exact not_dvd_lucasU_of_dvd_lucasV L hp hp2 hQ hV
      ((hiff k).mpr (hodd.coprime_two_right.dvd_of_dvd_mul_left ((hiff _).mp hU2)))

/-- An odd prime $p$ not dividing $QD$ that divides $V_{2^r d}$ for an odd $d$ satisfies
$p \equiv (D/p) (1 + 2^r - 2^r (Q/p)) \pmod{2^{r+2}}$. -/
private theorem prime_modEq_of_dvd_lucasV (L : LucasSequenceParams) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) (hD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q) {r d : ℕ}
    (hd : Odd d) (hV : (p : ℤ) ∣ lucasV L (2 ^ r * d)) :
    (p : ℤ) ≡ legendreSym p (L.p ^ 2 - 4 * L.q) * (1 + 2 ^ r - 2 ^ r * legendreSym p L.q)
      [ZMOD 4 * 2 ^ r] := by
  have hp : p.Prime := Fact.out
  have hgcd : Int.gcd p L.q = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 hQ)
  have hQK : (L.q : ZMod p) ≠ 0 := fun h0 => hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hDK : ((L.p ^ 2 - 4 * L.q : ℤ) : ZMod p) ≠ 0 :=
    fun h0 => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hU2 : (p : ℤ) ∣ lucasU L (2 ^ (r + 1) * d) := by
    rw [pow_succ, mul_comm (2 ^ r) 2, mul_assoc, lucasU_two_mul_eq_lucasU_mul_lucasV]
    exact dvd_mul_of_dvd_right hV _
  have hiff := dvd_lucasU_iff_rank_dvd L hgcd (Nat.mul_pos (by positivity) hd.pos) hU2
  obtain ⟨c, hc, hρ⟩ := eq_two_pow_mul_odd_of_dvd hd ((hiff _).mp hU2)
    (fun h => not_dvd_lucasU_of_dvd_lucasV L hp hp2 hQ hV ((hiff _).mpr h))
  obtain ⟨k, hk⟩ := exists_two_mul_eq_sub_legendreSym p hp2 hDK
  have hcop : Nat.Coprime (2 ^ (r + 1)) c := (Nat.coprime_comm.mp hc.coprime_two_right).pow_left _
  rw [Int.modEq_iff_dvd]
  rcases legendreSym.eq_one_or_neg_one p hQK with hl | hl
  · have hρk := (hiff k).mp ((prime_dvd_lucas_half L p hp2 hQ hD k hk).1 hl)
    rw [hρ] at hρk
    obtain ⟨j, hj⟩ := dvd_of_mul_right_dvd hρk
    have hkj : (k : ℤ) = 2 * 2 ^ r * j := by rw [hj, pow_succ]; push_cast; ring
    rw [hl]
    exact ⟨-j, by linear_combination hk - 2 * hkj⟩
  · have hV' := (prime_dvd_lucas_half L p hp2 hQ hD k hk).2 hl
    have hU2k : (p : ℤ) ∣ lucasU L (2 * k) := by
      rw [lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact dvd_mul_of_dvd_right hV' _
    have h2k := (hiff _).mp hU2k
    have hnk : ¬ lucasRankOfAppearance L p ∣ k :=
      fun h => not_dvd_lucasU_of_dvd_lucasV L hp hp2 hQ hV' ((hiff k).mpr h)
    rw [hρ] at h2k hnk
    have hck : c ∣ k := hc.coprime_two_right.dvd_of_dvd_mul_left (dvd_of_mul_left_dvd h2k)
    have hnk2 : ¬ 2 ^ (r + 1) ∣ k := fun h => hnk (hcop.mul_dvd_of_dvd_of_dvd h hck)
    have hrk : 2 ^ r ∣ k := by
      have h' : 2 * 2 ^ r ∣ 2 * k := by rw [← pow_succ']; exact dvd_of_mul_right_dvd h2k
      exact Nat.dvd_of_mul_dvd_mul_left two_pos h'
    obtain ⟨j, hj⟩ := hrk
    have hjodd : Odd j := by
      rcases Nat.even_or_odd j with ⟨i, hi⟩ | h
      · exact absurd ⟨i, by rw [hj, hi, pow_succ]; ring⟩ hnk2
      · exact h
    obtain ⟨i, hi⟩ := hjodd
    have hkj : (k : ℤ) = 2 ^ r * (2 * i + 1) := by rw [hj, hi]; push_cast; ring
    rw [hl]
    rcases legendreSym.eq_one_or_neg_one p hDK with hδ | hδ
    · rw [hδ] at hk ⊢
      exact ⟨-i, by linear_combination hk - 2 * hkj⟩
    · rw [hδ] at hk ⊢
      exact ⟨-i - 1, by linear_combination hk - 2 * hkj⟩

/-- Every strong Lucas pseudoprime is an Euler–Lucas pseudoprime. -/
private theorem isEulerLucasPseudoprime_of_strong (L : LucasSequenceParams) (N : ℕ)
    (h : IsStrongLucasPseudoprime L N) : IsEulerLucasPseudoprime L N := by
  obtain ⟨hNodd, hN1, hNprime, hgcd, s, d, hd, hsd, hcase⟩ := h
  refine ⟨hNodd, hN1, hNprime, hgcd, ?_⟩
  have hgcd_of_dvd {a b : ℤ} (hab : a ∣ b) {n : ℕ} (hn : n ∣ N)
      (hb : b ∣ L.q * (L.p ^ 2 - 4 * L.q)) : Int.gcd a n = 1 := by
    have h1 := Int.gcd_dvd_gcd_of_dvd_right (L.q * (L.p ^ 2 - 4 * L.q))
      (Int.natCast_dvd_natCast.mpr hn)
    rw [Int.gcd_comm _ (N : ℤ), hgcd] at h1
    have h2 := Int.gcd_dvd_gcd_of_dvd_left (n : ℤ) (dvd_trans hab hb)
    exact Nat.dvd_one.mp (dvd_trans h2 h1)
  have hqgcd {n : ℕ} (hn : n ∣ N) : Int.gcd L.q n = 1 :=
    hgcd_of_dvd dvd_rfl hn (dvd_mul_right _ _)
  have hDgcd {n : ℕ} (hn : n ∣ N) : Int.gcd (L.p ^ 2 - 4 * L.q) n = 1 :=
    hgcd_of_dvd dvd_rfl hn (dvd_mul_left _ _)
  have hprime (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) :
      p ≠ 2 ∧ ¬ (p : ℤ) ∣ L.q ∧ ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q := by
    have hp1 (a : ℤ) (ha : Int.gcd a p = 1) (hpa : (p : ℤ) ∣ a) : False := by
      have h1 : p ∣ 1 := ha ▸ Int.dvd_gcd hpa dvd_rfl
      have := Nat.le_of_dvd one_pos h1
      have := hp.one_lt
      omega
    refine ⟨?_, hp1 _ (hqgcd hpN), hp1 _ (hDgcd hpN)⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hNodd) (even_iff_two_dvd.mpr hpN)
  have hε := jacobiSym.eq_one_or_neg_one (hDgcd (dvd_refl N))
  have hidx : (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N = ((2 ^ s * d : ℕ) : ℤ) := by
    rw [← hsd, lucasPseudoprimeIndex, Int.toNat_of_nonneg (by rcases hε with h | h <;> omega)]
  have hs : 1 ≤ s := by
    by_contra h0
    rw [show s = 0 by omega] at hidx
    simp only [pow_zero, one_mul] at hidx
    have := Nat.odd_iff.mp hNodd
    have := Nat.odd_iff.mp hd
    rcases hε with h | h <;> rw [h] at hidx <;> omega
  have hhalf : lucasPseudoprimeIndex L N / 2 = 2 ^ (s - 1) * d := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [hsd, pow_succ, mul_comm (2 ^ t) 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    simp
  rcases hcase with hU | ⟨r, hr, hV⟩
  · have hJ : jacobiSym L.q N = 1 := by
      rcases jacobiSym.eq_one_or_neg_one (hqgcd (dvd_refl N)) with h | h
      · exact h
      obtain ⟨p, hp, hpN, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
      have := Fact.mk hp
      obtain ⟨hp2, hpQ, hpD⟩ := hprime p hp hpN
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym_q_eq_one_of_dvd_lucasU L p hp2 hpQ
        hpD hd (dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hU)] at hpJ
      norm_num at hpJ
    refine ⟨fun _ => ?_, fun h => by rw [hJ] at h; norm_num at h⟩
    rw [hhalf]
    exact hU.trans ((lucasU_two_mul_and_lucasU_dvd L).2.2 _ _ (dvd_mul_left _ _))
  · have hgood : ∀ n, n ∣ N → (n : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) n *
        (1 + 2 ^ r - 2 ^ r * jacobiSym L.q n) [ZMOD 4 * 2 ^ r] := by
      intro n
      induction n using Nat.recOnMul with
      | zero =>
        intro h0
        rw [zero_dvd_iff] at h0
        omega
      | one =>
        intro _
        simp only [jacobiSym.one_right, Nat.cast_one]
        ring_nf
        rfl
      | prime p hp =>
        intro hpN
        have := Fact.mk hp
        obtain ⟨hp2, hpQ, hpD⟩ := hprime p hp hpN
        rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym]
        exact prime_modEq_of_dvd_lucasV L p hp2 hpQ hpD hd
          (dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hV)
      | mul a b iha ihb =>
        intro hab
        have ha : a ∣ N := dvd_of_mul_right_dvd hab
        have hb : b ∣ N := dvd_of_mul_left_dvd hab
        have hN0 : N ≠ 0 := by omega
        have ha0 : a ≠ 0 := by rintro rfl; exact hN0 (zero_dvd_iff.mp ha)
        have hb0 : b ≠ 0 := by rintro rfl; exact hN0 (zero_dvd_iff.mp hb)
        rw [jacobiSym.mul_right' _ ha0 hb0, jacobiSym.mul_right' _ ha0 hb0, Nat.cast_mul]
        refine ((iha ha).mul (ihb hb)).trans ?_
        rw [Int.modEq_iff_dvd]
        rcases jacobiSym.eq_one_or_neg_one (hqgcd ha) with h1 | h1 <;>
          rcases jacobiSym.eq_one_or_neg_one (hqgcd hb) with h2 | h2 <;>
          rw [h1, h2]
        · exact ⟨0, by ring⟩
        · exact ⟨0, by ring⟩
        · exact ⟨0, by ring⟩
        · exact ⟨-(jacobiSym (L.p ^ 2 - 4 * L.q) a * jacobiSym (L.p ^ 2 - 4 * L.q) b) *
            (1 + 2 ^ r), by ring⟩
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hgood N dvd_rfl).symm
    push_cast at hidx
    have hUr : (N : ℤ) ∣ lucasU L (2 ^ (r + 1) * d) := by
      rw [pow_succ, mul_comm (2 ^ r) 2, mul_assoc, lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact dvd_mul_of_dvd_right hV _
    refine ⟨fun hJ => ?_, fun hJ => ?_⟩
    · rw [hJ] at ht
      have h4 : ((2 ^ (r + 2) : ℕ) : ℤ) ∣ ((2 ^ s * d : ℕ) : ℤ) :=
        ⟨t, by push_cast; linear_combination hidx.symm + ht⟩
      have h4' := (Nat.Coprime.pow_left _ (Nat.coprime_comm.mp
        hd.coprime_two_right)).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp h4)
      have hs2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4'
      rw [hhalf]
      exact hUr.trans ((lucasU_two_mul_and_lucasU_dvd L).2.2 _ _
        (mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) d))
    · have hsr : s = r + 1 := by
        by_contra hne
        obtain ⟨u, rfl⟩ : ∃ u, s = r + 2 + u := ⟨s - (r + 2), by omega⟩
        rw [hJ] at ht
        have h2 : (2 ^ r : ℤ) * (2 * jacobiSym (L.p ^ 2 - 4 * L.q) N) =
            2 ^ r * (4 * (2 ^ u * d - t)) := by
          rw [pow_add, pow_add] at hidx
          linear_combination hidx - ht
        have h3 := mul_left_cancel₀ (pow_ne_zero r two_ne_zero) h2
        rcases hε with h | h <;> rw [h] at h3 <;> omega
      rw [hhalf, show s - 1 = r by omega]
      exact hV

/-! ### Statement -/

/-- **Strong Lucas pseudoprimes are Euler–Lucas pseudoprimes.** Let $P$ and $Q \ne 0$ be
integers. Every strong Lucas pseudoprime with parameters $P$ and $Q$ is an Euler–Lucas
pseudoprime with parameters $P$ and $Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.12 (`integers-2025-A107-thm-3-12`). -/
public theorem isEulerLucasPseudoprime_of_isStrongLucasPseudoprime
    (L : LucasSequenceParams) (N : ℕ) (h : IsStrongLucasPseudoprime L N) :
    IsEulerLucasPseudoprime L N :=
  isEulerLucasPseudoprime_of_strong L N h

/-- **From strong Lucas to Frobenius pseudoprimes when Q = ±1.** Let $P$ and $Q$ be integers
forming a nondegenerate Lucas pair with $Q = 1$ or $Q = -1$, and let $D = P^2 - 4Q$. If $N$ is a
strong Lucas pseudoprime with parameters $P, Q$ and $\gcd(N, PD) = 1$, then $N$ is a Frobenius
pseudoprime with parameters $P, Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.19 (`integers-2025-A107-thm-3-19`). -/
public theorem isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (N : ℕ)
    (hcop : Int.gcd N (L.p * (L.p ^ 2 - 4 * L.q)) = 1) (h : IsStrongLucasPseudoprime L N) :
    IsLucasFrobeniusPseudoprime L N := by
  have hEL := isEulerLucasPseudoprime_of_isStrongLucasPseudoprime L N h
  obtain ⟨hNodd, hN1, hNprime, -⟩ := h
  have hE : IsEulerPseudoprime L.q N := by
    refine ⟨hNodd, hN1, hNprime, ?_, ?_⟩ <;> rcases hQ with hq | hq <;> rw [hq]
    · simp
    · simp
    · simp [jacobiSym.one_left]
    · rw [jacobiSym.at_neg_one hNodd, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hNodd),
        show (N - 1) / 2 = N / 2 by have := Nat.odd_iff.mp hNodd; omega]
  have hcop' : Int.gcd N (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
    rcases hQ with hq | hq
    · rw [show L.p * L.q * (L.p ^ 2 - 4 * L.q) = L.p * (L.p ^ 2 - 4 * L.q) by rw [hq]; ring]
      exact hcop
    · rw [show L.p * L.q * (L.p ^ 2 - 4 * L.q) = -(L.p * (L.p ^ 2 - 4 * L.q)) by rw [hq]; ring,
        Int.gcd_neg]
      exact hcop
  exact isLucasFrobeniusPseudoprime_of_isEulerLucasPseudoprime L hL N hEL hE hcop'

end MetaMathlibExt
