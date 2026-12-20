/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReducedResidueLongestAP
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ReducedResidueCenteredAPWitness
import MathlibExt.NumberTheory.ReducedResidueAverage

/-!
# Longest progressions of absolute least residues for odd squarefree composite moduli

For an odd squarefree composite modulus `n` with largest prime factor `P` and `d = n / P`,
the length `g(n)` of the longest arithmetic progression in the absolute least reduced residues
is `⌊P - (P + 1) / (2 * d)⌋` (`MetaMathlibExt.absLeastAPLength_odd_squarefree`). The lower bound
is witnessed by the progression of difference `d` starting at `((d - 1) / 2) * P - s * d` where
`s = ⌊P - (P + 1) / (2 * d)⌋`. For the upper bound, when some prime factor `q` of `n` does not
divide the difference `δ`, the prime fixed-difference bound gives length at most `q - 1`; this
covers a prime of `d` not dividing `δ`, and covers `P` when `P ∤ δ`. When every prime factor of
`n` divides `δ`, so `n ∣ δ`, or when `2 * d ≤ δ`, the span of the window bounds the length.
When `δ = d`, the multiple of `P` hit by the progression lies strictly between two consecutive
multiples of `P` once the length exceeds the bound.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6.
-/

namespace MetaMathlibExt

@[expose] public section

-- Membership in a centered window gives symmetric bounds and coprimality.
private theorem mem_bounds_of_mem_window {n L : ℕ} {t : ℤ} (hL : n = 2 * L + 1)
    (hc : ⌈(n : ℚ) / 2⌉ = (L : ℤ) + 1)
    (h : t ∈ reducedResidueWindow (-⌈(n : ℚ) / 2⌉) n) :
    (-(L : ℤ)) ≤ t ∧ t ≤ (L : ℤ) ∧ Int.gcd t n = 1 := by
  simp only [reducedResidueWindow, Finset.mem_filter, Finset.mem_Icc, hc] at h
  have hLn : (n : ℤ) = 2 * (L : ℤ) + 1 := by exact_mod_cast hL
  refine ⟨?_, ?_, h.2⟩ <;> linarith [h.1.1, h.1.2, hLn]

-- The span of a progression in a symmetric window is at most twice the radius.
private theorem span_le_of_mem {L : ℤ} {b : ℤ} {s δ : ℕ} (n : ℕ)
    (h0 : -L ≤ b) (h1 : b + ((s - 1 : ℕ) : ℤ) * (δ : ℤ) ≤ L)
    (h2L : 2 * L = (n : ℤ) - 1) : ((s - 1 : ℕ) : ℤ) * (δ : ℤ) ≤ (n : ℤ) - 1 := by
  linarith [h0, h1, h2L]

-- A progression no longer than one less than a prime divisor of `d` cannot exceed the bound.
private theorem lt_bound_of_le_sub_one {P d q s : ℕ} (hdpos : 0 < d) (hd3 : 3 ≤ d)
    (hq1 : 1 ≤ q) (hqP' : q ≤ P - 1) (hqd' : q ≤ d) (hsq1 : s ≤ q - 1)
    (hBs : (P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ)) < (s : ℚ)) : False := by
  have hqcast : (((q - 1 : ℕ)) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  have hBq : (P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ)) < (q : ℚ) - 1 := by
    have h : (s : ℚ) ≤ (((q - 1 : ℕ)) : ℚ) := by exact_mod_cast hsq1
    rw [hqcast] at h
    linarith [hBs, h]
  have hBq' : (P : ℚ) - (q : ℚ) + 1 < ((P : ℚ) + 1) / (2 * (d : ℚ)) := by
    linarith [hBq]
  have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
  have h2d0 : (0 : ℚ) < 2 * (d : ℚ) := by linarith
  have h4Q : ((P : ℚ) - (q : ℚ) + 1) * (2 * (d : ℚ)) < (P : ℚ) + 1 :=
    (lt_div_iff₀ h2d0).mp hBq'
  have h4Z : ((P : ℤ) - (q : ℤ) + 1) * (2 * (d : ℤ)) < (P : ℤ) + 1 := by
    exact_mod_cast h4Q
  have h4 : 2 * (d : ℤ) * ((P : ℤ) - (q : ℤ) + 1) < (P : ℤ) + 1 := by
    linarith [h4Z]
  have hP1 : 1 ≤ P := by omega
  have hcastP : (((P - 1 : ℕ)) : ℤ) = (P : ℤ) - 1 := by
    rw [Nat.cast_sub hP1, Nat.cast_one]
  have hqP'' : (q : ℤ) ≤ (P : ℤ) - 1 := by
    have hle : (q : ℤ) ≤ (((P - 1 : ℕ)) : ℤ) := by exact_mod_cast hqP'
    rw [hcastP] at hle
    exact hle
  have hqdZ : (q : ℤ) ≤ (d : ℤ) := by exact_mod_cast hqd'
  have hd0Z : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdpos.le
  have hd3Z : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd3
  have h2 : (2 : ℤ) ≤ (P : ℤ) - (q : ℤ) + 1 := by linarith [hqP'']
  have h5 : (4 : ℤ) * (d : ℤ) ≤ 2 * (d : ℤ) * ((P : ℤ) - (q : ℤ) + 1) := by
    have h := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 2 * (d : ℤ) by linarith)
    rw [show (4 : ℤ) * (d : ℤ) = 2 * (d : ℤ) * 2 by ring]
    exact h
  have h6 : (4 : ℤ) * (d : ℤ) < (P : ℤ) + 1 := by linarith [h4, h5]
  have hP4d : (4 : ℤ) * (d : ℤ) ≤ (P : ℤ) := by omega
  have hdd : (3 : ℤ) * (d : ℤ) ≤ (d : ℤ) * (d : ℤ) := by
    have h : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) - 3) := mul_nonneg hd0Z (by linarith)
    linarith [h]
  have hPd4d : (4 : ℤ) * (d : ℤ) * (2 * (d : ℤ) - 1) ≤ (P : ℤ) * (2 * (d : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right hP4d (by linarith)
  have hfin : (P : ℤ) + 1 < 2 * (d : ℤ) * ((P : ℤ) - (d : ℤ) + 1) := by
    linarith [hPd4d, hdd, hd3Z]
  have hqd'' : (P : ℤ) - (d : ℤ) + 1 ≤ (P : ℤ) - (q : ℤ) + 1 := by linarith [hqdZ]
  have hge : 2 * (d : ℤ) * ((P : ℤ) - (d : ℤ) + 1) ≤ 2 * (d : ℤ) * ((P : ℤ) - (q : ℤ) + 1) :=
    mul_le_mul_of_nonneg_left hqd'' (show (0 : ℤ) ≤ 2 * (d : ℤ) by linarith)
  linarith [hfin, h4, hge]

/-- **Longest progressions of absolute least residues: odd squarefree composite moduli.** Let
$n > 1$ be an odd squarefree natural number that is not prime, let $P$ be its largest prime
factor and $d = n / P$, and let $g(n)$ be the length of the longest arithmetic progression in the
absolute least reduced residue system modulo $n$. Then
$g(n) = \lfloor P - (P + 1)/(2d) \rfloor$.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
Theorem 1 (`integers-2026-A6-thm-1`). -/
public theorem absLeastAPLength_odd_squarefree {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hsq : Squarefree n) (hnp : ¬ n.Prime) :
    (absLeastAPLength n : ℤ) =
      ⌊((n.primeFactors.sup id : ℕ) : ℚ) -
        ((n.primeFactors.sup id : ℕ) + 1) / (2 * ((n / n.primeFactors.sup id : ℕ) : ℚ))⌋
    := by
  set P := n.primeFactors.sup id with hPdef
  set d := n / P with hddef
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hpmem : P ∈ n.primeFactors := by
    simpa only [hPdef, Finset.max'_eq_sup', Finset.sup'_eq_sup] using
      Finset.max'_mem n.primeFactors hne
  have hp : P.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpn : P ∣ n := Nat.dvd_of_mem_primeFactors hpmem
  have hdp : d * P = n := Nat.div_mul_cancel hpn
  have hPn : P < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hpn) with h | h
    · exact h
    · exfalso
      rw [h] at hp
      exact hnp hp
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | h
    · rw [hd0, zero_mul] at hdp
      omega
    · exact h
  have hd1 : 1 < d := by
    by_contra! hle
    have hd1' : d = 1 := by omega
    rw [hd1', one_mul] at hdp
    rw [hdp] at hp
    exact hnp hp
  have hdn : d ∣ n := ⟨P, hdp.symm⟩
  have hodd_d : Odd d := by
    obtain ⟨t, ht⟩ := hdn
    have hnt : Odd (d * t) := by
      rw [← ht]
      exact hodd
    exact (Nat.odd_mul.mp hnt).1
  have hodd_P : Odd P := by
    obtain ⟨t, ht⟩ := hpn
    have hnt : Odd (P * t) := by
      rw [← ht]
      exact hodd
    exact (Nat.odd_mul.mp hnt).1
  have hd3 : 3 ≤ d := by
    have ⟨t, ht⟩ := hodd_d
    omega
  have hP2 : P ≠ 2 := by
    intro hcon
    rw [hcon] at hpn
    have hEn : Even n := even_iff_two_dvd.mpr hpn
    exact (Nat.not_even_iff_odd.mpr hodd) hEn
  have hP3 : 3 ≤ P := by
    have h := hp.two_le
    omega
  have hPd : ¬ P ∣ d := by
    intro h
    have hsqd := Nat.squarefree_iff_prime_squarefree.mp hsq
    have h2 : P * P ∣ d * P := Nat.mul_dvd_mul_right h P
    rw [hdp] at h2
    exact hsqd P hp h2
  obtain ⟨L, hL⟩ := hodd
  have hLn : (n : ℤ) = 2 * (L : ℤ) + 1 := by exact_mod_cast hL
  have hc : ⌈(n : ℚ) / 2⌉ = (L : ℤ) + 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.ceil_natCast_div_natCast]
    omega
  have hdp' : (d : ℤ) * (P : ℤ) = (n : ℤ) := by exact_mod_cast hdp
  have h2L : 2 * (L : ℤ) = (d : ℤ) * (P : ℤ) - 1 := by linarith [hLn, hdp']
  have h2L' : 2 * (L : ℤ) = (n : ℤ) - 1 := by linarith [hLn]
  set B : ℚ := (P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ)) with hBdef
  have hB1 : (1 : ℚ) ≤ B := by
    rw [hBdef]
    have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
    have hd3' : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd3
    have hP3' : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
    have h2d0 : (0 : ℚ) < 2 * (d : ℚ) := by linarith
    have hPd' : (3 : ℚ) * (2 * (P : ℚ) - 2) ≤ (d : ℚ) * (2 * (P : ℚ) - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsuff : ((P : ℚ) + 1) / (2 * (d : ℚ)) ≤ (P : ℚ) - 1 := by
      rw [div_le_iff₀ h2d0]
      linarith [hPd', hP3']
    linarith [hsuff]
  have hBP : B < (P : ℚ) := by
    rw [hBdef]
    have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
    have hP0 : (0 : ℚ) ≤ (P : ℚ) := by exact_mod_cast Nat.zero_le P
    have hpos : (0 : ℚ) < ((P : ℚ) + 1) / (2 * (d : ℚ)) := by
      apply div_pos _ _
      · linarith
      · linarith
    linarith [hpos]
  have hfl : (⌊B⌋ : ℚ) ≤ B := Int.floor_le B
  set s₀ : ℕ := ⌊B⌋.toNat with hs0def
  have h1 : (1 : ℤ) ≤ ⌊B⌋ := by
    rw [Int.le_floor]
    exact_mod_cast hB1
  have hs₀ : ((s₀ : ℕ) : ℤ) = ⌊B⌋ := Int.toNat_of_nonneg (by linarith)
  have hs0pos : 0 < s₀ := by omega
  have hs₀Q : ((s₀ : ℕ) : ℚ) = (⌊B⌋ : ℚ) := by exact_mod_cast hs₀
  have hs0B : ((s₀ : ℕ) : ℚ) ≤ B := by
    rw [hs₀Q]
    exact hfl
  have hs₀lt : s₀ < P := by
    have h1' : ((s₀ : ℕ) : ℚ) < (P : ℚ) := lt_of_le_of_lt hs0B hBP
    exact_mod_cast h1'
  have hs0P : s₀ ≤ P - 1 := by omega
  have key : (P : ℤ) + 1 ≤ 2 * (d : ℤ) * ((P : ℤ) - (s₀ : ℤ)) := by
    have h2d0 : (0 : ℚ) < 2 * (d : ℚ) := by
      have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
      linarith
    have hs0B' : ((s₀ : ℕ) : ℚ) ≤ (P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ)) := hs0B
    have hle : ((P : ℚ) + 1) / (2 * (d : ℚ)) ≤ (P : ℚ) - ((s₀ : ℕ) : ℚ) := by
      linarith [hs0B']
    have hmul : ((P : ℚ) + 1) ≤ ((P : ℚ) - ((s₀ : ℕ) : ℚ)) * (2 * (d : ℚ)) :=
      (div_le_iff₀ h2d0).mp hle
    have hmul' : (P : ℤ) + 1 ≤ ((P : ℤ) - (s₀ : ℤ)) * (2 * (d : ℤ)) := by
      exact_mod_cast hmul
    linarith [hmul']
  set k : ℕ := (d - 1) / 2 with hkdef
  have hk2 : d = 2 * k + 1 := by
    have ⟨t, ht⟩ := hodd_d
    omega
  have h2k : 2 * ((k : ℕ) : ℤ) = (d : ℤ) - 1 := by
    have h : ((d : ℕ) : ℤ) = 2 * ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hk2
    linarith
  have h2kP : 2 * ((k : ℕ) : ℤ) * (P : ℤ) = ((d : ℤ) - 1) * (P : ℤ) := by
    rw [← h2k]
  have hB1' : (1 : ℚ) ≤ (P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ)) := hB1
  set b : ℤ := (k : ℤ) * (P : ℤ) - (s₀ : ℤ) * (d : ℤ) with hbdef
  have hbL : (-(L : ℤ)) ≤ b := by
    rw [hbdef]
    have h2 : (2 : ℤ) * ((k : ℤ) * (P : ℤ) - (s₀ : ℤ) * (d : ℤ)) ≥ 2 * (-(L : ℤ)) := by
      linarith [h2kP, h2L, key]
    linarith [h2]
  have hkPd : (k : ℤ) * (P : ℤ) - (d : ℤ) ≤ (L : ℤ) := by
    have h2 : (2 : ℤ) * ((k : ℤ) * (P : ℤ)) - 2 * (d : ℤ) ≤ 2 * (L : ℤ) := by
      have hP3Z : (3 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP3
      have hd3Z : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd3
      linarith [h2kP, h2L, hP3Z, hd3Z]
    linarith [h2]
  have hlower : s₀ ≤ absLeastAPLength n := by
    apply (le_absLeastAPLength_iff hs0pos).mpr
    refine ⟨b, d, hdpos, fun j => ?_⟩
    have hi : (j : ℕ) < s₀ := j.isLt
    have hiN : (j : ℕ) ≤ s₀ - 1 := by omega
    have hs01 : 1 ≤ s₀ := by omega
    have hcast : ((((s₀ - 1 : ℕ))) : ℤ) = (s₀ : ℤ) - 1 := by
      rw [Nat.cast_sub hs01, Nat.cast_one]
    have hiZ : ((j : ℕ) : ℤ) ≤ (s₀ : ℤ) - 1 := by
      have hle : ((j : ℕ) : ℤ) ≤ ((((s₀ - 1 : ℕ))) : ℤ) := by exact_mod_cast hiN
      rw [hcast] at hle
      exact hle
    have hd0Z : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdpos.le
    have hid_le : ((j : ℕ) : ℤ) * (d : ℤ) ≤ ((s₀ : ℤ) - 1) * (d : ℤ) :=
      mul_le_mul_of_nonneg_right hiZ hd0Z
    have hid0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) * (d : ℤ) := by
      have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
      exact mul_nonneg hj0 hd0Z
    have hlo : (-(L : ℤ)) ≤ b + ((j : ℕ) : ℤ) * (d : ℤ) := by linarith [hid0, hbL]
    have hhi : b + ((j : ℕ) : ℤ) * (d : ℤ) ≤ (L : ℤ) := by
      have h1 : b + ((j : ℕ) : ℤ) * (d : ℤ) ≤ b + ((s₀ : ℤ) - 1) * (d : ℤ) := by
        linarith [hid_le]
      have h2 : b + ((s₀ : ℤ) - 1) * (d : ℤ) = (k : ℤ) * (P : ℤ) - (d : ℤ) := by
        rw [hbdef]
        ring
      linarith [h1, h2, hkPd]
    have hgcd : Int.gcd (b + ((j : ℕ) : ℤ) * (d : ℤ)) n = 1 := by
      by_contra hcon
      have hgcdN : Nat.gcd (b + ((j : ℕ) : ℤ) * (d : ℤ)).natAbs n ≠ 1 := by
        intro hg
        apply hcon
        have hcop : Nat.Coprime (b + ((j : ℕ) : ℤ) * (d : ℤ)).natAbs n := hg
        have hI : IsCoprime (b + ((j : ℕ) : ℤ) * (d : ℤ)) ((n : ℕ) : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
        exact Int.isCoprime_iff_gcd_eq_one.mp hI
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hgcdN
      have hqA : q ∣ (b + ((j : ℕ) : ℤ) * (d : ℤ)).natAbs :=
        hqdvd.trans (Nat.gcd_dvd_left _ _)
      have hqn : q ∣ n := hqdvd.trans (Nat.gcd_dvd_right _ _)
      have hqAZ : (q : ℤ) ∣ b + ((j : ℕ) : ℤ) * (d : ℤ) :=
        (Int.natCast_dvd_natCast.mpr hqA).trans Int.natAbs_dvd_self
      rw [← hdp] at hqn
      rcases hq.dvd_mul.mp hqn with hqd | hqP
      · have hqdZ : (q : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hqd
        have hqid : (q : ℤ) ∣ ((j : ℕ) : ℤ) * (d : ℤ) := dvd_mul_of_dvd_right hqdZ _
        have hqb : (q : ℤ) ∣ b := by
          have h := dvd_sub hqAZ hqid
          have heq : (b + ((j : ℕ) : ℤ) * (d : ℤ)) - ((j : ℕ) : ℤ) * (d : ℤ) = b := by
            ring
          rwa [heq] at h
        have hqs0d : (q : ℤ) ∣ (s₀ : ℤ) * (d : ℤ) := dvd_mul_of_dvd_right hqdZ _
        have hqkP : (q : ℤ) ∣ (k : ℤ) * (P : ℤ) := by
          have h := dvd_add hqb hqs0d
          rw [hbdef] at h
          have heq : ((k : ℤ) * (P : ℤ) - (s₀ : ℤ) * (d : ℤ)) + (s₀ : ℤ) * (d : ℤ)
              = (k : ℤ) * (P : ℤ) := by ring
          rwa [heq] at h
        have hqkPN : q ∣ k * P := by
          have h := hqkP
          rw [← Nat.cast_mul] at h
          exact Int.natCast_dvd_natCast.mp h
        rcases hq.dvd_mul.mp hqkPN with hqk | hqP2
        · have h2k' : 2 * k = d - 1 := by
            have ⟨t, ht⟩ := hodd_d
            omega
          have hqd1 : q ∣ d - 1 := by
            have h := dvd_mul_of_dvd_right hqk 2
            rwa [h2k'] at h
          have hq1 : q ∣ 1 := by
            have h := Nat.dvd_sub hqd hqd1
            rwa [show d - (d - 1) = 1 by omega] at h
          exact hq.ne_one (Nat.dvd_one.mp hq1)
        · have hqeq : q = P := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqP2
          rw [hqeq] at hqd
          exact hPd hqd
      · have hqeq : q = P := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqP
        rw [hqeq] at hqAZ
        have hPkP : (P : ℤ) ∣ (k : ℤ) * (P : ℤ) := dvd_mul_left _ _
        have hPdiff : (P : ℤ) ∣ ((s₀ : ℤ) - ((j : ℕ) : ℤ)) * (d : ℤ) := by
          have h := dvd_sub hPkP hqAZ
          have heq : (k : ℤ) * (P : ℤ) - (b + ((j : ℕ) : ℤ) * (d : ℤ))
              = ((s₀ : ℤ) - ((j : ℕ) : ℤ)) * (d : ℤ) := by
            rw [hbdef]
            ring
          rwa [heq] at h
        have hi_le : (j : ℕ) ≤ s₀ := le_of_lt hi
        have hcast2 : ((((s₀ - (j : ℕ) : ℕ))) : ℤ) = (s₀ : ℤ) - ((j : ℕ) : ℤ) := by
          rw [Nat.cast_sub hi_le]
        have hPN : P ∣ (s₀ - (j : ℕ)) * d := by
          rw [← hcast2, ← Nat.cast_mul] at hPdiff
          exact Int.natCast_dvd_natCast.mp hPdiff
        have hPs0i : P ∣ s₀ - (j : ℕ) := (hp.dvd_mul.mp hPN).resolve_right hPd
        have hpos : 0 < s₀ - (j : ℕ) := by omega
        have hle := Nat.le_of_dvd hpos hPs0i
        omega
    simp only [hc]
    refine ⟨?_, ?_, hgcd⟩ <;> linarith [hlo, hhi, hLn]
  have hupper : absLeastAPLength n ≤ s₀ := by
    apply csSup_le'
    rintro s ⟨b, δ, hδ, hmem⟩
    have hmem' : ∀ i < s, (-(L : ℤ)) ≤ b + ((i : ℕ) : ℤ) * (δ : ℤ)
        ∧ b + ((i : ℕ) : ℤ) * (δ : ℤ) ≤ (L : ℤ)
        ∧ Int.gcd (b + ((i : ℕ) : ℤ) * (δ : ℤ)) n = 1 := by
      intro i hi
      simpa only [Nat.cast_mul] using mem_bounds_of_mem_window hL hc (hmem i hi)
    by_contra! hle
    have hBs : (P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ)) < (s : ℚ) := by
      have hlt : ⌊B⌋ < (s : ℤ) := by
        rw [← hs₀]
        exact_mod_cast hle
      have h := Int.floor_lt.mp hlt
      simpa only [hBdef, Int.cast_natCast] using h
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · omega
      · omega
    by_cases hPδ : P ∣ δ
    · by_cases hsub : ∀ q ∈ n.primeFactors, q ∣ δ
      · have hsub' : n.primeFactors ⊆ δ.primeFactors := by
          intro q hq
          exact (Nat.prime_of_mem_primeFactors hq).mem_primeFactors (hsub q hq) hδ.ne'
        have hnd := (Nat.prod_primeFactors_dvd_iff hδ.ne').mpr hsub'
        rw [Nat.prod_primeFactors_of_squarefree hsq] at hnd
        have hδn : n ≤ δ := Nat.le_of_dvd hδ hnd
        have hs1' : s ≤ 1 := by
          by_contra! hc
          have hspos : 0 < s := by omega
          have h0 : (-(L : ℤ)) ≤ b := by simpa using (hmem' 0 hspos).1
          have h1 : b + (((s - 1 : ℕ)) : ℤ) * (δ : ℤ) ≤ (L : ℤ) :=
            (hmem' (s - 1) (by omega)).2.1
          have hspan := span_le_of_mem n h0 h1 h2L'
          have hmul : ((((s - 1 : ℕ))) : ℤ) * ((n : ℕ) : ℤ)
              ≤ ((((s - 1 : ℕ))) : ℤ) * (δ : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hδn)
              (by exact_mod_cast Nat.zero_le (s - 1))
          have hge1 : (1 : ℤ) ≤ ((((s - 1 : ℕ))) : ℤ) := by
            have h1N : 1 ≤ s - 1 := by omega
            exact_mod_cast h1N
          have hge : ((n : ℕ) : ℤ) ≤ ((((s - 1 : ℕ))) : ℤ) * ((n : ℕ) : ℤ) := by
            have h := mul_le_mul_of_nonneg_right hge1
              (show (0 : ℤ) ≤ ((n : ℕ) : ℤ) by exact_mod_cast Nat.zero_le n)
            simpa using h
          linarith [hge, hmul, hspan]
        have hs1Q : (s : ℚ) ≤ 1 := by exact_mod_cast hs1'
        linarith [hBs, hB1', hs1Q]
      · push Not at hsub
        obtain ⟨q, hqmem, hqδ⟩ := hsub
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
        have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
        have hs : s ≤ longestAPLengthWithDiff (-⌈(n : ℚ) / 2⌉) n δ :=
          le_csSup ⟨n, fun _ ⟨_, ht⟩ => apLength_le hδ ht⟩ ⟨b, hmem⟩
        have hprime : longestAPLengthWithDiff (-⌈(n : ℚ) / 2⌉) n δ ≤ q - 1 :=
          longestAPLengthWithDiff_le_prime_sub_one (-⌈(n : ℚ) / 2⌉) hn hδ hq hqn hqδ
        have hsq1 : s ≤ q - 1 := hs.trans hprime
        have hqP : q ≠ P := fun heq => hqδ (by rw [heq]; exact hPδ)
        have hqle : q ≤ P := Finset.le_sup (f := id) hqmem
        have hqP' : q ≤ P - 1 := by omega
        have hqn' : q ∣ d * P := by
          have h := hqn
          rw [← hdp] at h
          exact h
        have hqd : q ∣ d :=
          (hq.dvd_mul.mp hqn').resolve_right
            (fun h => hqP ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
        have hqd' : q ≤ d := Nat.le_of_dvd hdpos hqd
        have hq1 : 1 ≤ q := by
          have h := hq.pos
          omega
        exact lt_bound_of_le_sub_one hdpos hd3 hq1 hqP' hqd' hsq1 hBs
    · have hs : s ≤ longestAPLengthWithDiff (-⌈(n : ℚ) / 2⌉) n δ :=
        le_csSup ⟨n, fun _ ⟨_, ht⟩ => apLength_le hδ ht⟩ ⟨b, hmem⟩
      have hprime : longestAPLengthWithDiff (-⌈(n : ℚ) / 2⌉) n δ ≤ P - 1 :=
        longestAPLengthWithDiff_le_prime_sub_one (-⌈(n : ℚ) / 2⌉) hn hδ hp hpn hPδ
      have hsP : s ≤ P - 1 := hs.trans hprime
      have hsP' : s ≤ P := by omega
      by_cases hex : ∃ q, q.Prime ∧ q ∣ d ∧ ¬ q ∣ δ
      · obtain ⟨q, hq, hqd0, hqδ⟩ := hex
        have hqn : q ∣ n := hqd0.trans hdn
        have hqmem : q ∈ n.primeFactors := hq.mem_primeFactors hqn (by omega)
        have hprime2 : longestAPLengthWithDiff (-⌈(n : ℚ) / 2⌉) n δ ≤ q - 1 :=
          longestAPLengthWithDiff_le_prime_sub_one (-⌈(n : ℚ) / 2⌉) hn hδ hq hqn hqδ
        have hsq1 : s ≤ q - 1 := hs.trans hprime2
        have hqP : q ≠ P := fun heq => hPd (by rw [← heq]; exact hqd0)
        have hqle : q ≤ P := Finset.le_sup (f := id) hqmem
        have hqP' : q ≤ P - 1 := by omega
        have hqd' : q ≤ d := Nat.le_of_dvd hdpos hqd0
        have hq1 : 1 ≤ q := by
          have h := hq.pos
          omega
        exact lt_bound_of_le_sub_one hdpos hd3 hq1 hqP' hqd' hsq1 hBs
      · have hall : ∀ q, q.Prime → q ∣ d → q ∣ δ := by
          intro q hqp hqd0
          by_contra hqd1
          exact hex ⟨q, hqp, hqd0, hqd1⟩
        have hsqd : Squarefree d := fun x hx => hsq x (hx.trans hdn)
        have hsub : d.primeFactors ⊆ δ.primeFactors := by
          intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          exact hqp.mem_primeFactors (hall q hqp (Nat.dvd_of_mem_primeFactors hq)) hδ.ne'
        have hddvd : d ∣ δ := by
          have h := (Nat.prod_primeFactors_dvd_iff hδ.ne').mpr hsub
          rwa [Nat.prod_primeFactors_of_squarefree hsqd] at h
        have hδd : d ≤ δ := Nat.le_of_dvd hδ hddvd
        by_cases h2d : 2 * d ≤ δ
        · have hspos : 0 < s := by omega
          have h0 : (-(L : ℤ)) ≤ b := by simpa using (hmem' 0 hspos).1
          have h1 : b + ((((s - 1 : ℕ))) : ℤ) * (δ : ℤ) ≤ (L : ℤ) :=
            (hmem' (s - 1) (by omega)).2.1
          have hspan := span_le_of_mem n h0 h1 h2L'
          have hmul : ((((s - 1 : ℕ))) : ℤ) * (2 * ((d : ℕ) : ℤ))
              ≤ ((((s - 1 : ℕ))) : ℤ) * (δ : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast h2d)
              (by exact_mod_cast Nat.zero_le (s - 1))
          have hlt : 2 * ((((s - 1 : ℕ))) : ℤ) * ((d : ℕ) : ℤ)
              < ((d : ℕ) : ℤ) * ((P : ℕ) : ℤ) := by
            linarith [hmul, hspan, hdp']
          have h2s1 : 2 * ((((s - 1 : ℕ))) : ℤ) < (P : ℤ) := by
            by_contra! hc
            have hd0Z : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdpos.le
            have hle := mul_le_mul_of_nonneg_right hc hd0Z
            linarith [hlt, hle]
          have hcastS : ((((s - 1 : ℕ))) : ℤ) = ((s : ℕ) : ℤ) - 1 := by
            rw [Nat.cast_sub hs1, Nat.cast_one]
          have hsM : 2 * ((s : ℕ) : ℤ) ≤ (P : ℤ) + 1 := by
            rw [hcastS] at h2s1
            linarith [h2s1]
          have h3 : (2 : ℚ) * ((s : ℕ) : ℚ) ≤ (P : ℚ) + 1 := by exact_mod_cast hsM
          have h2d0 : (0 : ℚ) < 2 * ((d : ℕ) : ℚ) := by
            have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
            linarith
          have hBs' : (P : ℚ) - (s : ℚ) < ((P : ℚ) + 1) / (2 * (d : ℚ)) := by
            linarith [hBs]
          have h'' : ((P : ℚ) - (s : ℚ)) * (2 * (d : ℚ)) < (P : ℚ) + 1 :=
            (lt_div_iff₀ h2d0).mp hBs'
          have hge : (((P : ℚ) - 1) / 2) * (2 * (d : ℚ))
              ≤ ((P : ℚ) - (s : ℚ)) * (2 * (d : ℚ)) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt h2d0)
            linarith [h3]
          have h4 : (d : ℚ) * ((P : ℚ) - 1) < (P : ℚ) + 1 := by linarith [h'', hge]
          have h4Z : (d : ℤ) * ((P : ℤ) - 1) < (P : ℤ) + 1 := by exact_mod_cast h4
          have hPposZ : (0 : ℤ) ≤ (P : ℤ) := by exact_mod_cast Nat.zero_le P
          have hd3Z : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd3
          have hPd2 : (P : ℤ) * 2 ≤ (P : ℤ) * ((d : ℤ) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hd3Z]) hPposZ
          have h2Plt : 2 * (P : ℤ) < (d : ℤ) + 1 := by linarith [h4Z, hPd2]
          have hd2P : (2 : ℤ) * (P : ℤ) ≤ (d : ℤ) := by omega
          have hBge : ((P : ℚ) + 1) / (2 * (d : ℚ)) < 1 := by
            rw [div_lt_one h2d0]
            have hd2PQ : 2 * (P : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2P
            have hP3Q : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
            linarith
          have h1Q : (P : ℚ) - 1 < (s : ℚ) := by linarith [hBs, hBge]
          have hsPge : P ≤ s := by
            by_contra! hlt
            have hle : s ≤ P - 1 := by omega
            have hP1 : 1 ≤ P := by omega
            have hcastP : ((((P - 1 : ℕ))) : ℚ) = (P : ℚ) - 1 := by
              rw [Nat.cast_sub hP1, Nat.cast_one]
            have h3' : ((s : ℕ) : ℚ) ≤ ((((P - 1 : ℕ))) : ℚ) := by exact_mod_cast hle
            rw [hcastP] at h3'
            linarith [h1Q, h3']
          have hsPgeZ : (P : ℤ) ≤ ((s : ℕ) : ℤ) := by exact_mod_cast hsPge
          have hP3Z : (3 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP3
          omega
        · have hδeq : δ = d := by
            obtain ⟨k', hk'⟩ := hddvd
            have hk1 : 1 ≤ k' := by
              rcases Nat.eq_zero_or_pos k' with rfl | hpos
              · simp at hk'
                omega
              · omega
            have hk2 : k' < 2 := by
              by_contra! hc
              have hle : d * 2 ≤ d * k' :=
                mul_le_mul_of_nonneg_left hc (Nat.zero_le d)
              linarith [hle, hk', h2d]
            have hk'1 : k' = 1 := by omega
            rw [hk'1, mul_one] at hk'
            exact hk'
          subst hδeq
          set v : ℕ := P - s with hvdef
          have hv : ((v : ℕ) : ℚ) = (P : ℚ) - ((s : ℕ) : ℚ) := by
            rw [hvdef, Nat.cast_sub hsP']
          have h2d0 : (0 : ℚ) < 2 * ((d : ℕ) : ℚ) := by
            have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
            linarith
          have hBs' : (P : ℚ) - (s : ℚ) < ((P : ℚ) + 1) / (2 * (d : ℚ)) := by
            linarith [hBs]
          have h2vd : 2 * (v : ℚ) * (d : ℚ) < (P : ℚ) + 1 := by
            have h'' := (lt_div_iff₀ h2d0).mp hBs'
            rw [hv]
            linear_combination h''
          obtain ⟨istar, hiP, hdiv⟩ : ∃ i : ℕ, i < P ∧ (P : ℤ) ∣ b + i * d := by
            let : Fact P.Prime := ⟨hp⟩
            let x := -(b : ZMod P) / (d : ZMod P)
            have hd : (d : ZMod P) ≠ 0 :=
              fun h => hPδ ((ZMod.natCast_eq_zero_iff ..).mp h)
            refine ⟨x.val, x.val_lt, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
            push_cast
            rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_neg_cancel]
          have his : s ≤ istar := by
            by_contra! hlt
            have hmem_i := hmem' istar hlt
            have hcommon :=
              Int.dvd_coe_gcd hdiv (Int.natCast_dvd_natCast.mpr hpn)
            rw [hmem_i.2.2] at hcommon
            exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hcommon)
          obtain ⟨k1, hk1⟩ := hdiv
          set E : ℕ := (P - 1) / 2 with hEdef
          have hE : P = 2 * E + 1 := by
            have ⟨t, ht⟩ := hodd_P
            omega
          have h2E : 2 * ((E : ℕ) : ℤ) = (P : ℤ) - 1 := by
            have h : ((P : ℕ) : ℤ) = 2 * ((E : ℕ) : ℤ) + 1 := by exact_mod_cast hE
            linarith
          have hspos : 0 < s := by omega
          have hb0 : (-(L : ℤ)) ≤ b := by simpa using (hmem' 0 hspos).1
          have hd0Z : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdpos.le
          have hid : ((s : ℕ) : ℤ) * ((d : ℕ) : ℤ)
              ≤ ((istar : ℕ) : ℤ) * ((d : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast his) hd0Z
          have hsv : s + v = P := by omega
          have hsvZ : ((s : ℕ) : ℤ) + ((v : ℕ) : ℤ) = (P : ℤ) := by exact_mod_cast hsv
          have h1 : (((s : ℕ) : ℤ) + ((v : ℕ) : ℤ)) * ((d : ℕ) : ℤ)
              = ((P : ℕ) : ℤ) * ((d : ℕ) : ℤ) := by
            rw [hsvZ]
          have hPdL : ((d : ℕ) : ℤ) * ((P : ℕ) : ℤ) = 2 * (L : ℤ) + 1 := by
            linarith [hdp', hLn]
          have hlo1 : (L : ℤ) + 1 - ((v : ℕ) : ℤ) * ((d : ℕ) : ℤ) ≤ (P : ℤ) * k1 := by
            linarith only [hk1, hb0, hid, h1, hPdL]
          have histar_le : ((istar : ℕ) : ℤ) ≤ (P : ℤ) - 1 := by omega
          have hid2 : ((istar : ℕ) : ℤ) * ((d : ℕ) : ℤ)
              ≤ ((P : ℤ) - 1) * ((d : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right histar_le hd0Z
          have hbL : b ≤ (L : ℤ) - ((((s - 1 : ℕ))) : ℤ) * ((d : ℕ) : ℤ) := by
            have htmp := (hmem' (s - 1) (by omega)).2.1
            linarith [htmp]
          have hv' : ((v : ℕ) : ℤ) = (P : ℤ) - ((s : ℕ) : ℤ) := by
            rw [hvdef, Nat.cast_sub hsP']
          have h2 : ((v : ℕ) : ℤ) * ((d : ℕ) : ℤ)
              = ((P : ℤ) - ((s : ℕ) : ℤ)) * ((d : ℕ) : ℤ) := by
            rw [hv']
          have hcastS : ((((s - 1 : ℕ))) : ℤ) = ((s : ℕ) : ℤ) - 1 := by
            rw [Nat.cast_sub hs1, Nat.cast_one]
          have hmulS : ((((s - 1 : ℕ))) : ℤ) * ((d : ℕ) : ℤ)
              = (((s : ℕ) : ℤ) - 1) * ((d : ℕ) : ℤ) := by
            rw [hcastS]
          have hhi1 : (P : ℤ) * k1 ≤ (L : ℤ) + ((v : ℕ) : ℤ) * ((d : ℕ) : ℤ) := by
            linarith only [hk1, hid2, hbL, h2, hmulS]
          have hk'E : (L : ℤ) - ((E : ℕ) : ℤ) = ((k : ℕ) : ℤ) * (P : ℤ) := by
            linarith only [h2L, h2E, h2kP]
          have hk'M : (L : ℤ) + (((E : ℕ) : ℤ) + 1) = (((k : ℕ) : ℤ) + 1) * (P : ℤ) := by
            have h2k1 : 2 * (((k : ℕ) : ℤ) + 1) = (d : ℤ) + 1 := by linarith [h2k]
            have hkk2 : 2 * ((((k : ℕ) : ℤ) + 1) * (P : ℤ))
                = ((d : ℤ) + 1) * (P : ℤ) := by
              rw [← h2k1]
              ring
            linarith only [h2L, h2E, hkk2]
          have h2vdZ : 2 * ((v : ℕ) : ℤ) * ((d : ℕ) : ℤ) < (P : ℤ) + 1 := by
            exact_mod_cast h2vd
          have hlow : (L : ℤ) - ((E : ℕ) : ℤ)
              < (L : ℤ) + 1 - ((v : ℕ) : ℤ) * ((d : ℕ) : ℤ) := by
            linarith only [h2vdZ, h2E]
          have hhigh : (L : ℤ) + ((v : ℕ) : ℤ) * ((d : ℕ) : ℤ)
              < (L : ℤ) + ((E : ℕ) : ℤ) + 1 := by
            linarith only [h2vdZ, h2E]
          have hkk_lo : ((k : ℕ) : ℤ) * (P : ℤ) < (P : ℤ) * k1 := by
            rw [← hk'E]
            linarith only [hlow, hlo1]
          have hkk_hi : (P : ℤ) * k1 < (((k : ℕ) : ℤ) + 1) * (P : ℤ) := by
            rw [← hk'M]
            linarith only [hhi1, hhigh]
          have hk1lo : ((k : ℕ) : ℤ) < k1 := by
            by_contra! hc
            have hP0 : (0 : ℤ) ≤ (P : ℤ) := by exact_mod_cast Nat.zero_le P
            have hle := mul_le_mul_of_nonneg_right hc hP0
            linarith only [hkk_lo, hle]
          have hk1hi : k1 < ((k : ℕ) : ℤ) + 1 := by
            by_contra! hc
            have hP0 : (0 : ℤ) ≤ (P : ℤ) := by exact_mod_cast Nat.zero_le P
            have hle := mul_le_mul_of_nonneg_right hc hP0
            linarith only [hkk_hi, hle]
          omega
  have hgs : absLeastAPLength n = s₀ := le_antisymm hupper hlower
  rw [hgs]
  exact hs₀

end

end MetaMathlibExt
