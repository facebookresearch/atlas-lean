/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReducedResidueLongestAP
import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.ReducedResidueCenteredAPWitness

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

/-- Clearing denominators in the claimed length: for a positive natural number `d`, a natural
number `P` and an integer `s`, `s ≤ ⌊P - (P + 1) / (2 * d)⌋` exactly when
`P + 1 ≤ 2 * d * (P - s)`. -/
private theorem le_floor_bound_iff {P d : ℕ} (hd : 0 < d) (s : ℤ) :
    s ≤ ⌊(P : ℚ) - ((P : ℚ) + 1) / (2 * (d : ℚ))⌋ ↔ (P : ℤ) + 1 ≤ 2 * d * (P - s) := by
  have h2d : (0 : ℚ) < 2 * d := by positivity
  rw [Int.le_floor, le_sub_comm, div_le_iff₀ h2d, mul_comm]
  exact_mod_cast Iff.rfl

/-- A prime `q` dividing `n` but not the difference `δ` divides some term `b + i * δ` with
`i < q`; if the first `s` terms are all coprime to `n`, then `s ≤ i`. -/
private theorem exists_dvd_term_of_prime {n s q δ : ℕ} {b : ℤ} (hq : q.Prime) (hqn : q ∣ n)
    (hqδ : ¬ q ∣ δ) (hgcd : ∀ i < s, Int.gcd (b + (i : ℤ) * δ) n = 1) :
    ∃ i : ℕ, s ≤ i ∧ i < q ∧ (q : ℤ) ∣ b + i * δ := by
  let : Fact q.Prime := ⟨hq⟩
  let x := -(b : ZMod q) / (δ : ZMod q)
  have hδ : (δ : ZMod q) ≠ 0 := fun h => hqδ ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hdiv : (q : ℤ) ∣ b + x.val * δ := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hδ, add_neg_cancel]
  refine ⟨x.val, ?_, x.val_lt, hdiv⟩
  by_contra! hlt
  have hcommon := Int.dvd_coe_gcd hdiv (Int.natCast_dvd_natCast.mpr hqn)
  rw [hgcd _ hlt] at hcommon
  exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp hcommon)

/-- The terms of the extremal progression are reduced residues: if `P` is a prime coprime to
`d = 2 * k + 1` and `j < s < P`, then `k * P - s * d + j * d` is coprime to `P * d`. -/
private theorem gcd_extremal_term {P d k s j : ℕ} (hp : P.Prime) (hPd : P.Coprime d)
    (hk : d = 2 * k + 1) (hj : j < s) (hs : s < P) :
    Int.gcd ((k : ℤ) * P - s * d + j * d) (P * d : ℕ) = 1 := by
  have hPd' : IsCoprime (P : ℤ) d := Nat.isCoprime_iff_coprime.mpr hPd
  have hkd : IsCoprime (k : ℤ) d := ⟨-2, 1, by rw [hk]; push_cast; ring⟩
  have hsj : IsCoprime ((s - j : ℕ) : ℤ) P :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  rw [← Int.isCoprime_iff_gcd_eq_one, Nat.cast_mul]
  refine IsCoprime.mul_right ?_ ?_
  · convert (hsj.neg_left.mul_left hPd'.symm).add_mul_left_left (k : ℤ) using 1
    push_cast [Nat.cast_sub hj.le]
    ring
  · convert (hkd.mul_left hPd').add_mul_left_left ((j : ℤ) - s) using 1
    ring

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
  -- Write `n = P * d` with `P` prime and coprime to `d = 2 * k + 1 ≥ 3`.
  obtain ⟨P, hpmem, hP⟩ :=
    n.primeFactors.exists_mem_eq_sup (Nat.nonempty_primeFactors.mpr hn) id
  have hp := Nat.prime_of_mem_primeFactors hpmem
  obtain ⟨d, rfl⟩ := Nat.dvd_of_mem_primeFactors hpmem
  rw [hP, id, Nat.mul_div_cancel_left d hp.pos]
  have hPd : P.Coprime d := Nat.coprime_of_squarefree_mul hsq
  obtain ⟨hoddP, k, hk⟩ := Nat.odd_mul.mp hodd
  have hd3 : 3 ≤ d := by
    have : d ≠ 1 := fun h => hnp (by rwa [h, mul_one])
    omega
  have hP3 : 3 ≤ P := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hoddP
    omega
  obtain ⟨L, hL⟩ := hodd
  have hLZ : (P : ℤ) * d = 2 * L + 1 := by exact_mod_cast hL
  have hkP : (P : ℤ) * d = 2 * (k * P) + P := by rw [hk]; push_cast; ring
  have hc : ⌈((P * d : ℕ) : ℚ) / 2⌉ = (L : ℤ) + 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.ceil_natCast_div_natCast]
    omega
  have hfloor := le_floor_bound_iff (P := P) (d := d) (by omega)
  have h1 := (hfloor 1).mpr (by nlinarith)
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans h1)
  rw [hs] at hfloor h1 ⊢
  have key := (hfloor s).mp le_rfl
  have hsP : s < P := by
    have : (0 : ℤ) < P - s := pos_of_mul_pos_right (by omega) (show (0 : ℤ) ≤ 2 * d by omega)
    omega
  norm_cast
  apply le_antisymm
  · -- A progression `b, b + δ, …, b + s * δ` of length `s + 1` is impossible.
    by_contra! hlt
    obtain ⟨b, δ, hδ, hmem⟩ := (le_absLeastAPLength_iff s.succ_pos).mp hlt
    rw [hc] at hmem
    have hgcd : ∀ i < s + 1, Int.gcd (b + (i : ℤ) * δ) (P * d : ℕ) = 1 :=
      fun i hi => (hmem ⟨i, hi⟩).2.2
    have hfirst := (hmem 0).1
    have hlast := (hmem (Fin.last s)).2.1
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_mul, add_zero] at hfirst hlast
    push_cast at hlast
    have hbound : 2 * (d : ℤ) * (P - (s + 1)) < P + 1 :=
      lt_of_not_ge fun h => absurd ((hfloor (s + 1)).mpr h) (by omega)
    by_cases hex : ∃ q, q.Prime ∧ q ∣ d ∧ ¬ q ∣ δ
    · -- A prime `q ∣ d` not dividing `δ` gives `s + 1 < q ≤ d` and `q < P`.
      obtain ⟨q, hq, hqd, hqδ⟩ := hex
      obtain ⟨i, hsi, hiq, -⟩ := exists_dvd_term_of_prime hq (hqd.mul_left P) hqδ hgcd
      have hqP : q ≠ P := fun h => hp.coprime_iff_not_dvd.mp hPd (h ▸ hqd)
      have hqle : q ≤ P := (Finset.le_sup (f := id)
        (hq.mem_primeFactors (hqd.mul_left P) (by omega))).trans hP.le
      have hqd' := Nat.le_of_dvd (by omega) hqd
      have h2 : (0 : ℤ) ≤ 2 * d * (P - (s + 1) - 2) := mul_nonneg (by omega) (by omega)
      have h3 : (0 : ℤ) ≤ (2 * d - 6) * (P - (s + 1)) := mul_nonneg (by omega) (by omega)
      have h4 : (s : ℤ) + 2 ≤ d := by omega
      linarith
    push Not at hex
    have hdδ : d ∣ δ := by
      rw [← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (dvd_mul_left d P)),
        Nat.prod_primeFactors_dvd_iff hδ.ne']
      intro q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      exact hq'.mem_primeFactors (hex q hq' (Nat.dvd_of_mem_primeFactors hq)) hδ.ne'
    obtain ⟨c, rfl⟩ := hdδ
    have hc0 : c ≠ 0 := by rintro rfl; simp at hδ
    by_cases hc1 : c = 1
    · -- For `δ = d` the multiple of `P` hit lies strictly between `k * P` and `(k + 1) * P`.
      subst hc1
      rw [mul_one] at hgcd hlast
      obtain ⟨i, hsi, hiP, m, hm⟩ := exists_dvd_term_of_prime hp (dvd_mul_right P d)
        (hp.coprime_iff_not_dvd.mp hPd) hgcd
      have hlo : ((s : ℤ) + 1) * d ≤ i * d := by gcongr; exact_mod_cast hsi
      have hhi : (i : ℤ) * d ≤ (P - 1) * d := by gcongr; omega
      have hkm : (k : ℤ) < m := by
        refine lt_of_mul_lt_mul_left (a := (P : ℤ)) ?_ (by omega)
        linarith
      have hmk : m < k + 1 := by
        refine lt_of_mul_lt_mul_left (a := (P : ℤ)) ?_ (by omega)
        linarith
      omega
    · -- For `δ ≥ 2 * d` the span of the window is too short.
      have hspan : (s : ℤ) * (d * 2) ≤ s * (d * c : ℕ) := by
        push_cast
        gcongr
        omega
      have h2s : 2 * (s : ℤ) < P := by
        refine lt_of_mul_lt_mul_left (a := (d : ℤ)) ?_ (by omega)
        linarith
      have h3 : (0 : ℤ) ≤ (2 * d - 6) * (P - (s + 1)) := mul_nonneg (by omega) (by omega)
      linarith
  · -- The progression of difference `d` starting at `k * P - s * d` has length `s`.
    refine (le_absLeastAPLength_iff (by omega)).mpr
      ⟨k * P - s * d, d, by omega, fun j => ?_⟩
    have hj : ((j : ℕ) : ℤ) * d ≤ (s - 1) * d := by gcongr; omega
    have hj0 : (0 : ℤ) ≤ (j : ℕ) * d := by positivity
    rw [hc]
    refine ⟨by linarith, ?_, gcd_extremal_term hp hPd hk j.isLt hsP⟩
    push_cast
    linarith

end

end MetaMathlibExt
