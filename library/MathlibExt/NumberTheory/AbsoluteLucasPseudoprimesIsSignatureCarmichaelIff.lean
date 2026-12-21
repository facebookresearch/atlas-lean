/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoPrimeDCarmichael
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.List.Forall2
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring


/-!
# Korselt criterion for signature Carmichael numbers

This module defines Carmichael numbers of a signature and characterizes them by squarefreeness,
the number of prime factors, and divisibility at each prime with its prescribed sign.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 4 and Theorem 3 (`integers-2026-A102-thm-3`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Carmichael numbers of a signature.** Let $\sigma = (\varepsilon_1, \dots, \varepsilon_r)$ be a
list of integers. A natural number $n$ is $\sigma$-Carmichael when every $\varepsilon_i$ is $1$ or
$-1$, $r \ge 2$, $n$ is odd and squarefree with exactly $r$ prime factors $p_1 < \dots < p_r$, and
$n$ is $D$-Carmichael for every integer $D \equiv 0$ or $1 \pmod 4$ whose Jacobi symbols satisfy
$\left(\frac{D}{p_i}\right) = \varepsilon_i$ for all $i$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 4. -/
def IsSignatureCarmichael (σ : List ℤ) (n : ℕ) : Prop :=
  Squarefree n ∧ Odd n ∧ 2 ≤ σ.length ∧ n.primeFactorsList.length = σ.length ∧
    (∀ e ∈ σ, e = 1 ∨ e = -1) ∧
    ∀ D : ℤ, (D % 4 = 0 ∨ D % 4 = 1) →
      n.primeFactorsList.map (fun p => jacobiSym D p) = σ → IsDCarmichael D n

private lemma sign_residue {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {e : ℤ}
    (he : e = 1 ∨ e = -1) : ∃ a : ℕ, jacobiSym a p = e := by
  rcases he with rfl | rfl
  · exact ⟨1, by simp⟩
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by simpa only [ZMod.ringChar_zmod_n] using hp₂)
    refine ⟨a.val, ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
    simpa using ha

private lemma realize_signs {l : List ℕ} (hp : ∀ p ∈ l, p.Prime)
    (ho : ∀ p ∈ l, p ≠ 2) (hn : l.Nodup) {σ : List ℤ} (hl : l.length = σ.length)
    (hs : ∀ e ∈ σ, e = 1 ∨ e = -1) : ∃ a : ℕ, l.map (fun p => jacobiSym a p) = σ := by
  induction l generalizing σ with
  | nil =>
    have : σ = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst σ
    exact ⟨0, rfl⟩
  | cons p l ih =>
    cases σ with
    | nil => simp at hl
    | cons e σ =>
      obtain ⟨b, hb⟩ := sign_residue (hp p (by simp)) (ho p (by simp)) (hs e (by simp))
      obtain ⟨a, ha⟩ := ih (fun q hq => hp q (by simp [hq]))
        (fun q hq => ho q (by simp [hq])) hn.of_cons (by simpa using hl)
        (fun f hf => hs f (by simp [hf]))
      have hc : p.Coprime l.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes (hp p (by simp)) (hp q (by simp [hq]))).mpr
          (fun heq => (List.nodup_cons.mp hn).1 (heq ▸ hq))
      let k := Nat.chineseRemainder hc b a
      refine ⟨k, ?_⟩
      have hk : jacobiSym (k : ℕ) p = e :=
        (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr k.property.1)).trans hb
      have htail : l.map (fun q => jacobiSym (k : ℕ) q) = σ := by
        rw [← ha]
        exact List.map_congr_left fun q hq =>
          jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr
            (k.property.2.of_dvd (List.dvd_prod hq)))
      simp only [List.map_cons, hk, htail]

private lemma signature_product {n : ℕ} (hn : n ≠ 0) {D : ℤ} {σ : List ℤ}
    (hm : n.primeFactorsList.map (fun p => jacobiSym D p) = σ) :
    jacobiSym D n = σ.prod := by
  rw [← hm, ← jacobiSym.list_prod_right
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero), Nat.prod_primeFactorsList hn]

private lemma signature_coprime {n : ℕ} (hn : n ≠ 0) {D : ℤ} {σ : List ℤ}
    (hs : ∀ e ∈ σ, e = 1 ∨ e = -1)
    (hm : n.primeFactorsList.map (fun p => jacobiSym D p) = σ) : IsCoprime D n := by
  have hprod : σ.prod ≠ 0 := List.prod_ne_zero (by
    intro h
    have := hs 0 h
    rcases this with h | h <;> norm_num at h)
  have hj : jacobiSym D n ≠ 0 := by rwa [signature_product hn hm]
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hc
  exact hj (jacobiSym.eq_zero_iff.mpr ⟨hn, hc⟩)

/-- **Korselt criterion for $\sigma$-Carmichael numbers.** Let
$\sigma = (\varepsilon_1, \dots, \varepsilon_r)$ be a list of signs $\varepsilon_i \in \{1, -1\}$ of
length $r \ge 2$, put $\varepsilon_\sigma = \varepsilon_1 \cdots \varepsilon_r$, and let $n$ be an
odd natural number. Then $n$ is $\sigma$-Carmichael if and only if $n$ is squarefree, has exactly
$r$ prime factors $p_1 < \dots < p_r$, and satisfies
$p_i - \varepsilon_i \mid n - \varepsilon_\sigma$ for every $i$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 3 (`integers-2026-A102-thm-3`). -/
public theorem isSignatureCarmichael_iff {σ : List ℤ} (hσ : ∀ e ∈ σ, e = 1 ∨ e = -1)
    (hlen : 2 ≤ σ.length) {n : ℕ} (hodd : Odd n) :
    IsSignatureCarmichael σ n ↔
      Squarefree n ∧ n.primeFactorsList.length = σ.length ∧
        ∀ pe ∈ n.primeFactorsList.zip σ, ((pe.1 : ℤ) - pe.2) ∣ ((n : ℤ) - σ.prod)
    := by
  constructor
  · intro h
    obtain ⟨hsf, _, _, hlen', _, hall⟩ := h
    obtain ⟨a, ha⟩ := realize_signs (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
      (fun p hp => hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp))
      hsf.nodup_primeFactorsList hlen' hσ
    let D : ℤ := 4 * a
    have hm : n.primeFactorsList.map (fun p => jacobiSym D p) = σ := by
      rw [← ha]
      apply List.map_congr_left
      intro p hp
      simp only [D, jacobiSym.mul_left, jacobiSym.at_four
        ((Nat.prime_of_mem_primeFactorsList hp).odd_of_ne_two
          (hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp))), one_mul]
    have hdc := hall D (Or.inl (by simp [D])) hm
    have hj := signature_product hsf.ne_zero hm
    have hrel : List.Forall₂ (fun p e => jacobiSym D p = e) n.primeFactorsList σ := by
      rw [← hm, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr (fun _ _ => rfl)
    refine ⟨hsf, hlen', ?_⟩
    intro pe hpe
    obtain ⟨p, e⟩ := pe
    have hp := (List.of_mem_zip hpe).1
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd := Nat.dvd_of_mem_primeFactorsList hp
    have he : jacobiSym D p = e := (List.forall₂_iff_zip.mp hrel).2 hpe
    have hn : n / p * p = n := Nat.div_mul_cancel hdvd
    have hc : (n / p).Coprime p :=
      Nat.coprime_of_squarefree_mul (by rwa [hn])
    have hco := threeQR_isDCarmichael_iff.cofactor_dvd hprime hc (by rwa [hn])
    have hmul := jacobiSym.mul_right' D (b₁ := n / p)
      (by intro hz; rw [hz, zero_mul] at hn; exact hsf.ne_zero hn.symm) hprime.ne_zero
    have hlocal : (p : ℤ) - jacobiSym D p ∣
        ((n / p : ℕ) : ℤ) * p - jacobiSym D (n / p) * jacobiSym D p := by
      convert dvd_add (dvd_mul_left ((p : ℤ) - jacobiSym D p) ((n / p : ℕ) : ℤ))
        (dvd_mul_of_dvd_left hco (jacobiSym D p)) using 1
      ring
    have hcast : ((n / p : ℕ) : ℤ) * p = n := by exact_mod_cast hn
    rw [hcast, ← hmul, hn, hj, he] at hlocal
    exact hlocal
  · rintro ⟨hsf, hlen', hd⟩
    refine ⟨hsf, hodd, hlen, hlen', hσ, ?_⟩
    intro D hD hm
    have hc := signature_coprime hsf.ne_zero hσ hm
    have hj := signature_product hsf.ne_zero hm
    have hgt : 1 < n := by
      have hn1 : n ≠ 1 := by
        intro hn
        simp [hn] at hlen'
        omega
      have hn0 := hsf.ne_zero
      omega
    have hnp : ¬ n.Prime := by
      intro hp
      rw [Nat.primeFactorsList_prime hp] at hlen'
      simp only [List.length_singleton] at hlen'
      omega
    have horders : ∀ p ∈ n.primeFactorsList,
        (p : ℤ) - jacobiSym D p ∣ (n : ℤ) - σ.prod := by
      have hr : List.Forall₂ (fun (p : ℕ) (e : ℤ) => (p : ℤ) - e ∣ (n : ℤ) - σ.prod)
          n.primeFactorsList σ := List.forall₂_iff_zip.mpr
        ⟨hlen', fun hpe => hd _ hpe⟩
      rw [← hm, List.forall₂_map_right_iff] at hr
      simpa only [hm] using List.forall₂_same.mp hr
    refine ⟨hD, hodd, hgt, hnp, hc, ?_⟩
    intro s _ hdisc hQ
    have hfac : (∏ p ∈ n.primeFactors, (p : ℤ)) = n := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    conv_lhs => rw [← hfac]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).isCoprime
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hmem := (Nat.mem_primeFactorsList hsf.ne_zero).mpr ⟨hprime, hpn⟩
      have hDp : IsCoprime D p := hc.of_isCoprime_of_dvd_right (by exact_mod_cast hpn)
      have hQp : IsCoprime s.q p := hQ.of_isCoprime_of_dvd_right (by exact_mod_cast hpn)
      apply threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hprime
        (hodd.ne_two_of_dvd_nat hpn) hDp s hdisc hQp
      have hsign := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hDp)
      have hnSign := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hc)
      have hpnonneg : 0 ≤ (p : ℤ) - jacobiSym D p := by
        have := hprime.two_le
        rcases hsign with h | h <;> rw [h] <;> omega
      have hnnonneg : 0 ≤ (n : ℤ) - jacobiSym D n := by
        rcases hnSign with h | h <;> rw [h] <;> omega
      apply Int.natCast_dvd_natCast.mp
      rw [Int.toNat_of_nonneg hpnonneg, Int.toNat_of_nonneg hnnonneg, hj]
      exact horders p hmem

end

end MetaMathlibExt
