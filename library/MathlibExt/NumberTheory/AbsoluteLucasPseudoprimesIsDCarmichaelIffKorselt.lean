/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoPrimeDCarmichael
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Williams' Korselt criterion for $D$-Carmichael numbers

Fix an integer $D$ congruent to $0$ or $1$ modulo $4$. An odd composite $n$ coprime to $D$ is a
$D$-Carmichael number exactly when it is squarefree and $p - \left(\frac{D}{p}\right)$ divides
$n - \left(\frac{D}{n}\right)$ for every prime $p \mid n$.

The divisibility at each prime comes from the two-prime module. Modulo $p$, the quotient of the
characteristic roots of every Lucas sequence of discriminant $D$ with $p \nmid Q$ has order
dividing $p - \left(\frac{D}{p}\right)$, which gives `dvd_lucas_of_local_order_dvd`; for a
suitable such sequence the order is exactly $p - \left(\frac{D}{p}\right)$, which gives
`cofactor_dvd`. Squarefreeness uses a first-order perturbation of the Lucas sequence modulo
$p^2$: moving the trace by $2pt$ with the discriminant fixed changes $U_{N+1}$ by $pt(N+1)U_N$
modulo $p^2$, and Cassini's identity forbids two consecutive terms divisible by $p$.

## References

* [C. Ballot, *On Absolute Lucas Pseudoprimes* (Theorem 1, p. 3)][ballot2026absolute]
* [H. C. Williams, *On numbers analogous to the Carmichael numbers*
  (Theorem 4)][williams1977numbers]
-/

namespace MetaMathlibExt

@[expose] public section

open isDCarmichael_mul_iff threeQR_isDCarmichael_iff

-- First-order perturbation of a Lucas sequence with the discriminant fixed: if
-- `P₁ = P₀ + 2 p t` and `Q₁ = Q₀ + p t P₀ + p² t²`, then
-- `U_{N+1}(P₁, Q₁) ≡ U_{N+1}(P₀, Q₀) + p t (N + 1) U_N(P₀, Q₀) (mod p²)`.
theorem lucasU_perturb_dvd (s₀ s₁ : LucasSequenceParams) (p t : ℤ)
    (hP : s₁.p = s₀.p + 2 * p * t) (hQ : s₁.q = s₀.q + p * t * s₀.p + p ^ 2 * t ^ 2)
    (N : ℕ) :
    p ^ 2 ∣ lucasU s₁ (N + 1) - lucasU s₀ (N + 1) - p * t * (N + 1) * lucasU s₀ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih with
    | 0, _ => simp [lucasU]
    | 1, _ =>
      refine ⟨0, ?_⟩
      simp only [lucasU, hP]
      push_cast
      ring
    | N + 2, ih =>
      obtain ⟨a, ha⟩ := ih (N + 1) (by omega)
      obtain ⟨b, hb⟩ := ih N (by omega)
      set k : ℕ := N + 1 with hk
      refine ⟨s₀.p * a + 2 * t ^ 2 * (k + 1) * lucasU s₀ k + 2 * p * t * a - s₀.q * b -
        t ^ 2 * s₀.p * k * lucasU s₀ N - t * s₀.p * p * b - t ^ 2 * lucasU s₀ k -
        p * t ^ 3 * k * lucasU s₀ N - p ^ 2 * t ^ 2 * b, ?_⟩
      have e3 : N + 2 + 1 = k + 2 := by omega
      have e2 : N + 1 + 1 = k + 1 := by omega
      rw [e2] at ha
      rw [e3, show lucasU s₁ (k + 2) = s₁.p * lucasU s₁ (k + 1) - s₁.q * lucasU s₁ k from rfl,
        show lucasU s₀ (k + 2) = s₀.p * lucasU s₀ (k + 1) - s₀.q * lucasU s₀ k from rfl, hP, hQ]
      have r₀ : lucasU s₀ (k + 1) = s₀.p * lucasU s₀ k - s₀.q * lucasU s₀ N := by
        rw [hk]; rfl
      push_cast [hk] at ha hb ⊢
      linear_combination (s₀.p + 2 * p * t) * ha - (s₀.q + p * t * s₀.p + p ^ 2 * t ^ 2) * hb -
        p * t * (N + 1) * r₀

-- If `k` divides the trace `P` and `P² - 4Q = D` with `D` coprime to `k`, then `Q` is coprime
-- to `k`.
private lemma isCoprime_q_of_dvd {D P Q k : ℤ} (hdisc : P ^ 2 - 4 * Q = D) (hDk : IsCoprime D k)
    (hk : k ∣ P) : IsCoprime Q k := by
  obtain ⟨c, rfl⟩ := hk
  have h : IsCoprime (-(4 * Q) + k * (k * c ^ 2)) k := by
    convert hDk using 1
    linear_combination hdisc
  exact h.of_add_mul_left_left.of_isCoprime_of_dvd_left (dvd_neg.mpr (dvd_mul_left Q 4))

-- Squarefreeness and the divisibility at every prime give a `D`-Carmichael number.
private theorem isDCarmichael_of_korselt {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {n : ℕ}
    (hodd : Odd n) (hn : 1 < n) (hnp : ¬ n.Prime) (hDn : IsCoprime D n) (hsq : Squarefree n)
    (hdiv : ∀ p ∈ n.primeFactors, ((p : ℤ) - jacobiSym D p) ∣ ((n : ℤ) - jacobiSym D n)) :
    IsDCarmichael D n := by
  refine ⟨hD, hodd, hn, hnp, hDn, fun s _ hd hQ => ?_⟩
  have hsn := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hDn)
  have key : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ lucasU s ((n : ℤ) - jacobiSym D n).toNat := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    have hp₂ : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have hDp : IsCoprime D p := hDn.of_isCoprime_of_dvd_right hpn
    have hQp : IsCoprime s.q p := hQ.of_isCoprime_of_dvd_right hpn
    have hsp := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hDp)
    apply dvd_lucas_of_local_order_dvd hpp hp₂ hDp s hd hQp
    have h1 : (0 : ℤ) ≤ (p : ℤ) - jacobiSym D p := by
      have := hpp.two_le; rcases hsp with h | h <;> rw [h] <;> omega
    have h2 : (0 : ℤ) ≤ (n : ℤ) - jacobiSym D n := by
      rcases hsn with h | h <;> rw [h] <;> omega
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    exact hdiv p hp
  have hprod := Finset.prod_dvd_of_coprime (z := lucasU s ((n : ℤ) - jacobiSym D n).toNat)
    (s := fun p : ℕ => (p : ℤ)) (t := n.primeFactors) ?_ key
  · rwa [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq] at hprod
  · intro p hp q hq hpq
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq)

-- A `D`-Carmichael number is squarefree: two admissible traces `2pt` apart would make two
-- consecutive terms of a Lucas sequence divisible by `p`.
private theorem squarefree_of_isDCarmichael {D : ℤ} {n : ℕ} (h : IsDCarmichael D n) :
    Squarefree n := by
  obtain ⟨hD, hodd, hn1, -, hDn, hall⟩ := h
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨k, hk⟩
  have hn0 : n ≠ 0 := by omega
  have hpn : p ∣ n := ⟨p * k, by rw [hk]; ring⟩
  have hpnZ : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpn)
  have hDp : IsCoprime D p := hDn.of_isCoprime_of_dvd_right hpnZ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- the index `N = n - ε`
  have hε := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hDn)
  set N := ((n : ℤ) - jacobiSym D n).toNat with hNdef
  have hN : (N : ℤ) = n - jacobiSym D n :=
    Int.toNat_of_nonneg (by rcases hε with h | h <;> rw [h] <;> omega)
  have hN1 : 1 ≤ N := by have := hp.two_le; omega
  have hpN : ¬ (p : ℤ) ∣ (N : ℤ) := by
    rw [hN]
    intro hd
    have h1 : (p : ℤ) ∣ jacobiSym D n := by
      have := dvd_sub hpnZ hd; simpa using this
    rcases hε with h | h <;> rw [h] at h1
    · exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
    · exact hp.one_lt.ne' (by
        have := Int.eq_one_of_dvd_one (by positivity) ((dvd_neg).mp h1); exact_mod_cast this)
  -- the progression and the base trace `P₀ ≡ 0 (mod n)`
  obtain ⟨B, hB⟩ := trace_progression hD
  have h2 : IsCoprime (2 : ℤ) n := Int.isCoprime_two_left.mpr (by exact_mod_cast hodd)
  have h4 : IsCoprime (4 : ℤ) n := by
    have := h2.mul_left h2; norm_num at this; exact this
  obtain ⟨u, v, huv⟩ := h4.mul_left hDn
  set t₀ := -u * B with ht₀
  have hP₀ : B + 4 * D * t₀ = n * (v * B) := by rw [ht₀]; linear_combination -B * huv
  -- the `p`-free part `m` of `n`
  set m := n / p ^ n.factorization p with hmdef
  have hpm : Nat.Coprime p m := Nat.coprime_ordCompl hp hn0
  have hnm : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  set t : ℤ := 2 * D * m with htdef
  obtain ⟨Q₀, hd₀, hc₀⟩ := hB t₀
  obtain ⟨Q₁, hd₁, hc₁⟩ := hB (t₀ + p * m)
  have hP₁ : B + 4 * D * (t₀ + p * m) = (B + 4 * D * t₀) + 2 * p * t := by rw [htdef]; ring
  have hQ₁ : Q₁ = Q₀ + p * t * (B + 4 * D * t₀) + p ^ 2 * t ^ 2 := by
    have h4' : (4 : ℤ) * Q₁ = 4 * (Q₀ + p * t * (B + 4 * D * t₀) + p ^ 2 * t ^ 2) := by
      rw [hP₁] at hd₁; linear_combination hd₀ - hd₁
    exact mul_left_cancel₀ (by norm_num) h4'
  -- coprimality of the two `Q`s with `n`
  have hnP₀ : (n : ℤ) ∣ B + 4 * D * t₀ := ⟨v * B, hP₀⟩
  have hcQ₀ : IsCoprime Q₀ n := isCoprime_q_of_dvd hd₀ hDn hnP₀
  have hcQ₁ : IsCoprime Q₁ n := by
    rw [← hnm]
    push_cast
    apply IsCoprime.mul_right
    · apply IsCoprime.pow_right
      apply isCoprime_q_of_dvd hd₁ hDp
      rw [hP₁]
      exact dvd_add (hpnZ.trans hnP₀) ⟨2 * t, by ring⟩
    · have hmn : (m : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.ordCompl_dvd n p
      apply isCoprime_q_of_dvd hd₁ (hDn.of_isCoprime_of_dvd_right hmn)
      rw [hP₁, htdef]
      exact dvd_add (hmn.trans hnP₀) ⟨4 * D * p, by ring⟩
  have hne {Q : ℤ} (hQ : IsCoprime Q n) : Q ≠ 0 := by
    rintro rfl
    have := (isCoprime_zero_left.mp hQ)
    rw [Int.isUnit_iff] at this
    omega
  let s₀ : LucasSequenceParams := ⟨B + 4 * D * t₀, Q₀, hne hcQ₀⟩
  let s₁ : LucasSequenceParams := ⟨B + 4 * D * (t₀ + p * m), Q₁, hne hcQ₁⟩
  have h₀ := hall s₀ (by obtain ⟨a, b, hab⟩ := hc₀; exact ⟨a, b, hab⟩) hd₀ hcQ₀
  have h₁ := hall s₁ (by obtain ⟨a, b, hab⟩ := hc₁; exact ⟨a, b, hab⟩) hd₁ hcQ₁
  have hp2n : (p : ℤ) ^ 2 ∣ n := ⟨k, by rw [hk]; push_cast; ring⟩
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hper := lucasU_perturb_dvd s₀ s₁ p t hP₁ hQ₁ N'
  rw [← hN'] at hper
  have hdvd : (p : ℤ) ^ 2 ∣ p * (t * (N' + 1) * lucasU s₀ N') := by
    have := dvd_sub (dvd_sub (hp2n.trans h₁) (hp2n.trans h₀)) hper
    convert this using 1; ring
  rw [pow_two] at hdvd
  have hdvd' := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdvd
  have hpt : ¬ (p : ℤ) ∣ t := by
    rw [htdef]
    intro hd
    rcases hpZ.dvd_or_dvd hd with hd | hd
    · rcases hpZ.dvd_or_dvd hd with hd | hd
      · exact hp2 (by
          have := Int.le_of_dvd (by norm_num) hd
          have := hp.two_le
          omega)
      · exact hpZ.not_isUnit (hDp.isUnit_of_dvd' hd (dvd_refl _))
    · exact (Nat.Prime.coprime_iff_not_dvd hp).mp hpm (by exact_mod_cast hd)
  have hpN' : ¬ (p : ℤ) ∣ (N' + 1 : ℤ) := by
    have := hpN; rw [hN'] at this; push_cast at this; exact this
  have hU : (p : ℤ) ∣ lucasU s₀ N' := by
    rcases hpZ.dvd_or_dvd hdvd' with hd | hd
    · rcases hpZ.dvd_or_dvd hd with hd | hd
      · exact absurd hd hpt
      · exact absurd hd hpN'
    · exact hd
  have hU1 : (p : ℤ) ∣ lucasU s₀ (N' + 1) := by
    rw [← hN']; exact hpnZ.trans h₀
  -- Cassini: two consecutive terms divisible by `p` force `p ∣ Q₀`
  have hQ : (p : ℤ) ∣ Q₀ := by
    rcases N' with _ | j
    · rw [show lucasU s₀ (0 + 1) = 1 from rfl] at hU1
      exact absurd (Int.eq_one_of_dvd_one (by positivity) hU1) (by exact_mod_cast hp.one_lt.ne')
    · have hc := lucasU_cassini s₀ j
      have : (p : ℤ) ∣ s₀.q ^ j := by
        rw [← hc]
        exact dvd_sub (dvd_pow hU (by norm_num)) (dvd_mul_of_dvd_right hU1 _)
      exact hpZ.dvd_of_dvd_pow this
  exact hpZ.not_isUnit (hcQ₀.isUnit_of_dvd' hQ hpnZ)

-- A `D`-Carmichael number is squarefree and satisfies the divisibility at every prime.
private theorem korselt_of_isDCarmichael {D : ℤ} {n : ℕ} (h : IsDCarmichael D n) :
    Squarefree n ∧ ∀ p ∈ n.primeFactors, ((p : ℤ) - jacobiSym D p) ∣ ((n : ℤ) - jacobiSym D n) := by
  have hsq := squarefree_of_isDCarmichael h
  refine ⟨hsq, fun p hp => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hp
  have hmp : m.Coprime p := by
    rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
    rintro ⟨k, rfl⟩
    have := hsq p ⟨k, by rw [hm]; ring⟩
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp this)
  have hc : IsDCarmichael D (m * p) := by rwa [mul_comm, ← hm]
  have hd := cofactor_dvd hpp hmp hc
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    have := h.2.2.1
    omega
  have hj : jacobiSym D n = jacobiSym D m * jacobiSym D p := by
    rw [hm, mul_comm]; exact jacobiSym.mul_right' D hm0 hpp.ne_zero
  rw [hj, hm]
  push_cast
  have : (p : ℤ) * m - jacobiSym D m * jacobiSym D p =
      m * ((p : ℤ) - jacobiSym D p) + jacobiSym D p * ((m : ℤ) - jacobiSym D m) := by ring
  rw [this]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)

/-- **Williams' Korselt criterion for $D$-Carmichael numbers.** Let $D$ be an integer with
$D \equiv 0$ or $1 \pmod 4$, and let $n > 1$ be an odd composite natural number coprime to $D$.
Then $n$ is a $D$-Carmichael number if and only if $n$ is squarefree and
$p - \left(\frac{D}{p}\right)$ divides $n - \left(\frac{D}{n}\right)$ for every prime $p \mid n$,
where $\left(\frac{D}{m}\right)$ is the Jacobi symbol.

Primes and $1$ satisfy the condition on the right but are not $D$-Carmichael, which is why $n$ is
assumed composite; it is assumed coprime to $D$ as in the definition.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 1 (`integers-2026-A102-thm-1`). -/
public theorem isDCarmichael_iff_korselt {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {n : ℕ}
    (hodd : Odd n) (hn : 1 < n) (hnp : ¬ n.Prime) (hDn : IsCoprime D n) :
    IsDCarmichael D n ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, ((p : ℤ) - jacobiSym D p) ∣ ((n : ℤ) - jacobiSym D n)
    := ⟨korselt_of_isDCarmichael, fun ⟨hsq, hdiv⟩ =>
      isDCarmichael_of_korselt hD hodd hn hnp hDn hsq hdiv⟩

end

end MetaMathlibExt
