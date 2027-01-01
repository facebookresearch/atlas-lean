/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoPrimeDCarmichael
public import Mathlib.Data.Nat.Squarefree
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
`cofactor_dvd`. The same module proves squarefreeness by choosing a trace congruent modulo $n$
to the product of its distinct prime factors and evaluating the recurrence modulo $p^2$.

## References

* [C. Ballot, *On Absolute Lucas Pseudoprimes* (Theorem 1, p. 3)][ballot2026absolute]
* [H. C. Williams, *On numbers analogous to the Carmichael numbers*
  (Theorem 4)][williams1977numbers]
-/

namespace MetaMathlibExt

@[expose] public section

open threeQR_isDCarmichael_iff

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
    := ⟨fun h => ⟨h.squarefree, fun _ hp => h.local_divisibility hp⟩,
      fun ⟨hsq, hdiv⟩ => isDCarmichael_of_korselt hD hodd hn hnp hDn hsq hdiv⟩

end

end MetaMathlibExt
