/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.Sieve
public import MathlibExt.NumberTheory.StarkHeegner.InertPrimes
import MathlibExt.NumberTheory.NumberField.RabinowitschPrimeValues

/-!
# Reduction to the least split prime

For a candidate prime $d$, a small divisor $q$ of a value of Rabinowitsch's polynomial gives a
square root of $-d$ modulo $q$. Thus the small-prime obstruction is sufficient as well as necessary.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField

private theorem prime_values_of_inert {d n : ℕ} (hn : 3 ≤ n) (he : d + 1 = 4 * n)
    (hr : d % 24 = 19) (hi : ∀ q : ℕ, q.Prime → 4 * q < d + 1 → kroneckerSym (-(d : ℤ)) q = -1)
    {k : ℕ} (hk : k ≤ n - 2) : (k ^ 2 + k + n).Prime := by
  let v := k ^ 2 + k + n
  let q := v.minFac
  by_contra hc
  have hq : q.Prime := Nat.minFac_prime (by dsimp [v]; omega)
  have hsq : q ^ 2 ≤ v := Nat.minFac_sq_le_self (by dsimp [v]; omega) hc
  have hlt : q < n := by
    have hk' : (k + 2) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    by_contra! h
    have hq' : n ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h 2
    dsimp only [v] at hsq
    nlinarith [Nat.mul_le_mul (show k + 2 ≤ n by omega) (show k + 2 ≤ n by omega),
      Nat.mul_le_mul (show k + 2 ≤ n by omega) (show n ≤ q from h)]
  have hqd : q ∣ v := Nat.minFac_dvd v
  have hodd : q ≠ 2 := by
    intro h
    have hpar : 2 ∣ k * (k + 1) := by exact_mod_cast Int.two_dvd_mul_add_one (k : ℤ)
    rw [mul_add, mul_one, ← sq] at hpar
    rw [h] at hqd
    dsimp only [v] at hqd
    omega
  have qPrime : Fact q.Prime := ⟨hq⟩
  have hnonsq : ¬IsSquare ((-(d : ℤ) : ℤ) : ZMod q) := by
    apply (legendreSym.eq_neg_one_iff q).mp
    simpa [kroneckerSym_prime _ _ hq, kroneckerAtPrime, hodd, hq] using hi q hq (by omega)
  apply hnonsq
  refine ⟨2 * (k : ZMod q) + 1, ?_⟩
  have hv := (ZMod.natCast_eq_zero_iff v q).mpr hqd
  have hd' := congrArg (fun m : ℕ ↦ (m : ZMod q)) he
  dsimp only [v] at hv
  push_cast at hd' hv ⊢
  linear_combination -hd' - 4 * hv

/-- **Reduction to a large prime with no small split prime.** Let $d>0$ be squarefree and $K$
be a quadratic field containing $\sqrt{-d}$. Then $h(K)=1$ precisely if either $d$ is one of
$1,2,3,7,11,19,43,67,163$, or $d\ge360000$ is prime, $d\equiv19\pmod{24}$, and every prime
$q<(d+1)/4$ has Kronecker symbol $\left(\frac{-d}{q}\right)=-1$.

Source: [J. Booher, *Modular curves and the class number one problem* (§1, Proposition 2 and
Theorems 4–5)][booher2014classone]. The finite cutoff is obtained by the sieve. -/
public theorem classNumber_one_iff_list_or_inert {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 0 < d) (hs : Squarefree d) (hdeg : Module.finrank ℚ K = 2) {x : K}
    (hx : x ^ 2 = -(d : K)) :
    classNumber K = 1 ↔ d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) ∨
      360000 ≤ d ∧ d.Prime ∧ d % 24 = 19 ∧
        ∀ q : ℕ, q.Prime → 4 * q < d + 1 → kroneckerSym (-(d : ℤ)) q = -1 := by
  constructor
  · intro hc
    by_cases hb : d < 360000
    · exact Or.inl ((classNumber_one_iff_below_sieve hd hs hb hdeg hx).mp hc)
    · obtain ⟨hp, hr, -⟩ := prime_and_residue (by omega) hs hdeg hx hc
      exact Or.inr ⟨by omega, hp, hr, fun _ hq hlt ↦ small_prime_inert (by omega) hs hdeg hx hc
        hq hlt⟩
  · rintro (hm | ⟨hb, hp, hr, hi⟩)
    · apply (classNumber_one_iff_of_le hd hs ?_ hdeg hx).mpr hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · have he : d + 1 = 4 * ((d + 1) / 4) := by omega
      exact (rabinowitsch_prime_values hdeg hp (by omega) he hx).mpr fun _ hk ↦
        prime_values_of_inert (by omega) he hr hi hk

end MetaMathlibExt.StarkHeegner
