/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Data.Nat.Factorization.Basic

/-!
# A fixed divisor from a finite cover

## References

* K. Conrad, *The Chinese remainder theorem*, §4, Theorem 4.14 and Remark 4.15.
-/

namespace Polynomial

private theorem exists_fixed_divisor_of_finite_cover_of_ne_zero {ι : Type*} [Finite ι]
    (d : ι → ℕ) (hd : ∀ i, d i ≠ 0) (f : ℤ[X]) (x₀ : ℤ) (hx₀ : f.eval x₀ ≠ 0)
    (h : ∀ x : ℤ, ∃ i, (d i : ℤ) ∣ f.eval x) : ∃ i, ∀ x : ℤ, (d i : ℤ) ∣ f.eval x := by
  classical
  let := Fintype.ofFinite ι
  let m := ∏ i, d i
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hdvd (i : ι) : d i ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  let q (p : m.primeFactors) := (p : ℕ) ^ m.factorization p
  have hq : Pairwise fun i j => (q i).Coprime (q j) := by
    intro i j hij
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors i.2)
      (Nat.prime_of_mem_primeFactors j.2) (fun he => hij (Subtype.ext he))
  -- For each prime choose an input of least valuation among the nonzero outputs.
  have hex (p : m.primeFactors) : ∃ k, ∃ x : ℤ,
      f.eval x ≠ 0 ∧ (f.eval x).natAbs.factorization p = k := ⟨_, x₀, hx₀, rfl⟩
  choose a ha₀ ha using fun p => Nat.find_spec (hex p)
  -- A single input realises all the chosen congruences at the required prime powers.
  let e := ZMod.prodEquivPi q hq
  let y := e.symm (fun p => (a p : ZMod (q p)))
  let z : ℤ := ZMod.cast y
  have hcoord (p : m.primeFactors) : (z : ZMod (q p)) = (a p : ZMod (q p)) := by
    have he := congrArg (fun v => e v p) (ZMod.intCast_zmod_cast y)
    simpa only [map_intCast, Pi.intCast_apply, y, RingEquiv.apply_symm_apply] using he
  have red (n : ℕ) (b : ℤ) : f.aeval (b : ZMod n) = ((f.eval b : ℤ) : ZMod n) :=
    eval₂_at_apply (p := f) (Int.castRingHom (ZMod n)) b
  obtain ⟨i, hi⟩ := h z
  refine ⟨i, fun x => ?_⟩
  by_cases hx : f.eval x = 0
  · simp [hx]
  have hx' : (f.eval x).natAbs ≠ 0 := by simpa using hx
  apply Int.natCast_dvd.mpr
  apply (Nat.factorization_le_iff_dvd (hd i) hx').mp
  intro p
  by_cases hp : (d i).factorization p = 0
  · simp [hp]
  have hpd : p ∈ (d i).primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  let p' : m.primeFactors := ⟨p, Nat.primeFactors_mono (hdvd i) hm hpd⟩
  have hpow : p ^ (d i).factorization p ∣ q p' :=
    Nat.pow_dvd_pow _ ((Nat.factorization_le_iff_dvd (hd i) hm).mpr (hdvd i) p)
  have hz : ((p ^ (d i).factorization p : ℕ) : ℤ) ∣ f.eval z :=
    (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (d i) p)).trans hi
  have halign : f.eval z ≡ f.eval (a p') [ZMOD (q p' : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [red] using congrArg (fun v : ZMod (q p') => f.aeval v) (hcoord p')
  have hdva := ((halign.of_dvd (Int.natCast_dvd_natCast.mpr hpow)).dvd_iff).mp hz
  have hprime := Nat.prime_of_mem_primeFactors hpd
  have hle : (d i).factorization p ≤ (f.eval (a p')).natAbs.factorization p :=
    (hprime.pow_dvd_iff_le_factorization (by simpa using ha₀ p')).mp (Int.natCast_dvd.mp hdva)
  have hmin := Nat.find_min' (hex p') (show ∃ b : ℤ,
    f.eval b ≠ 0 ∧ (f.eval b).natAbs.factorization p' = (f.eval x).natAbs.factorization p from
      ⟨x, hx, rfl⟩)
  rw [← ha p'] at hmin
  exact hle.trans hmin

/-- **Fixed divisor from a finite cover by arbitrary moduli.** If every integer value of
`f : ℤ[X]` is divisible by some modulus in a finite family of natural numbers, one modulus
in that family divides every value. The moduli need not be positive or pairwise coprime:
zero divides only zero. -/
public theorem exists_fixed_divisor_of_finite_cover {ι : Type*} [Finite ι] (d : ι → ℕ)
    (f : ℤ[X]) (h : ∀ x : ℤ, ∃ i, (d i : ℤ) ∣ f.eval x) : ∃ i, ∀ x : ℤ, (d i : ℤ) ∣ f.eval x := by
  classical
  by_cases hf : ∀ x : ℤ, f.eval x = 0
  · obtain ⟨i, _⟩ := h 0
    exact ⟨i, fun x => hf x ▸ dvd_zero _⟩
  push Not at hf
  obtain ⟨x₀, hx₀⟩ := hf
  have hne {i : ι} {x : ℤ} (hn : f.eval x ≠ 0) (hdv : (d i : ℤ) ∣ f.eval x) : d i ≠ 0 := by
    intro he
    exact hn (by simpa [he] using hdv)
  obtain ⟨i₀, hi₀⟩ := h x₀
  have hpos (x : ℤ) : ∃ i : {i // d i ≠ 0}, (d i : ℤ) ∣ f.eval x := by
    by_cases hx : f.eval x = 0
    · exact ⟨⟨i₀, hne hx₀ hi₀⟩, hx ▸ dvd_zero _⟩
    · obtain ⟨i, hi⟩ := h x
      exact ⟨⟨i, hne hx hi⟩, hi⟩
  obtain ⟨i, hi⟩ := exists_fixed_divisor_of_finite_cover_of_ne_zero
    (fun i : {i // d i ≠ 0} => d i) (fun i => i.property) f x₀ hx₀ hpos
  exact ⟨i.val, hi⟩

/-- **Fixed-divisor alternative.** Given finitely many pairwise coprime positive moduli, if
every integer value of $f\in\mathbb Z[X]$ is divisible by at least one of the moduli, then
one fixed modulus divides every integer value of $f$.

The nonzero and coprimality hypotheses record the cited formulation; the more general
`exists_fixed_divisor_of_finite_cover` does not require them.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf), §4, Theorem 4.14 and Remark 4.15, p. 8. -/
public theorem exists_fixed_divisor_of_cover {ι : Type*} [Finite ι] (d : ι → ℕ)
    (_hd : ∀ i, d i ≠ 0) (_hc : Pairwise fun i j => (d i).Coprime (d j)) (f : ℤ[X])
    (h : ∀ x : ℤ, ∃ i, (d i : ℤ) ∣ f.eval x) : ∃ i, ∀ x : ℤ, (d i : ℤ) ∣ f.eval x :=
  exists_fixed_divisor_of_finite_cover d f h

end Polynomial
