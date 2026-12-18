/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.FieldTheory.Finite.Basic

/-!
# Field homomorphisms between fields of $p$-adic numbers

The only field homomorphism $\mathbb{Q}_p \to \mathbb{Q}_p$ is the identity, and there is no field
homomorphism $\mathbb{Q}_p \to \mathbb{Q}_q$ when $p \ne q$. In particular $\mathbb{Q}_p$ has no
automorphism other than the identity, and $\mathbb{Q}_p$ and $\mathbb{Q}_q$ are not isomorphic
fields for distinct primes $p$ and $q$.

* `PadicInt.exists_pow_eq_of_dvd_sub_one`: for $p \nmid n$, every $v \equiv 1 \pmod p$ in
  $\mathbb{Z}_p$ is an $n$-th power in $\mathbb{Z}_p$.
* `Padic.ringHom_eq_id` and `Padic.ringEquiv_eq_refl`: the field homomorphisms and the field
  automorphisms of $\mathbb{Q}_p$.
* `Padic.eq_of_ringHom` and `Padic.isEmpty_ringEquiv`: homomorphisms and isomorphisms between
  $\mathbb{Q}_p$ and $\mathbb{Q}_q$.

The proofs follow Conrad. A field homomorphism fixes $\mathbb{Q}$. A $p$-adic unit $u$ has
$u^{p-1} \equiv 1 \pmod p$, so $u^{p-1}$ is an $n$-th power for infinitely many $n$ (Hensel's
lemma), and so is its image; a nonzero element of $\mathbb{Q}_q$ that is an $n$-th power for
infinitely many $n$ has valuation $0$. Hence a field homomorphism $f \colon \mathbb{Q}_p \to
\mathbb{Q}_p$ preserves the norm, so it is continuous and agrees with the identity on the dense
subfield $\mathbb{Q}$. For $p \ne q$, the image of $q^{p-1}$ under a homomorphism
$\mathbb{Q}_p \to \mathbb{Q}_q$ would be a nonzero element of valuation $p - 1$ that is a
$q^k$-th power for every $k$. Conrad's proof of the norm step splits off the Teichmüller factor
of $u$ instead of raising $u$ to the power $p - 1$.

## References

* K. Conrad, *Hensel's lemma*, expository notes,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>: Example 2.8.
* K. Conrad, *Field automorphisms of $\mathbb{R}$ and $\mathbb{Q}_p$*, expository notes,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/autRandQp.pdf>: Theorem 4.1,
  Corollary 4.2, Theorem 6.1 and Corollary 6.2.
-/

set_option autoImplicit false

@[expose] public section

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial in
/-- **Principal units are $n$-th powers.** Let $p$ be a prime and let $n$ be a natural number not
divisible by $p$.
Every $v \in \mathbb{Z}_p$ with $v \equiv 1 \pmod p$ is an $n$-th power in $\mathbb{Z}_p$.

Source: K. Conrad, *Hensel's lemma*, Example 2.8. -/
theorem exists_pow_eq_of_dvd_sub_one {v : ℤ_[p]} (hv : (p : ℤ_[p]) ∣ v - 1) {n : ℕ}
    (hn : ¬p ∣ n) : ∃ w : ℤ_[p], w ^ n = v := by
  have hder : ‖aeval (1 : ℤ_[p]) (derivative (X ^ n - C v))‖ = 1 := by
    have h : aeval (1 : ℤ_[p]) (derivative (X ^ n - C v)) = (n : ℤ_[p]) := by
      simp [derivative_X_pow]
    rw [h, norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hn
  have hnorm : ‖aeval (1 : ℤ_[p]) (X ^ n - C v)‖ <
      ‖aeval (1 : ℤ_[p]) (derivative (X ^ n - C v))‖ ^ 2 := by
    rw [hder, one_pow]
    have h : aeval (1 : ℤ_[p]) (X ^ n - C v) = -(v - 1) := by simp
    rw [h, norm_neg, norm_lt_one_iff_dvd]
    exact hv
  obtain ⟨w, hw, -⟩ := hensels_lemma hnorm
  exact ⟨w, by simpa [sub_eq_zero] using hw⟩

-- A unit of `ℤ_[p]` raised to the power `p - 1` is congruent to `1` modulo `p`.
theorem dvd_pow_sub_one_sub_one {z : ℤ_[p]} (hz : ‖z‖ = 1) :
    (p : ℤ_[p]) ∣ z ^ (p - 1) - 1 := by
  have hz0 : toZMod z ≠ 0 := by
    intro h0
    have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← ker_toZMod, RingHom.mem_ker]; exact h0
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits] at hmem
    exact hmem.ne hz
  rw [← norm_lt_one_iff_dvd, ← mem_nonunits, ← IsLocalRing.mem_maximalIdeal,
    ← ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one,
    ZMod.pow_card_sub_one_eq_one hz0, sub_self]

end PadicInt

namespace Padic

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

-- A nonzero element of `ℚ_[p]` that is an `m ^ k`-th power for every `k`, with `2 ≤ m`, has
-- valuation `0`.
theorem valuation_eq_zero_of_forall_exists_pow_eq {m : ℕ} (hm : 2 ≤ m) {x : ℚ_[p]}
    (h : ∀ k : ℕ, ∃ y : ℚ_[p], y ^ (m ^ k) = x) : x.valuation = 0 := by
  obtain ⟨y, hy⟩ := h x.valuation.natAbs
  have hxy := congrArg valuation hy
  rw [valuation_pow] at hxy
  have hdvd : ((m ^ x.valuation.natAbs : ℕ) : ℤ) ∣ x.valuation := ⟨y.valuation, hxy.symm⟩
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd ?_
  rw [Int.natAbs_natCast]
  exact Nat.lt_pow_self (by omega)

-- A field homomorphism `ℚ_[p] → ℚ_[p]` sends elements of norm `1` to elements of norm `1`.
theorem norm_map_eq_one_of_norm_eq_one (f : ℚ_[p] →+* ℚ_[p]) {x : ℚ_[p]} (hx : ‖x‖ = 1) :
    ‖f x‖ = 1 := by
  let z : ℤ_[p] := ⟨x, hx.le⟩
  have hv := PadicInt.dvd_pow_sub_one_sub_one (z := z) hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hfx0 : f x ≠ 0 := (map_ne_zero f).2 hx0
  have hval : (f x ^ (p - 1)).valuation = 0 := by
    refine valuation_eq_zero_of_forall_exists_pow_eq (m := p + 1) (by have := hp.out.two_le; omega)
      fun k => ?_
    have hndvd : ¬p ∣ (p + 1) ^ k := fun h => by
      have h1 : p ∣ p + 1 := hp.out.dvd_of_dvd_pow h
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h1
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    obtain ⟨w, hw⟩ := PadicInt.exists_pow_eq_of_dvd_sub_one hv hndvd
    refine ⟨f w, ?_⟩
    rw [← map_pow, ← map_pow]
    congr 1
    exact congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hw
  rw [valuation_pow] at hval
  have hp1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by
    have := hp.out.two_le; omega
  have hv0 : (f x).valuation = 0 := (mul_eq_zero.1 hval).resolve_left hp1
  rw [norm_eq_zpow_neg_valuation hfx0, hv0, neg_zero, zpow_zero]

-- A field homomorphism `ℚ_[p] → ℚ_[p]` preserves the norm.
theorem norm_map_eq_norm (f : ℚ_[p] →+* ℚ_[p]) (x : ℚ_[p]) : ‖f x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set k := x.valuation
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu : ‖x * (p : ℚ_[p]) ^ (-k)‖ = 1 := by
    rw [norm_mul, norm_zpow, norm_p, norm_eq_zpow_neg_valuation hx, inv_zpow', neg_neg,
      ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero), neg_add_cancel, zpow_zero]
  have hxu : x = x * (p : ℚ_[p]) ^ (-k) * (p : ℚ_[p]) ^ k := by
    rw [mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
  rw [hxu, map_mul, map_zpow₀, map_natCast, norm_mul, norm_mul,
    norm_map_eq_one_of_norm_eq_one f hu, hu]

/-- **Field endomorphisms of $\mathbb{Q}_p$.** Let $p$ be a prime. Every ring homomorphism
$f \colon \mathbb{Q}_p \to \mathbb{Q}_p$ is the identity.

Source: K. Conrad, *Field automorphisms of $\mathbb{R}$ and $\mathbb{Q}_p$*, Corollary 4.2. -/
theorem ringHom_eq_id (f : ℚ_[p] →+* ℚ_[p]) : f = RingHom.id ℚ_[p] := by
  have hcont : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun x => by rw [norm_map_eq_norm, one_mul]
  have hfun : (f : ℚ_[p] → ℚ_[p]) = id :=
    (denseRange_ratCast (p := p)).equalizer hcont continuous_id (funext fun r => by simp)
  ext x
  exact congrFun hfun x

/-- **Field automorphisms of $\mathbb{Q}_p$.** Let $p$ be a prime. Every ring automorphism of
$\mathbb{Q}_p$ is the identity.

Source: K. Conrad, *Field automorphisms of $\mathbb{R}$ and $\mathbb{Q}_p$*, Theorem 4.1. -/
theorem ringEquiv_eq_refl (e : ℚ_[p] ≃+* ℚ_[p]) : e = RingEquiv.refl ℚ_[p] := by
  ext x
  exact congrArg (fun g : ℚ_[p] →+* ℚ_[p] => g x) (ringHom_eq_id e.toRingHom)

/-- **No homomorphisms between $p$-adic fields of different primes.** If there is a ring
homomorphism $\mathbb{Q}_p \to \mathbb{Q}_q$ for primes $p$ and $q$, then $p = q$.

Source: K. Conrad, *Field automorphisms of $\mathbb{R}$ and $\mathbb{Q}_p$*, Theorem 6.1 (the
case $K = \mathbb{Q}_p$, $L = \mathbb{Q}_q$, conclusion $p = q$). -/
theorem eq_of_ringHom (f : ℚ_[p] →+* ℚ_[q]) : p = q := by
  by_contra hpq
  have hnd : ¬p ∣ q := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 h)
  have hz : ‖(q : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd)
  have hv := PadicInt.dvd_pow_sub_one_sub_one (p := p) hz
  have hval : ((q : ℚ_[q]) ^ (p - 1)).valuation = 0 := by
    refine valuation_eq_zero_of_forall_exists_pow_eq hq.out.two_le fun k => ?_
    have hndvd : ¬p ∣ q ^ k := fun h => hnd (hp.out.dvd_of_dvd_pow h)
    obtain ⟨w, hw⟩ := PadicInt.exists_pow_eq_of_dvd_sub_one hv hndvd
    refine ⟨f w, ?_⟩
    have hw' : ((w : ℚ_[p])) ^ q ^ k = (q : ℚ_[p]) ^ (p - 1) := by
      exact_mod_cast congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hw
    rw [← map_pow, hw', map_pow, map_natCast]
  rw [valuation_pow, valuation_p, mul_one] at hval
  have := hp.out.two_le
  omega

/-- **$p$-adic fields of different primes are not isomorphic.** For distinct primes $p$ and $q$
there is no ring isomorphism $\mathbb{Q}_p \to \mathbb{Q}_q$.

Source: K. Conrad, *Field automorphisms of $\mathbb{R}$ and $\mathbb{Q}_p$*, Corollary 6.2
(the case of $\mathbb{Q}_p$ and $\mathbb{Q}_q$). -/
theorem isEmpty_ringEquiv (hpq : p ≠ q) : IsEmpty (ℚ_[p] ≃+* ℚ_[q]) :=
  ⟨fun e => hpq (eq_of_ringHom e.toRingHom)⟩

end Padic
