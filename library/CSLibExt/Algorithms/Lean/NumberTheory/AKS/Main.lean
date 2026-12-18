/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement

import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Main.Counting
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# The main AKS theorem

If `n ≥ 2` has a prime factor `p > r`, the order of `n` modulo `r`
exceeds `size n ^ 2`, and every AKS congruence with `1 ≤ a ≤ congBound n r` holds, then `n` is
a power of `p` (Agrawal, Kayal and Saxena, Lemmas 4.4 to 4.9).

## Proof

Write $L = \operatorname{size}(n)$, so $n < 2^L$, and $q = n / p$. Suppose $n$ is not a power
of $p$. Work in the cyclotomic field $F$ of order $r$ over $\mathbb{Z}/p\mathbb{Z}$ with a
primitive $r$-th root of unity $\zeta$. The exponents $q^i p^j$ are introspective for every
$X + a$ with $1 \le a \le$ `congBound n r` (`Main/Introspective.lean`). Let $T$ be the set of
their residues modulo $r$ and $t = |T|$, so $L^2 < \operatorname{ord}_r(n) \le t \le r$.

* With $d = \lfloor \sqrt{t L^2} \rfloor < t$, the products of distinct factors $X + a$,
  $1 \le a \le d$, take $2^d$ distinct values at $\zeta$ (Lemma 4.7).
* With $s = \lfloor \sqrt t \rfloor$, two of the $(s + 1)^2 > t$ exponents $q^i p^j$ with
  $i, j \le s$ are distinct and congruent modulo $r$, so there are at most $n^s$ such values
  (Lemma 4.8).

Since $n^s < 2^{L s} \le 2^d$, this is a contradiction. The bound $d \le \lfloor \sqrt{r L^2}
\rfloor <$ `congBound n r` is where the number of congruences enters.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, §4.
-/

public section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/-- **The AKS congruences force a prime power.** Let $n \ge 2$ and $r$ be natural numbers, where $n$
has $s$ binary digits, and let $p$ be a prime factor of $n$ with $r < p$. Suppose that the
multiplicative order of $n$ in $\mathbb{Z}/r\mathbb{Z}$ exceeds $s^2$, and that $(X + a)^n$ and
$X^n + a$ have the same remainder modulo $X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$ for every $a$
with $1 \le a \le \lfloor \sqrt{r s^2} \rfloor + 1$. Then $n$ is a power of $p$.

Source: derived here, adapting Lemmas 4.4 to 4.9 of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P* (pp. 786–789)][agrawal2004primes]: without their hypothesis that the order of $p$ modulo $r$
exceeds $1$, with $s$ in place of $\log_2 n$, with $\lfloor \sqrt{r s^2} \rfloor + 1$ congruences in
place of $\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$, and working in a cyclotomic field over
$\mathbb{Z}/p\mathbb{Z}$ in place of $\mathbb{F}_p[X]/(h(X))$. -/
theorem eq_prime_pow_of_congruences {n r p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n)
    (hrp : r < p) (hord : Nat.size n ^ 2 < orderOf (n : ZMod r))
    (hcong : ∀ a ∈ Finset.Icc 1 (congBound n r), CongHolds n r a) :
    ∃ k : ℕ, n = p ^ k := by
  classical
  have hpf : Fact p.Prime := ⟨hp⟩
  by_contra hnot
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h0 : orderOf (n : ZMod 0) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro k hk hk1
      have h1 : ((n ^ k : ℕ) : ZMod 0) = ((1 : ℕ) : ZMod 0) := by simpa using hk1
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_zero, Nat.mod_zero] at h1
      have h2 := Nat.pow_eq_one.mp h1
      omega
    omega
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  set L := Nat.size n with hL
  set q := n / p with hq
  have hqp : q * p = n := Nat.div_mul_cancel hpn
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hnot' : ¬ ∃ k, q * p = p ^ k := by
    rintro ⟨k, hk⟩
    exact hnot ⟨k, by rw [← hk, hqp]⟩
  -- The residues modulo `r` of the introspective exponents `q ^ i * p ^ j`.
  let good : ℕ → Prop := fun m => ∃ i j, m = q ^ i * p ^ j
  let T : Finset ℕ := (Finset.range r).filter fun u => ∃ i j, (q ^ i * p ^ j) % r = u
  have hT : ∀ u ∈ T, u < r ∧ ∃ m, good m ∧ m % r = u := by
    intro u hu
    simp only [T, Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hur, i, j, hij⟩ := hu
    exact ⟨hur, q ^ i * p ^ j, ⟨i, j, rfl⟩, hij⟩
  have hmemT : ∀ i j, (q ^ i * p ^ j) % r ∈ T := by
    intro i j
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hrpos, i, j, rfl⟩
  set t := T.card with ht
  have htr : t ≤ r := (Finset.card_filter_le _ _).trans (Finset.card_range r).le
  have hordt : orderOf (n : ZMod r) ≤ t := by
    have := Finset.card_le_card_of_injOn (s := Finset.range (orderOf (n : ZMod r))) (t := T)
      (fun i => n ^ i % r) (fun i _ => by
        simpa [← hqp, mul_pow] using hmemT i i) (by
        intro i hi j hj hij
        simp only [Finset.coe_range] at hi hj
        apply pow_injOn_Iio_orderOf hi hj
        have := (ZMod.natCast_eq_natCast_iff' (n ^ i) (n ^ j) r).mpr hij
        simpa using this)
    simpa using this
  have hLt : L ^ 2 < t := lt_of_lt_of_le hord hordt
  have htpos : 0 < t := by omega
  -- A field of characteristic `p` with a primitive `r`-th root of unity.
  have hrne : NeZero r := ⟨hr0⟩
  have hrp' : NeZero ((r : ZMod p)) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd hrpos hdvd) (by omega)⟩
  let K := CyclotomicField r (ZMod p)
  let ζ : K := IsCyclotomicExtension.zeta r (ZMod p) K
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r (ZMod p) K
  -- Every exponent `q ^ i * p ^ j` is introspective for the linear factors `X + a`.
  have hlin : ∀ a ∈ Finset.Icc 1 (congBound n r), ∀ m, good m →
      Introspective K r m (X + C (a : ZMod p)) := by
    rintro a ha m ⟨i, j, rfl⟩
    have hn' : Introspective K r n (X + C (a : ZMod p)) :=
      introspective_of_congHolds hpn (hcong a ha)
    have hq' : Introspective K r q (X + C (a : ZMod p)) := hn'.div_prime hpn
    exact (hq'.pow i).mul_exp ((introspective_prime r _).pow j)
  -- Lower bound: `2 ^ d` values, with `d = ⌊√(t L²)⌋`.
  set d := Nat.sqrt (t * L ^ 2) with hd
  have hdt : d < t := by
    rw [hd, Nat.sqrt_lt']
    nlinarith
  have hdp : d < p := by omega
  have hdl : d < congBound n r := by
    change d < Nat.sqrt (r * L ^ 2) + 1
    have : d ≤ Nat.sqrt (r * L ^ 2) := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ htr)
    omega
  let B : Finset (ZMod p) := (Finset.Icc 1 d).image fun a : ℕ => -(a : ZMod p)
  have hBcard : B.card = d := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha a' ha' h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha ha'
      have h' : (a : ZMod p) = a' := neg_injective h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h'
      exact h'
  have hB : ∀ b ∈ B, ∀ m, good m → Introspective K r m (X - C b) := by
    intro b hb m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [map_neg, sub_neg_eq_add]
    refine hlin a ?_ m hm
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  have hlower := card_image_aeval_prod_X_sub_C hζ good T hT B hB (by omega)
  -- Upper bound: at most `n ^ s` values, with `s = ⌊√t⌋`.
  set s := Nat.sqrt t with hs
  have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hts : t < (s + 1) ^ 2 := Nat.lt_succ_sqrt' t
  have hLs : L * s ≤ d := by
    rw [hd, Nat.le_sqrt']
    have := Nat.sqrt_le' t
    rw [mul_pow, mul_comm]
    exact Nat.mul_le_mul_right _ this
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, hmod⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (s + 1) ×ˢ Finset.range (s + 1)) (t := T)
      (f := fun x => (q ^ x.1 * p ^ x.2) % r)
      (by rw [Finset.card_product, Finset.card_range, ← pow_two]; exact hts)
      (fun x _ => hmemT x.1 x.2)
  simp only [Finset.mem_product, Finset.mem_range] at hij hij'
  have hne' : q ^ i * p ^ j ≠ q ^ i' * p ^ j' := by
    intro h
    obtain ⟨h1, h2⟩ := eq_of_pow_mul_pow_eq hp hqpos hnot' h
    exact hne (by rw [h1, h2])
  have hint : ∀ m, good m → ∀ S ∈ B.powerset, Introspective K r m (∏ b ∈ S, (X - C b)) := by
    intro m hm S hS
    exact introspective_prod S _ fun b hb => hB b (Finset.mem_powerset.mp hS hb) m hm
  have hupper := card_image_aeval_le_of_modEq hζ.pow_eq_one hne' hmod B.powerset
    (fun S => ∏ b ∈ S, (X - C b)) (hint _ ⟨i, j, rfl⟩) (hint _ ⟨i', j', rfl⟩)
  have hbound : ∀ a b, a ≤ s → b ≤ s → q ^ a * p ^ b ≤ n ^ s := by
    intro a b ha hb
    rw [← hqp, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hqpos ha) (Nat.pow_le_pow_right hp.pos hb)
  have hmax : max (q ^ i * p ^ j) (q ^ i' * p ^ j') ≤ n ^ s :=
    max_le (hbound i j (by omega) (by omega)) (hbound i' j' (by omega) (by omega))
  have hns : n ^ s < 2 ^ d := by
    calc n ^ s < (2 ^ L) ^ s := Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega)
      _ = 2 ^ (L * s) := (pow_mul 2 L s).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hLs
  rw [hBcard] at hlower
  omega

end Cslib.Algorithms.Lean.AKS
