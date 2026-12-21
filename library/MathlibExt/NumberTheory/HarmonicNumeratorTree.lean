/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harmonic-number numerator trees for three and five

Removing the terms indexed by multiples of $p$ leaves a rational with denominator prime to
$p$. Thus a node with numerator divisible by $p$ must have a parent with the same property.
The small root branches at three and five terminate, as checked by exact rational arithmetic.

## References

* L. Carofiglio, L. De Filpo and A. Gambini, *p-adic valuation of harmonic sums and their
  connections with Wolstenholme primes*, §1, p. 1, [arXiv:2303.15010v1](https://arxiv.org/abs/2303.15010v1).
* P. Shiu, *The denominators of harmonic numbers*, §1, p. 1,
  [arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2).
-/

namespace MathlibExt.NumberTheory

private lemma strip_den {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ (harmonic n - harmonic (n/p)/p).den := by
  induction n with
  | zero => simpa using hp.not_dvd_one
  | succ n ih =>
    by_cases h : p ∣ n+1
    · have hq := Nat.succ_div_of_dvd h
      have hc : (n/p+1)*p = n+1 := by rw [← hq, Nat.div_mul_cancel h]
      have hd : ((n+1 : ℕ) : ℚ)⁻¹ = ((n/p+1 : ℕ) : ℚ)⁻¹ / p := by
        rw [← hc, Nat.cast_mul, mul_inv_rev]; ring
      rw [hq, harmonic_succ n, harmonic_succ (n/p), add_div, ← hd]
      simpa only [add_sub_add_right_eq_sub] using ih
    · rw [Nat.succ_div_of_not_dvd h, harmonic_succ, add_sub_right_comm]
      intro H
      rcases hp.dvd_mul.mp (H.trans (Rat.add_den_dvd _ _)) with H | H
      · exact ih H
      · rw [Rat.inv_natCast_den_of_pos (Nat.succ_pos _)] at H; exact h H

/-- **Harmonic numerator parent condition.** If a prime $p$ divides the reduced numerator of
$H_n$, it divides the numerator of $H_{\lfloor n/p\rfloor}$ as well. The root is $H_0=0$.

Source: P. Shiu, *The denominators of harmonic numbers*, §1, p. 1,
[arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2); the parent condition is derived here from that decomposition into multiples and nonmultiples of $p$. -/
public theorem harmonic_num_parent {p n : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ (harmonic n).num) :
    (p : ℤ) ∣ (harmonic (n/p)).num := by
  let x := harmonic n
  let y := harmonic (n/p)
  have hdx : ¬p ∣ x.den := fun H ↦ Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (Int.ofNat_dvd_left.mp h) H x.reduced
  have hD := strip_den hp n
  let w := x - (x-y/p)
  have hw : ¬p ∣ w.den := fun H ↦ (hp.dvd_mul.mp (H.trans (Rat.sub_den_dvd _ _))).elim hdx hD
  have he : (p:ℚ)*w = y := by
    dsimp [w]; rw [sub_sub_cancel]; field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
  have H := Rat.mul_num_den' (p : ℚ) w
  rw [he] at H
  simp only [Rat.den_natCast, Nat.cast_one, mul_one, Rat.num_natCast] at H
  have hd : (p:ℤ) ∣ y.num * w.den := ⟨w.num*y.den, by rw [H]; ring⟩
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_right
    (fun hh ↦ hw (by exact_mod_cast hh))

set_option maxRecDepth 10000 in
private lemma table3 : ∀ n : Fin 69, 0 < n.val → ((3 : ℤ) ∣ (harmonic n.val).num ↔
    n.val = 2 ∨ n.val = 7 ∨ n.val = 22) := by decide +kernel

set_option maxRecDepth 10000 in
private lemma table5 : ∀ n : Fin 125, 0 < n.val → ((5 : ℤ) ∣ (harmonic n.val).num ↔
    n.val = 4 ∨ n.val = 20 ∨ n.val = 24) := by decide +kernel

/-- **The harmonic numerator exceptions at three.** For $n>0$, three divides the reduced
numerator of $H_n$ exactly at $n=2,7,22$.

Source: L. Carofiglio, L. De Filpo and A. Gambini, *p-adic valuation of harmonic sums and
their connections with Wolstenholme primes*, §1, p. 1,
[arXiv:2303.15010v1](https://arxiv.org/abs/2303.15010v1). -/
public theorem three_dvd_harmonic_num_iff (n : ℕ) (hn : 0 < n) :
    (3 : ℤ) ∣ (harmonic n).num ↔ n = 2 ∨ n = 7 ∨ n = 22 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 69
    · exact table3 ⟨n,h⟩ hn
    · constructor
      · intro H
        have par := harmonic_num_parent (p := 3) (by decide) H
        have := (ih (n/3) (Nat.div_lt_self hn (by decide)) (by omega)).mp par
        omega
      · omega

/-- **The harmonic numerator exceptions at five.** For $n>0$, five divides the reduced
numerator of $H_n$ exactly at $n=4,20,24$.

Source: L. Carofiglio, L. De Filpo and A. Gambini, *p-adic valuation of harmonic sums and
their connections with Wolstenholme primes*, §1, p. 1,
[arXiv:2303.15010v1](https://arxiv.org/abs/2303.15010v1). -/
public theorem five_dvd_harmonic_num_iff (n : ℕ) (hn : 0 < n) :
    (5 : ℤ) ∣ (harmonic n).num ↔ n = 4 ∨ n = 20 ∨ n = 24 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 125
    · exact table5 ⟨n,h⟩ hn
    · constructor
      · intro H
        have par := harmonic_num_parent (p := 5) (by decide) H
        have := (ih (n/5) (Nat.div_lt_self hn (by decide)) (by omega)).mp par
        omega
      · omega

end MathlibExt.NumberTheory
