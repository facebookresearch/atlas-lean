/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.ECDSA
public import Mathlib.Algebra.Field.ZMod

/-!
# Known low bits of an (EC)DSA nonce give a linear relation for the key

If the `l` least significant bits `k₀ = k mod 2 ^ l` of the nonce `k` of an (EC)DSA signature
are known, then `z = (k - k₀) / 2 ^ l` is an integer with `0 ≤ z < r / 2 ^ l` and
`z ≡ t a - u (mod r)` for the private key `a` and residues `t`, `u` computed from the signature,
the hash and `k₀`. This is the setup of the hidden number problem attack on (EC)DSA with
partially known nonces.

* `linear_relation_of_nonce_low_bits`: the relation from the signing equation
  `k s₂ ≡ h + a s₁ (mod r)`, for an odd prime `r`, `s₂ ≢ 0 (mod r)` and `k < r`.
* `known_nonce_low_bits_linear_relation`: the same relation in the setting of the source, with
  `1 ≤ k`, `s₁ ≢ 0 (mod r)` and `1 ≤ l`.
* `signAttempt_nonce_low_bits_linear_relation`: the ECDSA instance, for a signature that
  `signAttempt` returns.

## References

* [S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0
  (§22.3, pp. 489–490)][galbraith2018mathematics]
* [N. A. Howgrave-Graham and N. P. Smart, *Lattice Attacks on Digital Signature Schemes*,
  Designs, Codes and Cryptography 23(3) (2001), pp. 283–290][howgravegraham2001lattice]
  (not read; unverified)
* [P. Q. Nguyen and I. E. Shparlinski, *The Insecurity of the Digital Signature Algorithm with
  Partially Known Nonces*, Journal of Cryptology 15(3) (2002), pp. 151–176][nguyen2002insecurity]
  (not read; unverified)
* [P. Q. Nguyen and I. E. Shparlinski, *The Insecurity of the Elliptic Curve Digital Signature
  Algorithm with Partially Known Nonces*, Designs, Codes and Cryptography 30(2) (2003),
  pp. 201–217][nguyen2003insecurity] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.ECDSA

/-- **A linear relation for the key from the low bits of a nonce.** Let $r$ be an odd prime,
$a$ a residue modulo $r$, $s_1, s_2, h$ integers with $s_2 \not\equiv 0 \pmod r$, and $k$ a
natural number with $k < r$ and $k s_2 \equiv h + a s_1 \pmod r$. For every natural number $l$,
let $k_0 = k \bmod 2^l$ and let $z = (k - k_0)/2^l$, an integer division. Then $2^l$ divides
$k - k_0$, $0 \le z < r/2^l$, and $z \equiv t a - u \pmod r$ with
$t = 2^{-l} s_1 s_2^{-1}$ and $u = 2^{-l}(k_0 - s_2^{-1} h)$, the inverses taken modulo $r$.

Source: [S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0 (§22.3, p.
490)][galbraith2018mathematics], for the decomposition $k = k_0 + 2^l z$ with $0 \le z < r/2^l$ and
a relation $z \equiv t a - u \pmod r$ with known $t$ and $u$, in the setting of
`known_nonce_low_bits_linear_relation`; this general form, the explicit $t$ and $u$ and the proof
are derived here. Version 2.0 presents this setup (§22.3, p. 489) within an attack due to [N. A.
Howgrave-Graham and N. P. Smart, *Lattice Attacks on Digital Signature Schemes*, Designs, Codes and
Cryptography 23(3) (2001), pp. 283–290][howgravegraham2001lattice] (not read; unverified), whose
analysis was improved by [P. Q. Nguyen and I. E. Shparlinski, *The Insecurity of the Digital
Signature Algorithm with Partially Known Nonces*, Journal of Cryptology 15(3) (2002), pp.
151–176][nguyen2002insecurity] (not read; unverified) and [P. Q. Nguyen and I. E. Shparlinski, *The
Insecurity of the Elliptic Curve Digital Signature Algorithm with Partially Known Nonces*, Designs,
Codes and Cryptography 30(2) (2003), pp. 201–217][nguyen2003insecurity] (not read; unverified). -/
theorem linear_relation_of_nonce_low_bits {r : ℕ} (hr : r.Prime) (hodd : Odd r) (a : ZMod r)
    (s₁ s₂ h : ℤ) (hs₂ : (s₂ : ZMod r) ≠ 0) (k : ℕ) (hkr : k < r)
    (hsig : (k : ZMod r) * s₂ = h + a * s₁) (l k₀ : ℕ) (hk₀ : k₀ = k % 2 ^ l) (z : ℤ)
    (hz : z = ((k : ℤ) - k₀) / 2 ^ l) :
    (2 : ℤ) ^ l ∣ (k : ℤ) - k₀ ∧ 0 ≤ z ∧ (z : ℝ) < r / 2 ^ l ∧
      (z : ZMod r) = (2 ^ l)⁻¹ * s₁ * (s₂ : ZMod r)⁻¹ * a -
        (2 ^ l)⁻¹ * (k₀ - (s₂ : ZMod r)⁻¹ * h) := by
  have : Fact r.Prime := ⟨hr⟩
  have hdecomp : (k : ℤ) - k₀ = 2 ^ l * ((k / 2 ^ l : ℕ) : ℤ) := by
    subst hk₀
    have h : ((2 ^ l * (k / 2 ^ l) + k % 2 ^ l : ℕ) : ℤ) = k := by rw [Nat.div_add_mod]
    push_cast at h ⊢
    linarith
  have hzq : z = ((k / 2 ^ l : ℕ) : ℤ) := by
    rw [hz, hdecomp, Int.mul_ediv_cancel_left _ (by positivity)]
  refine ⟨⟨_, hdecomp⟩, by rw [hzq]; positivity, ?_, ?_⟩
  · rw [hzq, Int.cast_natCast, lt_div_iff₀ (by positivity)]
    have h1 : k / 2 ^ l * 2 ^ l < r := lt_of_le_of_lt (Nat.div_mul_le_self k (2 ^ l)) hkr
    exact_mod_cast h1
  · have h2 : (2 : ZMod r) ≠ 0 := by
      intro h0
      have hdvd : r ∣ 2 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).1 (by exact_mod_cast h0)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have h2le := hr.two_le
      have : r = 2 := by omega
      subst this
      exact absurd hodd (by decide)
    have h2l : (2 : ZMod r) ^ l ≠ 0 := pow_ne_zero l h2
    have hk : (k : ZMod r) = k₀ + 2 ^ l * z := by
      have := congrArg (fun x : ℤ => (x : ZMod r)) hdecomp
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        at this
      rw [hzq, Int.cast_natCast]
      linear_combination this
    have hzk : (z : ZMod r) = (2 ^ l)⁻¹ * ((k : ZMod r) - k₀) := by
      rw [hk]
      field_simp
      ring
    have hks : (k : ZMod r) = (s₂ : ZMod r)⁻¹ * (h + a * s₁) := by
      rw [← hsig]
      field_simp
    rw [hzk, hks]
    field_simp
    ring

/-- **Known low bits of an (EC)DSA nonce give a linear relation for the key.** Let $r$ be an
odd prime, $a$ an (EC)DSA private key modulo $r$, and $(s_1, s_2)$ a signature, $s_1$ and $s_2$
integers with $s_1, s_2 \not\equiv 0 \pmod r$, on a message with integer hash $h = H(m)$ and
nonce $k$ with $1 \le k \le r - 1$, such that $k s_2 \equiv h + a s_1 \pmod r$. Let $l \ge 1$,
let $k_0 = k \bmod 2^l$ and let $z = (k - k_0)/2^l$, an integer division. Then $2^l$ divides
$k - k_0$, so that $z$ is the integer with $k = k_0 + 2^l z$, $0 \le z < r/2^l$, and
$$z \equiv t a - u \pmod r, \qquad t = 2^{-l} s_1 s_2^{-1}, \quad
u = 2^{-l}\bigl(k_0 - s_2^{-1} h\bigr),$$
where $t$ and $u$ are computed modulo $r$ from $s_1$, $s_2$, $h$, $k_0$ and $l$. For ECDSA,
$s_1$ and $s_2$ are the components $r$ and $s$ of the signature and $a$ is the key $d$;
`signAttempt_nonce_low_bits_linear_relation` states that instance.

Source: [S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0 (§22.3, p. 490, the
decomposition before equation (22.7) and the relation after it)][galbraith2018mathematics], for the
decomposition $k = k_0 + 2^l z$ with $0 \le z < r/2^l$ and a relation $z \equiv t a - u \pmod r$
with known integers $t$ and $u$, obtained from the DSA signing equation $k s_2 \equiv H(m) + a s_1
\pmod r$; the setting, a prime $r$, a nonce $1 \le k < r$ and nonzero $s_1$ and $s_2$, is that of
its description of DSA (§22.2.2, p. 486). The explicit $t$ and $u$ and the proof are derived here,
and the hypothesis that $r$ is odd, under which $2$ is invertible modulo $r$, is this statement's.
The proof uses neither $s_1 \not\equiv 0$, nor $1 \le k$, nor $l \ge 1$: they are kept because the
source's DSA setting has $1 \le k$ and $s_1 \ne 0$ and the source takes $l$ known bits, and
`linear_relation_of_nonce_low_bits` gives the same conclusion without them. Version 2.0 presents
this setup (§22.3, p. 489) within an attack due to [N. A. Howgrave-Graham and N. P. Smart, *Lattice
Attacks on Digital Signature Schemes*, Designs, Codes and Cryptography 23(3) (2001), pp.
283–290][howgravegraham2001lattice] (not read; unverified), whose analysis was improved by [P. Q.
Nguyen and I. E. Shparlinski, *The Insecurity of the Digital Signature Algorithm with Partially
Known Nonces*, Journal of Cryptology 15(3) (2002), pp. 151–176][nguyen2002insecurity] (not read;
unverified) and [P. Q. Nguyen and I. E. Shparlinski, *The Insecurity of the Elliptic Curve Digital
Signature Algorithm with Partially Known Nonces*, Designs, Codes and Cryptography 30(2) (2003), pp.
201–217][nguyen2003insecurity] (not read; unverified). -/
theorem known_nonce_low_bits_linear_relation {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (a : ZMod r) (s₁ s₂ h : ℤ) (_hs₁ : (s₁ : ZMod r) ≠ 0) (hs₂ : (s₂ : ZMod r) ≠ 0) (k : ℕ)
    (_hk : 1 ≤ k) (hkr : k < r) (hsig : (k : ZMod r) * s₂ = h + a * s₁) (l : ℕ) (_hl : 1 ≤ l)
    (k₀ : ℕ) (hk₀ : k₀ = k % 2 ^ l) (z : ℤ) (hz : z = ((k : ℤ) - k₀) / 2 ^ l) :
    (2 : ℤ) ^ l ∣ (k : ℤ) - k₀ ∧ 0 ≤ z ∧ (z : ℝ) < r / 2 ^ l ∧
      (z : ZMod r) = (2 ^ l)⁻¹ * s₁ * (s₂ : ZMod r)⁻¹ * a -
        (2 ^ l)⁻¹ * (k₀ - (s₂ : ZMod r)⁻¹ * h) :=
  linear_relation_of_nonce_low_bits hr hodd a s₁ s₂ h hs₂ k hkr hsig l k₀ hk₀ z hz

/-- **Known low bits of an ECDSA nonce give a linear relation for the key.** Let $K$ be a field
with decidable equality, $E$ a Weierstrass curve over $K$, $G$ a point of $E$, $n$ an odd
prime, $\gamma : K \to \mathbb{N}$ a map from field elements to integers, $e$ a map from
messages to integers, $d$ a private key and $k$ a nonce, both integers in $[1, n - 1]$, and $m$ a
message. Suppose that the signing attempt `signAttempt` on $m$ with the key $d$ and the nonce $k$
returns the signature $(r, s)$: that is, $R = [k]G$ is not the point at infinity,
$r = \gamma(x_R) \bmod n$ where $x_R$ is the $x$-coordinate of $R$,
$s = k^{-1}(e(m) + r d) \bmod n$, and $r \ne 0$ and $s \ne 0$. Then for every natural number
$l$, with $k_0 = k \bmod 2^l$ and
$z = (k - k_0)/2^l$, an integer division, $2^l$ divides $k - k_0$, $0 \le z < n/2^l$, and
$$z \equiv t d - u \pmod n, \qquad t = 2^{-l} r s^{-1}, \quad
u = 2^{-l}\bigl(k_0 - s^{-1} e(m)\bigr),$$
the inverses taken modulo $n$.

Source: [S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0 (§22.2.2, p. 486,
and §22.3, p. 490)][galbraith2018mathematics], for the DSA signing equation and, for DSA, the
decomposition $k = k_0 + 2^l z$ with $0 \le z < n/2^l$ and a relation $z \equiv t d - u \pmod n$
with known $t$ and $u$; this ECDSA instance, the explicit $t$ and $u$ and the proof are derived
here, from `linear_relation_of_nonce_low_bits` and the signing equation $k s \equiv e(m) + r d \pmod
n$ of `signAttempt`. Version 2.0 presents the setup for DSA (§22.3, p. 489) within an attack due to
[N. A. Howgrave-Graham and N. P. Smart, *Lattice Attacks on Digital Signature Schemes*, Designs,
Codes and Cryptography 23(3) (2001), pp. 283–290][howgravegraham2001lattice] (not read; unverified),
whose analysis was improved by [P. Q. Nguyen and I. E. Shparlinski, *The Insecurity of the Digital
Signature Algorithm with Partially Known Nonces*, Journal of Cryptology 15(3) (2002), pp.
151–176][nguyen2002insecurity] (not read; unverified); for ECDSA, the analysis is that of [P. Q.
Nguyen and I. E. Shparlinski, *The Insecurity of the Elliptic Curve Digital Signature Algorithm with
Partially Known Nonces*, Designs, Codes and Cryptography 30(2) (2003), pp.
201–217][nguyen2003insecurity] (not read; unverified). -/
theorem signAttempt_nonce_low_bits_linear_relation {K M : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (G : E.toAffine.Point) {n : ℕ} (hn : n.Prime) (hodd : Odd n)
    (convert : K → ℕ) (e : M → ℕ) (d : Scalar n) (message : M) (k : Scalar n) (r s : ℕ)
    (hsign : signAttempt E G n convert e d message k = some (r, s)) (l k₀ : ℕ)
    (hk₀ : k₀ = k.val % 2 ^ l) (z : ℤ) (hz : z = ((k.val : ℤ) - k₀) / 2 ^ l) :
    (2 : ℤ) ^ l ∣ (k.val : ℤ) - k₀ ∧ 0 ≤ z ∧ (z : ℝ) < n / 2 ^ l ∧
      (z : ZMod n) = (2 ^ l)⁻¹ * r * (s : ZMod n)⁻¹ * d.val -
        (2 ^ l)⁻¹ * (k₀ - (s : ZMod n)⁻¹ * e message) := by
  have : Fact n.Prime := ⟨hn⟩
  have hk0 : (k.val : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd => absurd (Nat.le_of_dvd k.2.1 hdvd) (not_le.2 k.2.2)
  have key : (s : ZMod n) ≠ 0 ∧ (k.val : ZMod n) * s = e message + d.val * r := by
    unfold signAttempt at hsign
    split at hsign
    · exact absurd hsign (by simp)
    · dsimp only at hsign
      split_ifs at hsign with hrs
      simp only [Option.some.injEq, Prod.mk.injEq] at hsign
      obtain ⟨hr, hs⟩ := hsign
      subst hr hs
      push Not at hrs
      rw [ZMod.natCast_zmod_val]
      refine ⟨fun h0 => hrs.2 (by rw [h0, ZMod.val_zero]), ?_⟩
      rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul, mul_comm (_ : ZMod n) ((d.val : ℕ) : ZMod n)]
  have hs' : ((s : ℤ) : ZMod n) ≠ 0 := by exact_mod_cast key.1
  have hsig : (k.val : ZMod n) * ((s : ℤ) : ZMod n) =
      ((e message : ℤ) : ZMod n) + (d.val : ZMod n) * ((r : ℤ) : ZMod n) := by
    push_cast
    exact key.2
  have := linear_relation_of_nonce_low_bits hn hodd (d.val : ZMod n) r s (e message) hs' k.val
    k.2.2 hsig l k₀ hk₀ z hz
  simpa only [Int.cast_natCast] using this

end Cslib.Crypto.Signatures.ECDSA
