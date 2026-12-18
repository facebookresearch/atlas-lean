/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.PublicKey.CompositeResiduosity
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Basic

/-!
# Paillier encryption

For a positive modulus $N$, Paillier encryption of a message $m \in \mathbb{Z}_N$ with a unit
$r$ modulo $N^2$ is the unit $(1 + N)^m r^N$ modulo $N^2$, and decryption with the secret key
$\varphi(N)$ raises the ciphertext to the power $\varphi(N)$, which leaves
$(1 + N)^{m \varphi(N)} = 1 + m \varphi(N) N$, reads off $m \varphi(N)$ modulo $N$ and divides by
$\varphi(N)$ modulo $N$.

## Main definitions

* `onePlusN`: the unit $1 + N$ modulo $N^2$.
* `encrypt` and `decrypt`: encryption with prescribed coins, and decryption with a secret key.
* `scheme`: the scheme as a framework `PKEScheme`, for the fixed modulus $N$, with public key $N$
  and secret key $\varphi(N)$.
* `unitsMod`: reduction of units modulo $N^2$ to units modulo $N$.
* `liftPow`, `unitsHom` and `unitsEquiv`: the map $(a, b) \mapsto (1 + N)^a b^N$ from
  $\mathbb{Z}_N \times \mathbb{Z}_N^*$ to $\mathbb{Z}_{N^2}^*$, and the isomorphism it is when
  $\gcd(N, \varphi(N)) = 1$.

## Main statements

* `val_onePlusN_pow`: $(1 + N)^a = 1 + aN$ modulo $N^2$.
* `decrypt_encrypt` and `scheme_correct`: decryption inverts encryption when
  $\gcd(N, \varphi(N)) = 1$.
* `coprime_totient_of_prime_mul_prime`: a product of two distinct odd primes of the same bit
  length is coprime to its totient, so `scheme_correct_of_prime_mul_prime` covers the moduli of
  the DCR assumption.
* `enc_eq_map_dcrChallenge`: an encryption of $m$ is $(1 + N)^m$ times a sample of the residue
  world of the DCR challenge.
* `unitsHom_injective`, `unitsEquiv` and `encrypt_eq_unitsEquiv`: when $\gcd(N, \varphi(N)) = 1$,
  $(a, b) \mapsto (1 + N)^a b^N$ is an isomorphism
  $\mathbb{Z}_N \times \mathbb{Z}_N^* \cong \mathbb{Z}_{N^2}^*$, and encryption of $m$ with coins
  $r$ is its value at $(m, r \bmod N)$.

## Implementation notes

The message and ciphertext types depend on the modulus, so the scheme fixes $N$, as
`GoldwasserMicali.scheme` does, and its key generation returns the public key $N$ and the secret key
$\varphi(N)$. Encryption reads the modulus from the parameter rather than from its public-key
argument. Decryption subtracts one from the representative in $\{0, \dots, N^2 - 1\}$ and divides by
$N$ in the natural numbers; the inverse of $\varphi(N)$ modulo $N$ is `ZMod`'s inverse, the Bézout
coefficient of the extended Euclidean algorithm, which is a true inverse when
$\gcd(N, \varphi(N)) = 1$. In the isomorphism, $b^N$ for a unit $b$ modulo $N$ is the $N$th power of
a unit modulo $N^2$ chosen to reduce to $b$; all such units have the same $N$th power
(`pow_eq_pow_of_unitsMod_eq`). Injectivity reduces modulo $N$, where $\gcd(N, \varphi(N)) = 1$ makes
$b \mapsto b^N$ injective, and then reads $a$ off $(1 + N)^a = 1 + aN$; surjectivity follows from
$|\mathbb{Z}_{N^2}^*| = \varphi(N^2) = N \varphi(N)$.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercises 11.12 and 11.13,
  p. 462)][boneh2023graduate]
* [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity
  Classes*][paillier1999public] (not read; unverified)
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition][katz2020modern]
  (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.Paillier

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey.CompositeResiduosity (dcrChallenge)
open Cslib.Probability.PMF (uniformOfFintype)

variable (N : ℕ+)

-- The square of the modulus vanishes modulo its square.
private theorem natCast_sq_eq_zero : ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- **The unit $1 + N$ modulo $N^2$.** For a positive integer $N$, the residue $1 + N$ modulo $N^2$,
as a unit with inverse $1 - N$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13, p. 462,
the element $g = [n + 1]_{n^2}$, stated there for the public key $n = pq$)][boneh2023graduate]. -/
def onePlusN : (ZMod ((N : ℕ) ^ 2))ˣ where
  val := 1 + ((N : ℕ) : ZMod ((N : ℕ) ^ 2))
  inv := 1 - ((N : ℕ) : ZMod ((N : ℕ) ^ 2))
  val_inv := by linear_combination (-1 : ZMod ((N : ℕ) ^ 2)) * natCast_sq_eq_zero N
  inv_val := by linear_combination (-1 : ZMod ((N : ℕ) ^ 2)) * natCast_sq_eq_zero N

/-- **Powers of $1 + N$ modulo $N^2$.** For a positive integer $N$ and a natural number $a$,
$(1 + N)^a = 1 + aN$ modulo $N^2$.

Source: derived here, for the subgroup $\{[an + 1]_{n^2}\}$ of [D. Boneh and V. Shoup, *A Graduate
Course in Applied Cryptography* (Exercise 11.12, p. 462)][boneh2023graduate]. The identity for
$N = pq$ is also credited to
[P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
EUROCRYPT 1999, LNCS 1592, pp. 223–238][paillier1999public] (not read; unverified) and to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020][katz2020modern] (not read; unverified). -/
theorem val_onePlusN_pow (a : ℕ) :
    ((onePlusN N ^ a : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod ((N : ℕ) ^ 2)) =
      1 + (a : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (onePlusN N) k, Units.val_mul, ih]
    change (1 + (k : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2))) *
      (1 + ((N : ℕ) : ZMod ((N : ℕ) ^ 2))) = _
    push_cast
    linear_combination (k : ZMod ((N : ℕ) ^ 2)) * natCast_sq_eq_zero N

/-- **Paillier encryption with prescribed coins.** For a positive integer $N$, a message
$m \in \mathbb{Z}_N$ and a unit $r$ modulo $N^2$, the ciphertext is the unit $(1 + N)^m r^N$ modulo
$N^2$, where the exponent $m$ is read as its representative in $\{0, \dots, N - 1\}$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13, p. 462,
stated there for the public key $n = pq$)][boneh2023graduate]. -/
def encrypt (m : ZMod N) (r : (ZMod ((N : ℕ) ^ 2))ˣ) : (ZMod ((N : ℕ) ^ 2))ˣ :=
  onePlusN N ^ m.val * r ^ (N : ℕ)

/-- **Paillier decryption.** For a positive integer $N$, a secret key $\varphi \in \mathbb{N}$ and a
unit $c$ modulo $N^2$, let $x \in \{0, \dots, N^2 - 1\}$ represent $c^{\varphi}$ modulo $N^2$.
Decryption returns $\lfloor (x - 1)/N \rfloor \cdot \varphi^{-1}$ in $\mathbb{Z}_N$, where $x - 1$
is truncated at zero and $\varphi^{-1} \in \mathbb{Z}_N$ is the inverse of $\varphi$ modulo $N$ when
$\gcd(N, \varphi) = 1$; in general it is the coefficient $s$ of $\varphi \bmod N$ in the Bézout
identity $s\,(\varphi \bmod N) + tN = \gcd(\varphi, N)$ computed by the extended Euclidean
algorithm, read modulo $N$; it satisfies $\varphi s \equiv \gcd(\varphi, N) \pmod N$. With
$\varphi = \varphi(N)$, Euler's totient of $N$, this is the formula
$\frac{(c^{\varphi(N)} \bmod N^2) - 1}{N} \cdot \varphi(N)^{-1} \bmod N$.

Source: introduced here, for the decryption that Boneh and Shoup leave as an exercise: [D. Boneh and
V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13(a), p. 462, stated there with
the secret key $(p - 1)(q - 1)/2$)][boneh2023graduate]. -/
def decrypt (φ : ℕ) (c : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod N :=
  (((((c ^ φ : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod ((N : ℕ) ^ 2)).val - 1) / (N : ℕ) : ℕ) : ZMod N) *
    (φ : ZMod N)⁻¹

/-- **Paillier encryption.** Fix a positive integer $N$, the public key, with secret key
$\varphi(N)$, Euler's totient of $N$. The message space is $\mathbb{Z}_N$ and the ciphertext space
the units modulo $N^2$. Key generation returns $(N, \varphi(N))$. Encryption of $m \in \mathbb{Z}_N$
draws a uniform unit $r$ modulo $N^2$ and returns $c = (1 + N)^m r^N$, with the exponent $m$ read in
$\{0, \dots, N - 1\}$; it ignores its public-key argument and always uses $N$. Decryption of $c$
with the secret key $\varphi$ returns
$\frac{(c^{\varphi} \bmod N^2) - 1}{N} \cdot \varphi^{-1} \bmod N$, where $c^{\varphi} \bmod N^2$ is
the representative in $\{0, \dots, N^2 - 1\}$, the subtraction is truncated at zero, the division by
$N$ rounds down, and $\varphi^{-1}$ is the inverse of $\varphi$ modulo $N$ when
$\gcd(N, \varphi) = 1$, and in general the coefficient $s$ of $\varphi \bmod N$ in the Bézout
identity $s\,(\varphi \bmod N) + tN = \gcd(\varphi, N)$ computed by the extended Euclidean
algorithm, read modulo $N$; it satisfies $\varphi s \equiv \gcd(\varphi, N) \pmod N$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13, p. 462,
stated there with the secret key $(p - 1)(q - 1)/2$, key generation from two random primes, and
decryption left as Exercise 11.13(a))][boneh2023graduate]; the decryption is introduced here. The
scheme with public key $N = pq$ and secret key $\varphi(N)$ is also credited to
[P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
EUROCRYPT 1999, LNCS 1592, pp. 223–238][paillier1999public] (not read; unverified) and to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020][katz2020modern] (not read; unverified). -/
noncomputable def scheme : PKEScheme (ZMod N) ℕ+ ℕ (ZMod ((N : ℕ) ^ 2))ˣ where
  gen := PMF.pure (N, (N : ℕ).totient)
  enc _ m := (uniformOfFintype (ZMod ((N : ℕ) ^ 2))ˣ).map (encrypt N m)
  dec φ c := some (decrypt N φ c)

-- The totient of a square: `φ(N²) = φ(N) · N`, from Mathlib's `Nat.totient_mul_of_dvd`.
private theorem totient_sq : ((N : ℕ) ^ 2).totient = (N : ℕ).totient * N := by
  rw [sq, Nat.totient_mul_of_dvd dvd_rfl, mul_comm]

-- Raising to the power `N φ(N)` kills every unit modulo `N²`.
private theorem pow_mul_totient (r : (ZMod ((N : ℕ) ^ 2))ˣ) :
    r ^ ((N : ℕ) * (N : ℕ).totient) = 1 := by
  rw [mul_comm, ← totient_sq]
  exact ZMod.pow_totient r

-- The representative of `1 + kN` modulo `N²` is `1 + (k mod N) N`, for `N ≥ 2`.
private theorem val_one_add_mul (hN : 2 ≤ (N : ℕ)) (k : ℕ) :
    (1 + (k : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2))).val =
      1 + k % (N : ℕ) * (N : ℕ) := by
  have hcast : (1 + (k : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2))) =
      ((1 + k * (N : ℕ) : ℕ) : ZMod ((N : ℕ) ^ 2)) := by
    push_cast; ring
  rw [hcast, ZMod.val_natCast]
  have hk : k = k % (N : ℕ) + (N : ℕ) * (k / (N : ℕ)) := (Nat.mod_add_div k N).symm
  have hlt : 1 + k % (N : ℕ) * (N : ℕ) < (N : ℕ) ^ 2 := by
    have := Nat.mod_lt k N.pos
    nlinarith
  calc (1 + k * (N : ℕ)) % (N : ℕ) ^ 2 =
        (1 + k % (N : ℕ) * (N : ℕ) + (N : ℕ) ^ 2 * (k / (N : ℕ))) % (N : ℕ) ^ 2 := by
        congr 1
        conv_lhs => rw [hk]
        ring
    _ = 1 + k % (N : ℕ) * (N : ℕ) := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Paillier decryption inverts encryption.** For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, where $\varphi$ is Euler's totient function, every message
$m \in \mathbb{Z}_N$ and every unit $r$ modulo $N^2$, decrypting the Paillier ciphertext
$(1 + N)^m r^N$ modulo $N^2$ with the secret key $\varphi(N)$, that is, computing
$\frac{(c^{\varphi(N)} \bmod N^2) - 1}{N} \cdot \varphi(N)^{-1} \bmod N$ for $c = (1 + N)^m r^N$,
returns $m$.

Source: derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13(a), p. 462, stated there with the secret key
$(p - 1)(q - 1)/2$)][boneh2023graduate]. -/
theorem decrypt_encrypt (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) (m : ZMod N)
    (r : (ZMod ((N : ℕ) ^ 2))ˣ) : decrypt N (N : ℕ).totient (encrypt N m r) = m := by
  rcases Nat.lt_or_ge (N : ℕ) 2 with h1 | h2
  · have hN1 : (N : ℕ) = 1 := by have := N.pos; omega
    have : Subsingleton (ZMod (N : ℕ)) := by rw [hN1]; infer_instance
    exact Subsingleton.elim _ _
  have hc : ((encrypt N m r ^ (N : ℕ).totient : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod ((N : ℕ) ^ 2)) =
      1 + ((m.val * (N : ℕ).totient : ℕ) : ZMod ((N : ℕ) ^ 2)) *
        ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) := by
    rw [encrypt, mul_pow, ← pow_mul, ← pow_mul, pow_mul_totient, mul_one, val_onePlusN_pow]
  rw [decrypt, hc, val_one_add_mul N h2, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ N.pos,
    ZMod.natCast_mod]
  have hNe : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.coe_mul_inv_eq_one _ hN.symm, mul_one]

/-- **Correctness of Paillier encryption.** For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, where $\varphi$ is Euler's totient function, Paillier encryption with
public key $N$ and secret key $\varphi(N)$ is perfectly correct: for the generated key pair, every
message $m \in \mathbb{Z}_N$ and every ciphertext $c$ that encryption of $m$ outputs with positive
probability, decryption of $c$ returns $m$.

Source: derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13(a), p. 462)][boneh2023graduate]. Correctness for $N = pq$ is also credited to
[P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
EUROCRYPT 1999, LNCS 1592, pp. 223–238][paillier1999public] (not read; unverified) and to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020][katz2020modern] (not read; unverified). -/
theorem scheme_correct (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) : (scheme N).Correct := by
  intro kp hkp m c hc
  rw [scheme, PMF.support_pure, Set.mem_singleton_iff] at hkp
  subst hkp
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  exact congrArg some (decrypt_encrypt N hN m r)

/-- **Products of two distinct odd primes of the same bit length are coprime to their totient.** Let
$p \ne q$ be odd primes whose binary representations have the same length. Then
$\gcd(pq, \varphi(pq)) = 1$, where $\varphi$ is Euler's totient function.

Source: derived here. That $\gcd(N, \varphi(N)) = 1$ for such public keys $N = pq$ is also credited
to
[P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
EUROCRYPT 1999, LNCS 1592, pp. 223–238][paillier1999public] (not read; unverified) and to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020][katz2020modern] (not read; unverified). -/
theorem coprime_totient_of_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) (hsize : p.size = q.size) :
    Nat.Coprime (p * q) (p * q).totient := by
  have key : ∀ {a b : ℕ}, a.Prime → b.Prime → Odd a → Odd b → a.size = b.size → ¬ a ∣ b - 1 := by
    intro a b ha hb hao hbo hs hdvd
    have hapos : 0 < a.size := Nat.size_pos.2 ha.pos
    have ha_ge : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.1 (by omega)
    have hb_lt : b < 2 * a := by
      have h := Nat.lt_size_self b
      rw [← hs] at h
      calc b < 2 ^ a.size := h
        _ = 2 * 2 ^ (a.size - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * a := by omega
    have hb2 := hb.two_le
    obtain ⟨t, ht⟩ := hdvd
    rcases t with _ | _ | t
    · simp at ht; omega
    · obtain ⟨x, hx⟩ := hao
      obtain ⟨y, hy⟩ := hbo
      simp at ht
      omega
    · have h2 : a * (t + 1 + 1) = a * t + 2 * a := by ring
      rw [h2] at ht
      omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have c1 : Nat.Coprime p (p - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega)
      (by have := hp.pos; omega))
  have c4 : Nat.Coprime q (q - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt (by have := hq.two_le; omega)
      (by have := hq.pos; omega))
  have c2 : Nat.Coprime p (q - 1) := (Nat.Prime.coprime_iff_not_dvd hp).2 (key hp hq hpo hqo hsize)
  have c3 : Nat.Coprime q (p - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 (key hq hp hqo hpo hsize.symm)
  exact Nat.coprime_mul_iff_left.2
    ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c2⟩, Nat.coprime_mul_iff_right.2 ⟨c3, c4⟩⟩

/-- **Correctness for the moduli of the DCR assumption.** If $N = pq$ for distinct odd primes $p$
and $q$ of the same bit length, then Paillier encryption with public key $N$ and secret key
$\varphi(N)$, Euler's totient of $N$, is perfectly correct: decryption returns every message from
every ciphertext that its encryption outputs with positive probability.

Source: derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13(a), p. 462)][boneh2023graduate]. Correctness for these moduli is also credited to
[P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
EUROCRYPT 1999, LNCS 1592, pp. 223–238][paillier1999public] (not read; unverified) and to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020][katz2020modern] (not read; unverified). -/
theorem scheme_correct_of_prime_mul_prime {p q : ℕ} (hN : (N : ℕ) = p * q) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpo : Odd p) (hqo : Odd q) (hsize : p.size = q.size) :
    (scheme N).Correct :=
  scheme_correct N (hN ▸ coprime_totient_of_prime_mul_prime hp hq hpq hpo hqo hsize)

/-- **Paillier ciphertexts are shifted DCR residues.** For a positive integer $N$, any public key
and any message $m \in \mathbb{Z}_N$, the law of the Paillier encryption of $m$ is the law of
$(1 + N)^m z$ for $z$ drawn from the residue world of the DCR challenge, the $N$th power of a
uniform unit modulo $N^2$.

Source: derived here. -/
theorem enc_eq_map_dcrChallenge (pk : ℕ+) (m : ZMod N) :
    (scheme N).enc pk m = (dcrChallenge N true).map fun z => onePlusN N ^ m.val * z := by
  rw [CompositeResiduosity.dcrChallenge_true_eq_map_pow, PMF.map_comp]
  rfl

/-- **Reduction of units modulo $N$.** For a positive integer $N$, the homomorphism from the units
modulo $N^2$ to the units modulo $N$ that reduces each unit modulo $N$.

Source: Mathlib's reduction of units modulo a divisor, at $N \mid N^2$. -/
def unitsMod : (ZMod ((N : ℕ) ^ 2))ˣ →* (ZMod (N : ℕ))ˣ :=
  ZMod.unitsMap (dvd_pow_self (N : ℕ) two_ne_zero)

-- Every unit modulo `N` is the reduction of a unit modulo `N²`.
theorem unitsMod_surjective : Function.Surjective (unitsMod N) :=
  ZMod.unitsMap_surjective _

/-- **$N$th powers modulo $N^2$ depend only on the residue modulo $N$.** For a positive integer $N$,
if two units $r$ and $s$ modulo $N^2$ are congruent modulo $N$, then $r^N = s^N$ modulo $N^2$.

Source: derived here. -/
theorem pow_eq_pow_of_unitsMod_eq {r s : (ZMod ((N : ℕ) ^ 2))ˣ}
    (h : unitsMod N r = unitsMod N s) : r ^ (N : ℕ) = s ^ (N : ℕ) := by
  have hNe : NeZero ((N : ℕ) ^ 2) := ⟨pow_ne_zero 2 N.ne_zero⟩
  have hv : ((r : ZMod ((N : ℕ) ^ 2)).val : ZMod (N : ℕ)) =
      ((s : ZMod ((N : ℕ) ^ 2)).val : ZMod (N : ℕ)) := by
    have h' := congrArg (fun v : (ZMod (N : ℕ))ˣ => (v : ZMod (N : ℕ))) h
    simp only [unitsMod, ZMod.unitsMap_val] at h'
    rwa [ZMod.cast_eq_val, ZMod.cast_eq_val] at h'
  have hm : (r : ZMod ((N : ℕ) ^ 2)).val ≡ (s : ZMod ((N : ℕ) ^ 2)).val [MOD (N : ℕ)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 hv
  have hd : ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) ∣ (r : ZMod ((N : ℕ) ^ 2)) - s := by
    have := map_dvd (Int.castRingHom (ZMod ((N : ℕ) ^ 2))) (Nat.modEq_iff_dvd.1 hm.symm)
    simpa [ZMod.natCast_zmod_val] using this
  -- Mathlib's `dvd_sub_pow_of_dvd_sub` at `k = 1`: `N ∣ r - s` gives `N² ∣ r^N - s^N`, and
  -- `N² = 0` modulo `N²`.
  have h2 := dvd_sub_pow_of_dvd_sub hd 1
  simp only [pow_one, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero] at h2
  exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using h2)

/-- **The $N$th power of a unit modulo $N$, taken modulo $N^2$.** For a positive integer $N$ and a
unit $b$ modulo $N$, the $N$th power modulo $N^2$ of a unit modulo $N^2$ that reduces to $b$ modulo
$N$, chosen among all such units.

Source: introduced here, for the map $(a, b) \mapsto (1 + N)^a b^N$ of the Paillier isomorphism. -/
noncomputable def liftPow (b : (ZMod (N : ℕ))ˣ) : (ZMod ((N : ℕ) ^ 2))ˣ :=
  Function.surjInv (unitsMod_surjective N) b ^ (N : ℕ)

/-- **The lifted $N$th power of a reduction.** For a positive integer $N$ and a unit $r$ modulo
$N^2$, the $N$th power modulo $N^2$ attached to the reduction of $r$ modulo $N$ is $r^N$.

Source: derived here. -/
theorem liftPow_unitsMod (r : (ZMod ((N : ℕ) ^ 2))ˣ) : liftPow N (unitsMod N r) = r ^ (N : ℕ) :=
  pow_eq_pow_of_unitsMod_eq N (Function.surjInv_eq (unitsMod_surjective N) _)

-- The lifted power is multiplicative.
private theorem liftPow_mul (b c : (ZMod (N : ℕ))ˣ) :
    liftPow N (b * c) = liftPow N b * liftPow N c := by
  obtain ⟨r, rfl⟩ := unitsMod_surjective N b
  obtain ⟨s, rfl⟩ := unitsMod_surjective N c
  rw [← map_mul, liftPow_unitsMod, liftPow_unitsMod, liftPow_unitsMod, mul_pow]

-- The lifted power of one is one.
private theorem liftPow_one : liftPow N 1 = 1 := by
  rw [← map_one (unitsMod N), liftPow_unitsMod, one_pow]

-- `1 + N` has order dividing `N` modulo `N²`.
private theorem onePlusN_pow_N : onePlusN N ^ (N : ℕ) = 1 := by
  apply Units.ext
  rw [val_onePlusN_pow, Units.val_one, ← Nat.cast_mul, ← sq, ZMod.natCast_self, add_zero]

-- `1 + N` reduces to one modulo `N`.
private theorem unitsMod_onePlusN : unitsMod N (onePlusN N) = 1 := by
  apply Units.ext
  rw [unitsMod, ZMod.unitsMap_val, Units.val_one]
  change ((1 + ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) : ZMod ((N : ℕ) ^ 2))).cast = (1 : ZMod (N : ℕ))
  rw [ZMod.cast_add (dvd_pow_self _ two_ne_zero), ZMod.cast_one (dvd_pow_self _ two_ne_zero),
    ZMod.cast_natCast (dvd_pow_self _ two_ne_zero), ZMod.natCast_self, add_zero]

-- The lifted power of `b` reduces to `b ^ N` modulo `N`.
private theorem unitsMod_liftPow (b : (ZMod (N : ℕ))ˣ) :
    unitsMod N (liftPow N b) = b ^ (N : ℕ) := by
  rw [liftPow, map_pow, Function.surjInv_eq (unitsMod_surjective N) b]

/-- **The Paillier map.** For a positive integer $N$, the homomorphism from the product of the
additive group $\mathbb{Z}_N$ and the group of units modulo $N$ to the group of units modulo $N^2$
that sends $(a, b)$ to $(1 + N)^a b^N$, where the exponent $a$ is read in $\{0, \dots, N - 1\}$ and
$b^N$ is the $N$th power modulo $N^2$ of a unit modulo $N^2$ that reduces to $b$ modulo $N$, chosen
among all such units.

Source: introduced here; its value at $(m, h \bmod N)$, for a unit $h$ modulo $N^2$, is the
ciphertext $g^m h^n$, with $n = N$ and $g = [n + 1]_{n^2}$, of [D. Boneh and V. Shoup, *A Graduate
Course in Applied Cryptography* (Exercise 11.13, p. 462)][boneh2023graduate]. -/
noncomputable def unitsHom :
    Multiplicative (ZMod (N : ℕ)) × (ZMod (N : ℕ))ˣ →* (ZMod ((N : ℕ) ^ 2))ˣ where
  toFun x := onePlusN N ^ (Multiplicative.toAdd x.1).val * liftPow N x.2
  map_one' := by simp [liftPow_one]
  map_mul' x y := by
    have hNe : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, liftPow_mul]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (onePlusN_pow_N N), pow_add]
    exact mul_mul_mul_comm _ _ _ _

/-- **Values of the Paillier map.** For a positive integer $N$, $a \in \mathbb{Z}_N$ and a unit $b$
modulo $N$, the Paillier map sends $(a, b)$ to $(1 + N)^a b^N$ modulo $N^2$, where $b^N$ is the
$N$th power modulo $N^2$ of the unit chosen to reduce to $b$ modulo $N$.

Source: derived here. -/
theorem unitsHom_apply (a : ZMod (N : ℕ)) (b : (ZMod (N : ℕ))ˣ) :
    unitsHom N (Multiplicative.ofAdd a, b) = onePlusN N ^ a.val * liftPow N b := rfl

/-- **The Paillier map is injective.** For a positive integer $N$ with $\gcd(N, \varphi(N)) = 1$,
where $\varphi$ is Euler's totient function, if $(1 + N)^a b^N = (1 + N)^{a'} b'^N$ modulo $N^2$ for
$a, a' \in \mathbb{Z}_N$ and units $b, b'$ modulo $N$, with the conventions of the Paillier map,
then $a = a'$ and $b = b'$.

Source: derived here. -/
theorem unitsHom_injective (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) :
    Function.Injective (unitsHom N) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨a, b⟩ h
  have h2 : onePlusN N ^ (Multiplicative.toAdd a).val * liftPow N b = 1 := h
  have hb : b ^ (N : ℕ) = 1 := by
    have h' := congrArg (unitsMod N) h2
    rwa [map_mul, map_pow, unitsMod_onePlusN, one_pow, one_mul, unitsMod_liftPow, map_one] at h'
  have hb1 : b = 1 := by
    have hdvd : orderOf b ∣ Nat.gcd N (N : ℕ).totient :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hb) (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient b))
    rw [Nat.Coprime.gcd_eq_one hN, Nat.dvd_one] at hdvd
    exact orderOf_eq_one_iff.1 hdvd
  subst hb1
  have ha : onePlusN N ^ (Multiplicative.toAdd a).val = 1 := by
    rwa [liftPow_one, mul_one] at h2
  have hNe : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hval : (Multiplicative.toAdd a).val = 0 := by
    have h1 := congrArg (fun u : (ZMod ((N : ℕ) ^ 2))ˣ => (u : ZMod ((N : ℕ) ^ 2))) ha
    simp only [val_onePlusN_pow, Units.val_one, add_eq_left] at h1
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq] at h1
    exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_right N.pos h1) (ZMod.val_lt _)
  have ha1 : a = 1 := by
    have : Multiplicative.toAdd a = 0 := (ZMod.val_eq_zero _).1 hval
    simpa using congrArg Multiplicative.ofAdd this
  rw [ha1]
  rfl

-- Both sides of the Paillier map have `N φ(N)` elements.
theorem card_units_sq : Fintype.card (ZMod ((N : ℕ) ^ 2))ˣ =
    Fintype.card (Multiplicative (ZMod (N : ℕ)) × (ZMod (N : ℕ))ˣ) := by
  have hNe : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hNe2 : NeZero ((N : ℕ) ^ 2) := ⟨pow_ne_zero 2 N.ne_zero⟩
  rw [ZMod.card_units_eq_totient, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card,
    ZMod.card_units_eq_totient, totient_sq, mul_comm]

/-- **The Paillier isomorphism.** For a positive integer $N$ with $\gcd(N, \varphi(N)) = 1$, where
$\varphi$ is Euler's totient function, the map $(a, b) \mapsto (1 + N)^a b^N$, from the product of
the additive group $\mathbb{Z}_N$ and the group of units modulo $N$ to the group of units modulo
$N^2$, is a group isomorphism $\mathbb{Z}_N \times \mathbb{Z}_N^* \cong \mathbb{Z}_{N^2}^*$. Here
the exponent $a$ is read in $\{0, \dots, N - 1\}$ and $b^N$ is the $N$th power modulo $N^2$ of a
unit modulo $N^2$ that reduces to $b$ modulo $N$, chosen among all such units.

Source: derived here, for the isomorphism that Paillier encryption uses; the map comes from the
ciphertexts $g^m h^n$ of [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13, p. 462)][boneh2023graduate]. The isomorphism for $N = pq$ is also credited to
[P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
EUROCRYPT 1999, LNCS 1592, pp. 223–238][paillier1999public] (not read; unverified) and to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020][katz2020modern] (not read; unverified). -/
noncomputable def unitsEquiv (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) :
    Multiplicative (ZMod (N : ℕ)) × (ZMod (N : ℕ))ˣ ≃* (ZMod ((N : ℕ) ^ 2))ˣ :=
  MulEquiv.ofBijective (unitsHom N)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨unitsHom_injective N hN, (card_units_sq N).symm⟩)

/-- **Values of the Paillier isomorphism.** For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, where $\varphi$ is Euler's totient function, $a \in \mathbb{Z}_N$ and a
unit $b$ modulo $N$, the Paillier isomorphism sends $(a, b)$ to $(1 + N)^a b^N$ modulo $N^2$, where
$b^N$ is the $N$th power modulo $N^2$ of the unit chosen to reduce to $b$ modulo $N$.

Source: derived here. -/
theorem unitsEquiv_apply (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) (a : ZMod (N : ℕ))
    (b : (ZMod (N : ℕ))ˣ) :
    unitsEquiv N hN (Multiplicative.ofAdd a, b) = onePlusN N ^ a.val * liftPow N b := rfl

/-- **Paillier encryption through the isomorphism.** For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, where $\varphi$ is Euler's totient function, a message
$m \in \mathbb{Z}_N$ and a unit $r$ modulo $N^2$, the Paillier ciphertext $(1 + N)^m r^N$ modulo
$N^2$ is the image of $(m, r \bmod N)$ under the isomorphism
$\mathbb{Z}_N \times \mathbb{Z}_N^* \cong \mathbb{Z}_{N^2}^*$, $(a, b) \mapsto (1 + N)^a b^N$.

Source: derived here. -/
theorem encrypt_eq_unitsEquiv (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) (m : ZMod (N : ℕ))
    (r : (ZMod ((N : ℕ) ^ 2))ˣ) :
    encrypt N m r = unitsEquiv N hN (Multiplicative.ofAdd m, unitsMod N r) := by
  rw [unitsEquiv_apply, liftPow_unitsMod]
  rfl

end Cslib.Crypto.PublicKey.Paillier
