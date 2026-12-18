/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Field.ZMod

/-!
# ECDSA

The mathematical core of the Elliptic Curve Digital Signature Algorithm: the field-element
conversion `IsNISTConversion`, the hash truncation `hashToInteger`, a signing attempt with a
supplied nonce `signAttempt`, verification `verify`, the signature scheme `ecdsaScheme` for any
nonce generator, `ecdsa`, the same scheme under the standard's conditions, and correctness:
`verify_of_signAttempt_eq_some` for a successful attempt, and its consequence for the scheme,
`ecdsa_verify_of_mem_support_sign`.

## Implementation notes

* `ecdsaScheme` takes only what the construction uses. `ecdsa` adds the standard's conditions on
  the domain parameters, the field-element conversion and the hash, as the placeholder states it,
  and is `ecdsaScheme` under them.
* With random nonces, `ecdsaScheme` signs by drawing a nonce from its law conditioned on the
  attempt succeeding, and returning that attempt. Write `c` for the probability that the attempt
  succeeds, positive by `hSuccess`. The retry equation of `ecdsa` then holds by
  `map_filter_eq_bind`: the attempt fails with probability `1 - c`, after which signing starts
  afresh, and otherwise yields the conditioned law, which carries the weight `c`.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.ECDSA

/-- Private keys and per-message secrets, represented as integers in `[1, n - 1]`. -/
def Scalar (n : ℕ) := {a : ℕ // 1 ≤ a ∧ a < n}

/-- The field-element conversion of NIST SP 800-186, Appendix F.1, using least nonnegative
representatives or polynomial-basis coefficients evaluated at `2`. -/
def IsNISTConversion {K : Type*} [Field K] [Fintype K] (convert : K → ℕ) : Prop :=
  let q := Fintype.card K
  (q.Prime ∧ Odd q ∧ ∀ x, convert x < q ∧ (convert x : K) = x) ∨
    ∃ alg : Algebra (ZMod 2) K,
      letI := alg
      ∃ b : PowerBasis (ZMod 2) K,
        q = 2 ^ b.dim ∧ ∀ x, convert x = ∑ i, (b.basis.repr x i).val * 2 ^ i.val

/-- Take the leftmost `min (len(n), hashlen)` bits of a hash encoded as an integer. -/
def hashToInteger (n hashlen : ℕ) (digest : Fin (2 ^ hashlen)) : ℕ :=
  digest.val / 2 ^ (hashlen - min (Nat.log 2 n + 1) hashlen)

/-- A signing attempt with a supplied nonce. Given a nonce `k`, let `R = [k]G`. The attempt
fails (`none`) if `R` is the point at infinity; otherwise `r = convert(x_R) mod n` and
`s = k⁻¹(e(m) + r·d) mod n`, and it fails if `r = 0` or `s = 0` and returns `(r, s)`
otherwise. -/
noncomputable def signAttempt {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (G : E.toAffine.Point) (n : ℕ) (convert : K → ℕ) (e : M → ℕ)
    (d : Scalar n) (message : M) (k : Scalar n) : Option (ℕ × ℕ) :=
  match k.val • G with
  | .zero => none
  | .some x _ _ =>
      let r := convert x % n
      let s := ((k.val : ZMod n)⁻¹ * ((e message : ZMod n) + r * d.val)).val
      if r = 0 ∨ s = 0 then none else some (r, s)

/-- Core verification. It rejects `none` and any `(r, s)` with `r` or `s` outside
`[1, n - 1]`; otherwise it sets `u = e(m)·s⁻¹ mod n`, `v = r·s⁻¹ mod n` and
`R₁ = [u]G + [v]Q`, rejects if `R₁` is the point at infinity, and accepts exactly when
`r = convert(x_R₁) mod n`. -/
noncomputable def verify {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (G : E.toAffine.Point) (n : ℕ) (convert : K → ℕ) (e : M → ℕ)
    (Q : E.toAffine.Point) (message : M) : Option (ℕ × ℕ) → Bool
  | none => false
  | some (r, s) =>
      if 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n then
        let u := ((e message : ZMod n) * (s : ZMod n)⁻¹).val
        let v := ((r : ZMod n) * (s : ZMod n)⁻¹).val
        match u • G + v • Q with
        | .zero => false
        | .some x _ _ => decide (r = convert x % n)
      else false

/-- Random nonce laws (left) or a deterministic nonce function (right). -/
def NonceGenerator (n : ℕ) (M : Type*) :=
  (Scalar n → M → PMF (Scalar n)) ⊕ (Scalar n → M → Scalar n)

/-- Drawing `a` from `p` conditioned on `A a ≠ none` and returning `A a` solves the retry
equation: draw `a` from `p`, return `A a` if it is not `none`, and draw afresh otherwise. -/
private theorem map_filter_eq_bind {α β : Type*} (p : PMF α) (A : α → Option β)
    (h : ∃ a ∈ {a | A a ≠ none}, a ∈ p.support) :
    (p.filter {a | A a ≠ none} h).map A =
      p.bind fun a => (A a).elim ((p.filter {a | A a ≠ none} h).map A)
        fun b => PMF.pure (some b) := by
  classical
  set S : Set α := {a | A a ≠ none} with hS
  set q := (p.filter S h).map A with hq
  set c := ∑' a, S.indicator p a with hc
  have hc0 : c ≠ 0 := by
    obtain ⟨a, haS, hap⟩ := h
    intro h0
    have ha := tsum_eq_zero_iff.1 h0 a
    rw [Set.indicator_of_mem haS] at ha
    exact (PMF.mem_support_iff p a).1 hap ha
  have hctop : c ≠ ⊤ := p.tsum_coe_indicator_ne_top S
  have hsum : ∑' a, Sᶜ.indicator p a + c = 1 := by
    rw [hc, ← tsum_add, ← p.tsum_coe]
    exact tsum_congr fun a => by rw [add_comm, Set.indicator_self_add_compl_apply]
  ext x
  have hqx : q x = (∑' a, if x = A a then S.indicator p a else 0) * c⁻¹ := by
    rw [hq, PMF.map_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by split_ifs <;> simp [hc]
  have hT : (∑' a, if x = A a then S.indicator p a else 0) = c * q x := by
    rw [hqx, mul_comm c, mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, mul_one]
  have hterm : ∀ a, p a * ((A a).elim q fun b => PMF.pure (some b)) x =
      Sᶜ.indicator p a * q x + if x = A a then S.indicator p a else 0 := by
    intro a
    rcases hA : A a with _ | b
    · have ha : a ∉ S := by simp [hS, hA]
      simp [Set.indicator_of_mem (show a ∈ Sᶜ from ha), Set.indicator_of_notMem ha]
    · have ha : a ∈ S := by simp [hS, hA]
      simp [Set.indicator_of_mem ha, Set.indicator_of_notMem (show a ∉ Sᶜ from not_not.2 ha),
        PMF.pure_apply]
  rw [PMF.bind_apply, tsum_congr hterm, tsum_add, ENNReal.tsum_mul_right, hT, ← add_mul,
    hsum, one_mul]

/-- **The ECDSA signature scheme.** Let $K$ be a field with decidable equality, $E$ a Weierstrass
curve over $K$, $G$ a point of $E$, $n$ a natural number, $\gamma : K \to \mathbb{N}$ a map from
field elements to integers, $e$ a map from messages to integers, and $\kappa$ a probability law
on the private keys, the integers $d$ with $1 \le d < n$. Nonces are the integers $k$ with
$1 \le k < n$. A signing attempt on a message $m$ with the key $d$ and the nonce $k$ fails if
$R = [k]G$ is the point at infinity. Otherwise it sets $r = \gamma(x_R) \bmod n$, where $x_R$ is
the $x$-coordinate of $R$, and $s = k^{-1}(e(m) + r d) \bmod n$, and it fails if $r = 0$ or
$s = 0$ and gives $(r, s)$ otherwise. Here and below, for an integer $a$ with $1 \le a < n$,
$a^{-1}$ denotes the coefficient $t$ of $a$ that the extended Euclidean algorithm gives for $a$
and $n$, taken modulo $n$, so that $a t \equiv \gcd(a, n) \pmod n$; it is the inverse of $a$
modulo $n$ when $\gcd(a, n) = 1$, in particular for every such $a$ when $n$ is prime.

The scheme draws $d$ from $\kappa$ and outputs the public key $[d]G$ with the private key $d$.
Verification on $m$ under a public key $Q$ rejects a failure and any $(r, s)$ with $r$ or $s$
outside $[1, n - 1]$. Otherwise it sets $u = e(m) s^{-1} \bmod n$, $v = r s^{-1} \bmod n$ and
$R_1 = [u]G + [v]Q$, rejects if $R_1$ is the point at infinity, and accepts exactly when
$r = \gamma(x_{R_1}) \bmod n$. Signing depends on the nonce generator:
* a deterministic generator, a function $k(d, m)$, signs with the attempt with the nonce $k(d, m)$,
  failure included;
* a random generator, a probability law $\nu(d, m)$ on nonces for each key $d$ and message $m$
  that gives positive probability to a nonce whose attempt succeeds, signs by drawing $k$ from
  $\nu(d, m)$ conditioned on the attempt succeeding and returning that attempt's signature.

Source: derived here, from the retry rule of [NIST, *Digital Signature Standard (DSS)*
(§6.4.1, Step 11)][nist2023fips186-5]. -/
noncomputable def ecdsaScheme {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (n : ℕ) (G : E.toAffine.Point) (convert : K → ℕ) (e : M → ℕ) (keys : PMF (Scalar n))
    (generator : NonceGenerator n M)
    (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True) :
    Framework.SigScheme M E.toAffine.Point (Scalar n) (Option (ℕ × ℕ)) :=
  match generator, hSuccess with
  | .inl nonces, hSuccess =>
    { gen := keys.map (fun d => (d.val • G, d))
      sign := fun d message => ((nonces d message).filter
        {k | signAttempt E G n convert e d message k ≠ none} (hSuccess d message)).map
          (signAttempt E G n convert e d message)
      verify := verify E G n convert e }
  | .inr nonce, _ =>
    { gen := keys.map (fun d => (d.val • G, d))
      sign := fun d message => PMF.pure (signAttempt E G n convert e d message (nonce d message))
      verify := verify E G n convert e }

-- `ecdsaScheme` is the general form of `ecdsa`: it needs none of the conditions on the domain
-- parameters, the conversion and the hash that this statement records.
set_option linter.unusedVariables false in
/-- The mathematical core of ECDSA. The finite field is either of odd prime cardinality with
least nonnegative representatives, or of cardinality `2 ^ m` with the polynomial-basis
conversion. The curve is elliptic, `G` has prime order `n`, and the cofactor is the number of
rational points divided by `n`. The message representative is the leftmost
`min (len(n), hashlen)` bits of the supplied hash.

Keys are `1 ≤ d < n`, with public key `Q = [d]G`. For `1 ≤ k < n`, signing computes
`R = [k]G`, `r = convert(x_R) mod n` and `s = k⁻¹(e + rd) mod n`, failing when `r` or `s`
is zero. A random generator draws afresh on failure; its output law satisfies the displayed
retry equation. `hSuccess` supplies a successful nonce in each random law's support, so retry
terminates almost surely and is representable by a total `PMF`. A deterministic generator
returns the attempt, including failure, without retrying.

Verification rejects failure, components outside `[1, n - 1]`, and
`R₁ = [e s⁻¹]G + [r s⁻¹]Q = O`; otherwise it accepts exactly when
`r = convert(x_R₁) mod n`. The standard additionally fixes approved curves, hashes, encodings
and nonce generators, and recommends public-key validation; these policy choices are not
implemented here. Using an arbitrary injective field conversion would give generalized
ECDSA rather than the standard instance recorded by `hConversion`. Galbraith describes the
corresponding prime-order-group formulation with a map to `ZMod n`.

Sources: NIST, FIPS 186-5 (2023), §§6.1–6.4, doi:10.6028/NIST.FIPS.186-5;
NIST SP 800-186 (2023), Appendix F.1, doi:10.6028/NIST.SP.800-186;
S. D. Galbraith, Mathematics of Public Key Cryptography, extended and corrected version 2.0,
§22.2.2, doi:10.1017/CBO9781139012843. -/
@[nolint unusedArguments]
noncomputable def ecdsa {K M : Type*} [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K)
    [E.IsElliptic] (n : ℕ) (hn : n.Prime) (G : E.toAffine.Point)
    (hOrder : addOrderOf G = n) (cofactor : ℕ)
    (hCofactor : cofactor = Nat.card E.toAffine.Point / n)
    (convert : K → ℕ) (hConversion : IsNISTConversion convert)
    (hashlen : ℕ) (hash : M → Fin (2 ^ hashlen)) (e : M → ℕ)
    (hHash : ∀ message, e message = hashToInteger n hashlen (hash message))
    (keys : PMF (Scalar n)) (generator : NonceGenerator n M)
    (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True) :
    { scheme : Framework.SigScheme M E.toAffine.Point (Scalar n) (Option (ℕ × ℕ)) //
      scheme.gen = keys.map (fun d => (d.val • G, d)) ∧
      (match generator with
        | .inl nonces => ∀ d message,
            scheme.sign d message = (nonces d message).bind fun k =>
              (signAttempt E G n convert e d message k).elim (scheme.sign d message)
                (fun signature => PMF.pure (some signature))
        | .inr nonce => ∀ d message,
            scheme.sign d message = PMF.pure
              (signAttempt E G n convert e d message (nonce d message))) ∧
      scheme.verify = verify E G n convert e } :=
  ⟨ecdsaScheme E n G convert e keys generator hSuccess, by
    match generator, hSuccess with
    | .inl _, _ => exact ⟨rfl, fun _ _ => map_filter_eq_bind _ _ _, rfl⟩
    | .inr _, _ => exact ⟨rfl, fun _ _ => rfl, rfl⟩⟩

/-- **Correctness of ECDSA: a signature from a successful attempt verifies.** Let $K$ be a field
with decidable equality, $E$ a Weierstrass curve over $K$, $G$ a point of $E$ whose additive
order is a prime $n$, $x \mapsto \bar x$ any map from $K$ to the natural numbers, and $e$ any map
from messages to natural numbers; the same $\bar x$ and $e$ serve signing and verification. Let
$d$ be a private key, an integer with $1 \le d < n$, with public key $Q = [d]G$, let $m$ be a
message and $k$ a per-message secret, an integer with $1 \le k < n$. If the signing attempt
`signAttempt` on $m$ with the key $d$ and the secret $k$ succeeds with the output $(r, s)$, then
`verify` accepts $(r, s)$ on $m$ under $Q$. The hypothesis is that this attempt succeeds; an
attempt fails, with no output, when $[k]G$ is the point at infinity, $r = 0$ or $s = 0$.

Source: `signAttempt` and `verify` take their formulas from [NIST, *Digital Signature Standard
(DSS)* (§6.4.1, Steps 3–12, and §6.4.2, Steps 1–9, pp. 24–25)][nist2023fips186-5], abstracted:
here the field, the curve, the conversion $x \mapsto \bar x$ and the message map $e$ are
arbitrary, so the statement covers parameters outside the standard's scope, and one map $e$
serves both algorithms, where the standard derives $e$ from the hash in each algorithm
(§6.4.1, Step 2, and §6.4.2, Step 3) in wording that differs between the two. That verification
succeeds on the values signing outputs is
[S. D. Galbraith, *Mathematics of Public Key Cryptography*, extended and corrected version 2.0,
as posted by the author (§22.2.2, Exercise 22.2.9, p. 486)][galbraith2012mathematics], an
exercise stated for an element of prime order $r$ in a group with a map $F$ to
$\mathbb{Z}/r\mathbb{Z}$, which the source leaves to the reader; the proof is derived here. The
published edition is Cambridge University Press (2012), doi:10.1017/CBO9781139012843, whose
numbering may differ (not read; unverified). -/
theorem verify_of_signAttempt_eq_some {K M : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (G : E.toAffine.Point) (n : ℕ) (hn : n.Prime)
    (hOrder : addOrderOf G = n) (convert : K → ℕ) (e : M → ℕ) (d : Scalar n) (message : M)
    (k : Scalar n) {r s : ℕ}
    (h : signAttempt E G n convert e d message k = some (r, s)) :
    verify E G n convert e (d.val • G) message (some (r, s)) = true := by
  have : Fact n.Prime := ⟨hn⟩
  unfold signAttempt at h
  generalize k.val = kv at h
  generalize d.val = dv at h ⊢
  rcases hk : kv • G with _ | ⟨x, y, hxy⟩
  · simp [hk] at h
  · simp only [hk] at h
    split_ifs at h with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
    push Not at h0
    set R : ℕ := convert x % n with hR
    set A : ZMod n := (e message : ZMod n) + (R : ZMod n) * (dv : ZMod n) with hA
    set S : ZMod n := (kv : ZMod n)⁻¹ * A with hS
    have hS0 : S ≠ 0 := fun h => h0.2 (by simp [h])
    have hk0 : (kv : ZMod n) ≠ 0 := fun h => hS0 (by rw [hS, h, ZMod.inv_zero, zero_mul])
    set u := ((e message : ZMod n) * ((S.val : ℕ) : ZMod n)⁻¹).val with hu
    set v := ((R : ZMod n) * ((S.val : ℕ) : ZMod n)⁻¹).val with hv
    have hsum : ((u + v * dv : ℕ) : ZMod n) = (kv : ZMod n) := by
      rw [hu, hv]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hSS : S * S⁻¹ = 1 := ZMod.mul_inv_of_unit _ hS0.isUnit
      have hkk : (kv : ZMod n) * (kv : ZMod n)⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hk0.isUnit
      linear_combination (-S⁻¹) * hA + (-((kv : ZMod n) * S⁻¹)) * hS + (kv : ZMod n) * hSS +
        (-(A * S⁻¹)) * hkk
    have hpt : u • G + v • (dv • G) = .some x y hxy := by
      rw [← hk, ← mul_nsmul', ← add_nsmul, ← mod_addOrderOf_nsmul G (u + v * dv),
        ← mod_addOrderOf_nsmul G kv, hOrder]
      congr 1
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hsum
    have hcond : 1 ≤ R ∧ R < n ∧ 1 ≤ S.val ∧ S.val < n :=
      ⟨Nat.one_le_iff_ne_zero.2 h0.1, Nat.mod_lt _ hn.pos, Nat.one_le_iff_ne_zero.2 h0.2,
        ZMod.val_lt _⟩
    simp only [verify, hcond, and_self, ↓reduceIte]
    rw [← hu, ← hv, hpt]
    simp [hR]

/-- **Correctness of the ECDSA scheme.** Fix ECDSA domain parameters as in `ecdsa`: a finite field
$K$ of odd prime cardinality or of cardinality $2^m$, with the field-element conversion
$x \mapsto \bar x$ of `IsNISTConversion` (least nonnegative representatives in the first case,
polynomial-basis coefficients evaluated at $2$ in the second); an elliptic curve $E$ over $K$; a
point $G$ of $E$ of prime order $n$, with cofactor $\#E(K)/n$; and the message-to-integer map
$e$ that takes the leftmost $\min(\mathrm{len}(n), \mathrm{hashlen})$ bits of a hash of the
message. Fix also a law on private keys and a nonce generator, either a function of the private
key and the message or, for each private key and message, a law on nonces that gives positive
probability to a nonce whose signing attempt succeeds; together they make up the scheme `ecdsa`.
Let $d$ be a private key, an integer with $1 \le d < n$, with public key $Q = [d]G$, and let $m$
be a message. If signing $m$ with $d$ in this scheme outputs the pair $(r, s)$ with positive
probability, then the verification algorithm of the scheme accepts $(r, s)$ on $m$ under $Q$.

Source: the scheme follows the signing and verification algorithms of [NIST, *Digital Signature
Standard (DSS)* (§6.4, §6.4.1 and §6.4.2, pp. 23–25)][nist2023fips186-5], abstracted as
`ecdsa` records: the standard's approved curves, hash functions and nonce generators are not
required, and one map $e$ serves both algorithms, where the standard derives $e$ from the hash in
each algorithm (§6.4.1, Step 2, and §6.4.2, Step 3) in wording that differs between the two.
That verification succeeds on the values signing outputs is
[S. D. Galbraith, *Mathematics of Public Key Cryptography*, extended and corrected version 2.0,
as posted by the author (§22.2.2, Exercise 22.2.9, p. 486)][galbraith2012mathematics], an
exercise stated for an element of prime order $r$ in a group with a map $F$ to
$\mathbb{Z}/r\mathbb{Z}$, which the source leaves to the reader; the proof is derived here. The
published edition is Cambridge University Press (2012), doi:10.1017/CBO9781139012843, whose
numbering may differ (not read; unverified). -/
theorem ecdsa_verify_of_mem_support_sign {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ) (hn : n.Prime) (G : E.toAffine.Point)
    (hOrder : addOrderOf G = n) (cofactor : ℕ)
    (hCofactor : cofactor = Nat.card E.toAffine.Point / n)
    (convert : K → ℕ) (hConversion : IsNISTConversion convert)
    (hashlen : ℕ) (hash : M → Fin (2 ^ hashlen)) (e : M → ℕ)
    (hHash : ∀ message, e message = hashToInteger n hashlen (hash message))
    (keys : PMF (Scalar n)) (generator : NonceGenerator n M)
    (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True)
    (d : Scalar n) (message : M) (r s : ℕ)
    (hSign : some (r, s) ∈ ((ecdsa E n hn G hOrder cofactor hCofactor convert hConversion
      hashlen hash e hHash keys generator hSuccess).1.sign d message).support) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      generator hSuccess).1.verify (d.val • G) message (some (r, s)) = true := by
  rcases generator with nonces | nonce
  · change some (r, s) ∈ (((nonces d message).filter
      {k | signAttempt E G n convert e d message k ≠ none} (hSuccess d message)).map
        (signAttempt E G n convert e d message)).support at hSign
    obtain ⟨k, -, hk⟩ := (PMF.mem_support_map_iff _ _ _).1 hSign
    exact verify_of_signAttempt_eq_some E G n hn hOrder convert e d message k hk
  · change some (r, s) ∈
      (PMF.pure (signAttempt E G n convert e d message (nonce d message))).support at hSign
    exact verify_of_signAttempt_eq_some E G n hn hOrder convert e d message (nonce d message)
      ((PMF.mem_support_pure_iff _ _).1 hSign).symm

end Cslib.Crypto.Signatures.ECDSA
