/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.ECDSA

/-!
# Tests for ECDSA

* `ecdsaScheme` takes no condition on the domain parameters: with a deterministic nonce, it signs
  with the point mass at the attempt.
* `ecdsa` is `ecdsaScheme` under the standard's conditions.
* With a deterministic nonce, signing is the point mass at the attempt.
* Key generation and verification are those the statement of `ecdsa` fixes.
* With random nonces, signing never returns the failure `none`, and when every nonce gives a
  signature, signing is the nonce law mapped through the attempt.
* Correctness: a successful attempt verifies under any field, conversion and message map; with a
  deterministic nonce, a successful attempt verifies through the scheme, and with random nonces
  the scheme is `SigScheme.Correct`.
-/

namespace Cslib.Crypto.Signatures.ECDSATests

open Cslib.Crypto.Signatures.ECDSA

-- With a deterministic nonce, the general scheme signs with the point mass at the attempt, with
-- no condition on the domain parameters, the conversion or the hash.
example {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K) (n : ℕ)
    (G : E.toAffine.Point) (convert : K → ℕ) (e : M → ℕ) (keys : PMF (Scalar n))
    (nonce : Scalar n → M → Scalar n) (d : Scalar n) (message : M) :
    (ecdsaScheme E n G convert e keys (.inr nonce) trivial).sign d message =
      PMF.pure (signAttempt E G n convert e d message (nonce d message)) :=
  rfl

variable {K M : Type*} [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K)
    [E.IsElliptic] (n : ℕ) (hn : n.Prime) (G : E.toAffine.Point)
    (hOrder : addOrderOf G = n) (cofactor : ℕ)
    (hCofactor : cofactor = Nat.card E.toAffine.Point / n)
    (convert : K → ℕ) (hConversion : IsNISTConversion convert)
    (hashlen : ℕ) (hash : M → Fin (2 ^ hashlen)) (e : M → ℕ)
    (hHash : ∀ message, e message = hashToInteger n hashlen (hash message))
    (keys : PMF (Scalar n))

-- `ecdsa` is `ecdsaScheme` under the standard's conditions.
example (generator : NonceGenerator n M) (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      generator hSuccess).1 = ecdsaScheme E n G convert e keys generator hSuccess :=
  rfl

-- With a deterministic nonce, signing is the point mass at the attempt, failure included.
example (nonce : Scalar n → M → Scalar n) (d : Scalar n) (message : M) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      (.inr nonce) trivial).1.sign d message =
      PMF.pure (signAttempt E G n convert e d message (nonce d message)) :=
  rfl

-- Key generation maps the key law to the pairs `([d]G, d)`, for either kind of generator.
example (generator : NonceGenerator n M) (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      generator hSuccess).1.gen = keys.map (fun d => (d.val • G, d)) :=
  (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
    generator hSuccess).2.1

-- Verification is `verify`, for either kind of generator.
example (generator : NonceGenerator n M) (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      generator hSuccess).1.verify = verify E G n convert e :=
  (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
    generator hSuccess).2.2.2

-- With random nonces, signing gives the failure `none` probability `0`.
example (nonces : Scalar n → M → PMF (Scalar n))
    (h : ∀ d message, ∃ k,
      signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support)
    (d : Scalar n) (message : M) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      (.inl nonces) h).1.sign d message none = 0 := by
  show PMF.map _ _ none = 0
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro k
  split_ifs with hk
  · exact PMF.filter_apply_eq_zero_of_notMem _ fun hS => hS hk.symm
  · rfl

-- If every nonce gives a signature, conditioning on success changes nothing: signing maps the
-- nonce law through the attempt.
example (nonces : Scalar n → M → PMF (Scalar n))
    (hall : ∀ d message k, signAttempt E G n convert e d message k ≠ none)
    (d : Scalar n) (message : M) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      (.inl nonces) fun d message =>
        (nonces d message).support_nonempty.elim fun k hk => ⟨k, hall d message k, hk⟩).1.sign
        d message =
      (nonces d message).map (signAttempt E G n convert e d message) := by
  show PMF.map _ _ = _
  congr 1
  ext k
  simp [hall]

-- Correctness of a successful attempt needs only a prime order for `G`: no condition on the
-- field, the conversion or the message map.
example {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K) (G : E.toAffine.Point)
    (n : ℕ) (hn : n.Prime) (hOrder : addOrderOf G = n) (convert : K → ℕ) (e : M → ℕ)
    (d k : Scalar n) (message : M) (r s : ℕ)
    (h : signAttempt E G n convert e d message k = some (r, s)) :
    verify E G n convert e (d.val • G) message (some (r, s)) = true :=
  verify_of_signAttempt_eq_some E G n hn hOrder convert e d message k h

-- Correctness with a deterministic nonce: when the attempt returns `(r, s)`, signing outputs it
-- and verification under `[d]G` accepts it.
example (nonce : Scalar n → M → Scalar n) (d : Scalar n) (message : M) (r s : ℕ)
    (h : signAttempt E G n convert e d message (nonce d message) = some (r, s)) :
    verify E G n convert e (d.val • G) message (some (r, s)) = true :=
  ecdsa_verify_of_mem_support_sign E n hn G hOrder cofactor hCofactor convert hConversion
    hashlen hash e hHash keys (.inr nonce) trivial d message r s
    (by
      show some (r, s) ∈
        (PMF.pure (signAttempt E G n convert e d message (nonce d message))).support
      rw [PMF.mem_support_pure_iff, h])

-- With random nonces, the correctness theorem makes the scheme correct in the sense of
-- `SigScheme.Correct`, since signing never outputs the failure `none`.
example (nonces : Scalar n → M → PMF (Scalar n))
    (h : ∀ d message, ∃ k,
      signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support) :
    (ecdsa E n hn G hOrder cofactor hCofactor convert hConversion hashlen hash e hHash keys
      (.inl nonces) h).1.Correct := by
  rintro ⟨Q, d⟩ hkp message σ hσ
  change (Q, d) ∈ (keys.map fun d => (d.val • G, d)).support at hkp
  obtain ⟨d', -, hd'⟩ := (PMF.mem_support_map_iff _ _ _).1 hkp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd'
  rcases σ with _ | ⟨r, s⟩
  · exfalso
    rw [PMF.mem_support_iff] at hσ
    apply hσ
    show PMF.map _ _ none = 0
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro k
    split_ifs with hk
    · exact PMF.filter_apply_eq_zero_of_notMem _ fun hS => hS hk.symm
    · rfl
  · exact ecdsa_verify_of_mem_support_sign E n hn G hOrder cofactor hCofactor convert hConversion
      hashlen hash e hHash keys (.inl nonces) h d' message r s hσ

end Cslib.Crypto.Signatures.ECDSATests
