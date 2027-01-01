/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.AuthenticatedEncryption
public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Framework.Migration

/-!
# Encrypt-then-MAC with an unauthenticated IV loses ciphertext integrity

`partialTagScheme F Mac` is encrypt-then-MAC (`EncryptThenMac.scheme`) of the one-block PRF cipher
`Migration.prfEnc F`, which encrypts `m` as `(r, F(k₁, r) + m)` for a uniform key `k₁` and uniform
randomness `r`, with the MAC `Mac` applied only to the body `F(k₁, r) + m`, not to `r`
(`bodyMac`). For a correct MAC, replacing `r` in an honest ciphertext by any `r' ≠ r` while keeping
the body and the tag gives a different ciphertext that still decrypts (`isSome_dec_ivSwap`). The
forger `ivSwapForger`, which does this after one encryption query with `r' = other r` for a map
`other` such that `other r ≠ r` for every `r` (so `X` has at least two elements), therefore wins
the ciphertext-integrity experiment `ctxtGame` with probability one (`ctxtGame_ivSwapForger`).

`partialTagScheme_not_integrity` collects these facts and their asymptotic consequence: for every
class of ciphertext forgers that admits the forger family (given such maps `other s`), no family
of these schemes is authenticated encryption (`authenticatedEncryption`, in its ordinary and its
one-time form), and the forger family's ciphertext-forgery advantage `ctxtAdvantage` is not
negligible. The framework has no named asymptotic ciphertext-integrity predicate, so the latter is
how the failure of ciphertext integrity is stated.

The messages form an additive commutative group, as in `Migration.prfEnc`; for bit strings of a
fixed length with bitwise exclusive or as addition this is the cipher `m ↦ r ‖ (F(k, r) ⊕ m)`.

## References

* C. Namprempre, P. Rogaway and T. Shrimpton, *Reconsidering Generic Composition*, Advances in
  Cryptology, EUROCRYPT 2014, Lecture Notes in Computer Science, Springer, 2014 (not read;
  unverified).
* M. Bellare and C. Namprempre, *Authenticated Encryption: Relations among Notions and Analysis of
  the Generic Composition Paradigm*, ASIACRYPT 2000, LNCS 1976 (the INT-CTXT notion; not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Crypto.EncryptThenMac

open Cslib.Crypto.Framework

variable {K₁ K₂ X Y T : Type*}

/-- **A MAC on the body only.** For a MAC `Mac` on messages in `Y`, the MAC on pairs `(r, c)` in
`X × Y` that tags and verifies `c` with `Mac` and ignores `r`. -/
def bodyMac (Mac : MACScheme Y K₂ T) : MACScheme (X × Y) K₂ T where
  gen := Mac.gen
  tag k c := Mac.tag k c.2
  verify k c t := Mac.verify k c.2 t

/-- **The IV-swapping forger.** With coins `coins`, which it ignores, it asks for an encryption
`((r, c), t)` of the message `m` and outputs `((r', c), t)` with `r' = other r`. -/
def ivSwapForger (m : Y) (other : X → X) {R : Type*} (coins : PMF R) :
    CtxtForger Y ((X × Y) × T) R where
  coins := coins
  forge _ := .liftBind m fun ct => .pure ((other ct.1.1, ct.1.2), ct.2)

/-- The IV-swapping forger makes at most one encryption query. -/
theorem queryBounded_ivSwapForger (m : Y) (other : X → X) {R : Type*} (coins : PMF R) :
    (ivSwapForger (T := T) m other coins).QueryBounded 1 :=
  fun _ _ => trivial

variable [Fintype K₁] [Nonempty K₁] [Fintype X] [Nonempty X] [AddCommGroup Y]

/-- **Encrypt-then-MAC with an unauthenticated IV.** Encrypt-then-MAC of the one-block PRF cipher
`m ↦ (r, F(k₁, r) + m)` (uniform `k₁` and `r`) with the MAC `Mac` applied only to the body
`F(k₁, r) + m`: a ciphertext is `((r, F(k₁, r) + m), t)` with `t ← Mac_{k₂}(F(k₁, r) + m)`, and
decryption returns `⊥` unless `t` verifies on the body. -/
noncomputable def partialTagScheme (F : K₁ → X → Y) (Mac : MACScheme Y K₂ T) :
    SymmEncScheme Y (K₁ × K₂) ((X × Y) × T) :=
  scheme (Migration.prfEnc F) (bodyMac Mac)

/-- **Swapping the IV keeps a ciphertext valid.** For a correct MAC, every key `k` in the support
of key generation, every encryption `((r, c), t)` of a message under `k` and every `r'`, the
ciphertext `((r', c), t)` decrypts. -/
theorem isSome_dec_ivSwap (F : K₁ → X → Y) {Mac : MACScheme Y K₂ T} (hMac : Mac.Correct)
    {k : K₁ × K₂} (hk : k ∈ (partialTagScheme F Mac).gen.support) {m : Y} {ct : (X × Y) × T}
    (hct : ct ∈ ((partialTagScheme F Mac).enc k m).support) (r' : X) :
    ((partialTagScheme F Mac).dec k ((r', ct.1.2), ct.2)).isSome = true := by
  change k ∈ ((Migration.prfEnc F).gen.bind fun k₁ => Mac.gen.map fun k₂ => (k₁, k₂)).support
    at hk
  rw [PMF.mem_support_bind_iff] at hk
  obtain ⟨k₁, -, hk⟩ := hk
  rw [PMF.mem_support_map_iff] at hk
  obtain ⟨k₂, hk₂, rfl⟩ := hk
  change ct ∈ (((Migration.prfEnc F).enc k₁ m).bind fun c =>
    (Mac.tag k₂ c.2).map fun t => (c, t)).support at hct
  rw [PMF.mem_support_bind_iff] at hct
  obtain ⟨c, -, hct⟩ := hct
  rw [PMF.mem_support_map_iff] at hct
  obtain ⟨t, ht, rfl⟩ := hct
  have hv : Mac.verify k₂ c.2 t = true := hMac k₂ hk₂ c.2 t ht
  simp [partialTagScheme, bodyMac, Migration.prfEnc, coinScheme, hv]

/-- **The IV-swapping forger breaks ciphertext integrity.** For every correct MAC and every
replacement `other` with `other r ≠ r` for all `r`, the IV-swapping forger wins the
ciphertext-integrity experiment against `partialTagScheme F Mac` with probability one, whatever
its coin distribution. -/
theorem ctxtGame_ivSwapForger [DecidableEq X] [DecidableEq Y] [DecidableEq T]
    (F : K₁ → X → Y) {Mac : MACScheme Y K₂ T} (hMac : Mac.Correct) (m : Y) {other : X → X}
    (hother : ∀ r, other r ≠ r) {R : Type*} (coins : PMF R) :
    ctxtGame (partialTagScheme F Mac) (ivSwapForger m other coins) = PMF.pure true := by
  refine eq_pure_of_not_mem_support fun hfalse => ?_
  rw [ctxtGame, PMF.mem_support_bind_iff] at hfalse
  obtain ⟨k, hk, hfalse⟩ := hfalse
  rw [PMF.mem_support_bind_iff] at hfalse
  obtain ⟨r₀, -, hfalse⟩ := hfalse
  rw [PMF.mem_support_map_iff] at hfalse
  obtain ⟨p, hp, hfp⟩ := hfalse
  change p ∈ (((partialTagScheme F Mac).enc k m).bind fun y =>
    (PMF.pure (((other y.1.1, y.1.2), y.2), ([] : List (Y × ((X × Y) × T))))).map
      fun q => (q.1, (m, y) :: q.2)).support at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨ct, hct, hp⟩ := hp
  rw [PMF.pure_map, PMF.mem_support_pure_iff] at hp
  subst hp
  have hs := isSome_dec_ivSwap F hMac hk hct (other ct.1.1)
  have hne : ((other ct.1.1, ct.1.2), ct.2) ≠ ct :=
    fun h => hother ct.1.1 (congrArg (fun x : (X × Y) × T => x.1.1) h)
  simp [hs, hne] at hfp

/-! ### The main theorem -/

-- A constant advantage `1` has no superpolynomial decay.
private theorem not_superpolynomialDecay_one {f : ℕ → ℝ} (hf : ∀ n, f n = 1) :
    ¬ Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ)) f := by
  intro h
  have h0 := h 0
  simp only [pow_zero, one_mul, hf] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end Cslib.Crypto.EncryptThenMac

namespace Cslib.Crypto.EncryptThenMac

open Cslib.Crypto.Framework

/-- **Encrypt-then-MAC with an unauthenticated IV loses ciphertext integrity.** Consider a family
of schemes indexed by a security parameter `s`, each the encrypt-then-MAC scheme
`partialTagScheme (F s) (Mac s)` of the one-block PRF cipher `m ↦ (r, F s k₁ r + m)` (uniform key
`k₁` and uniform `r` in a finite nonempty set `X s`, messages in an additive commutative group
`Y s`) with a correct MAC `Mac s` (`MACScheme.Correct`) applied only to the body `F s k₁ r + m`,
not to `r`. Let `other s` replace each `r` by some `other s r ≠ r`. A single scheme is the case of
a constant family. Then:

* for every `s`, every key `k` in the support of key generation, every message `m`, every
  encryption `((r, c), t)` of `m` under `k` and every `r' ≠ r`, the ciphertext `((r', c), t)` is a
  new ciphertext, different from `((r, c), t)`, and it decrypts;
* for every `s` and every message `m`, the forger `ivSwapForger m (other s)`, which asks for one
  encryption of `m` and replaces its `r` by `other s r`, keeping the body and the tag, makes at
  most one encryption query and wins the ciphertext-integrity experiment `ctxtGame` with
  probability one, whatever its coin distribution;
* for all messages `m s`, coin distributions `coins s` on types `R s`, every class `EfficientCPA`
  of CPA adversary families and every class `EfficientCtxt` of ciphertext-forger families that
  contains the family of these forgers, the scheme family is not authenticated encryption
  (`authenticatedEncryption`), neither in its ordinary form nor in its one-time form, and the
  forger family's ciphertext-forgery advantage `ctxtAdvantage` is not negligible.

The MAC is arbitrary apart from correctness (`MACScheme.Correct`: honest tags verify), which a
`MACScheme` need not satisfy and which is needed: under a MAC that rejects every tag, no
ciphertext decrypts. "No ciphertext integrity" means the last conclusion: the framework defines
no asymptotic ciphertext-integrity predicate, so the statement uses the non-negligible
`ctxtAdvantage` of an admitted forger family, together with `authenticatedEncryption`, and no
other notion.

Source: C. Namprempre, P. Rogaway and T. Shrimpton, *Reconsidering Generic Composition*, Advances in
Cryptology, EUROCRYPT 2014, Lecture Notes in Computer Science, Springer, 2014 (not read;
unverified). -/
theorem partialTagScheme_not_integrity {X Y K₁ K₂ T : ℕ → Type} [∀ s, Fintype (K₁ s)]
    [∀ s, Nonempty (K₁ s)] [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)] [∀ s, AddCommGroup (Y s)]
    [∀ s, DecidableEq (X s)] [∀ s, DecidableEq (Y s)] [∀ s, DecidableEq (T s)]
    (F : (s : ℕ) → K₁ s → X s → Y s) (Mac : (s : ℕ) → MACScheme (Y s) (K₂ s) (T s))
    (hMac : ∀ s, (Mac s).Correct) (other : (s : ℕ) → X s → X s)
    (hother : ∀ s r, other s r ≠ r) :
    (∀ (s : ℕ) (k : K₁ s × K₂ s), k ∈ (partialTagScheme (F s) (Mac s)).gen.support →
      ∀ (m : Y s) (ct : (X s × Y s) × T s),
        ct ∈ ((partialTagScheme (F s) (Mac s)).enc k m).support → ∀ r' : X s, r' ≠ ct.1.1 →
          ((r', ct.1.2), ct.2) ≠ ct ∧
          ((partialTagScheme (F s) (Mac s)).dec k ((r', ct.1.2), ct.2)).isSome = true) ∧
    (∀ (s : ℕ) (m : Y s) {R : Type} (coins : PMF R),
      (ivSwapForger (T := T s) m (other s) coins).QueryBounded 1 ∧
      ctxtGame (partialTagScheme (F s) (Mac s)) (ivSwapForger m (other s) coins) =
        PMF.pure true) ∧
    ∀ (m : (s : ℕ) → Y s) (R : ℕ → Type) (coins : (s : ℕ) → PMF (R s))
      (EfficientCPA : (R : ℕ → Type) →
        ((s : ℕ) → CPAAdversary (Y s) ((X s × Y s) × T s) (R s)) → Prop)
      (EfficientCtxt : (R : ℕ → Type) →
        ((s : ℕ) → CtxtForger (Y s) ((X s × Y s) × T s) (R s)) → Prop),
      EfficientCtxt R (fun s => ivSwapForger (m s) (other s) (coins s)) →
      (∀ oneTime : Bool, ¬ (authenticatedEncryption Y (fun s => K₁ s × K₂ s)
          (fun s => (X s × Y s) × T s) (fun s => partialTagScheme (F s) (Mac s))
          EfficientCPA EfficientCtxt).1 oneTime) ∧
      ¬ NegligibleAdv fun s => ctxtAdvantage (partialTagScheme (F s) (Mac s))
          (ivSwapForger (m s) (other s) (coins s)) := by
  refine ⟨fun s k hk m ct hct r' hr' => ⟨fun h => hr' (congrArg (fun x => x.1.1) h),
      isSome_dec_ivSwap (F s) (hMac s) hk hct r'⟩,
    fun s m _ coins => ⟨queryBounded_ivSwapForger m (other s) coins,
      ctxtGame_ivSwapForger (F s) (hMac s) m (hother s) coins⟩,
    fun m R coins EfficientCPA EfficientCtxt hA => ⟨fun oneTime h => ?_, fun h => ?_⟩⟩
  · have hc : ∀ s, ctxtAdvantage (partialTagScheme (F s) (Mac s))
        (ivSwapForger (m s) (other s) (coins s)) = 1 := fun s => by
      rw [ctxtAdvantage, ctxtGame_ivSwapForger (F s) (hMac s) (m s) (hother s), winProb_pure]
      rfl
    have h' := (((authenticatedEncryption Y (fun s => K₁ s × K₂ s)
      (fun s => (X s × Y s) × T s) (fun s => partialTagScheme (F s) (Mac s))
      EfficientCPA EfficientCtxt).2 oneTime).1 h).2 R _ hA
      (fun _ s => queryBounded_ivSwapForger (m s) (other s) (coins s))
    exact not_superpolynomialDecay_one hc h'
  · refine not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1) (h.mono fun s => ?_)
    rw [ctxtAdvantage, ctxtGame_ivSwapForger (F s) (hMac s) (m s) (hother s), winProb_pure]
    norm_num

end Cslib.Crypto.EncryptThenMac
