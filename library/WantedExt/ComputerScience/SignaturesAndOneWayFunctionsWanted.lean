/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Migration

/-!
# One-time signatures and one-way functions

The security parameter is supplied in unary. Explicit coin tapes let us use the same uniform
polynomial-time model as for one-way functions, without treating a bound on oracle queries as
an efficiency restriction on local computation.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures

open Cslib.Complexity.Classes (IsOneWayFunction)
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Framework

local notation "Bits" => List Bool
local notation "unary" => fun n : ℕ => List.replicate n true

/-- Bitstring algorithms for a signature family. Messages are the image of a normalization
map at each parameter, allowing both fixed-length messages and arbitrary bitstrings. -/
structure SignatureAlgorithms where
  /-- Number of key-generation bits as a function of the parameter. -/
  keyBits : Polynomial ℕ
  /-- Number of signing bits as a function of the parameter plus message length. -/
  signBits : Polynomial ℕ
  /-- Turn any bitstring into a message at the given parameter. -/
  normalize : Bits × Bits → Bits
  /-- From the parameter and coins, produce the public and secret keys. -/
  gen : Bits × Bits → Bits × Bits
  /-- Sign with the parameter, secret key, message and coins. -/
  sign : Bits × Bits × Bits × Bits → Bits
  /-- Verify with the parameter, public key, message and purported signature. -/
  verify : Bits × Bits × Bits × Bits → Bool

namespace SignatureAlgorithms

/-- The signature scheme at parameter $n$, with independent uniform key and signing tapes. -/
noncomputable def scheme (S : SignatureAlgorithms) (n : ℕ) :
    SigScheme (Set.range fun x => S.normalize (unary n, x)) Bits Bits Bits where
  gen := (uniformOfFintype (Fin (S.keyBits.eval n) → Bool)).map fun r =>
    S.gen (unary n, List.ofFn r)
  sign sk m := (uniformOfFintype (Fin (S.signBits.eval (n + m.val.length)) → Bool)).map fun r =>
    S.sign (unary n, sk, m.val, List.ofFn r)
  verify pk m σ := S.verify (unary n, pk, m.val, σ)

/-- A forger's next move uses the parameter, public key, random tape and previous answers in
reverse order. A true flag requests a signature if budget remains. Otherwise the move is a
final message and signature. Truncating the message input before normalization bounds the
length of every oracle reply polynomially for efficient schemes. -/
def interaction (S : SignatureAlgorithms) (n bound : ℕ)
    (step : Bits × Bits × Bits × List Bits → Bool × Bits × Bits) (pk r : Bits) :
    ℕ → List Bits → OracleComp (Set.range fun x => S.normalize (unary n, x)) Bits
      ((Set.range fun x => S.normalize (unary n, x)) × Bits)
  | fuel, history =>
    let a := step (unary n, pk, r, history)
    let x := a.2.1.take bound
    let m : Set.range (fun y => S.normalize (unary n, y)) := ⟨S.normalize (unary n, x), x, rfl⟩
    match fuel with
    | 0 => .pure (m, a.2.2)
    | k + 1 =>
      if a.1 then .liftBind m fun σ => interaction S n bound step pk r k (σ :: history)
      else .pure (m, a.2.2)

/-- Correct, uniformly polynomial-time signatures with negligible probability of a fresh valid
forgery for every uniform polynomial-time attacker. In the one-time setting the attacker may
ask at most one query; otherwise it may ask any polynomial number of adaptive queries. The coin
and message bounds are arbitrary polynomials in the security parameter. Normalization fixes
valid messages, so an attacker can submit any such message within its length bound. -/
def Secure (S : SignatureAlgorithms) (many : Bool) : Prop :=
  IsPolyTime S.normalize ∧ IsPolyTime S.gen ∧ IsPolyTime S.sign ∧ IsPolyTime S.verify ∧
  (∀ n x, S.normalize (unary n, S.normalize (unary n, x)) = S.normalize (unary n, x)) ∧
  (∀ n, (S.scheme n).Correct) ∧
  ∀ (coins size queries : Polynomial ℕ)
    (step : Bits × Bits × Bits × List Bits → Bool × Bits × Bits),
    IsPolyTime step → NegligibleAdv fun n =>
      sigAdvantage (S.scheme n) {
        coins := uniformOfFintype (Fin (coins.eval n) → Bool)
        forge := fun pk r => S.interaction n (size.eval n) step pk (List.ofFn r)
          (if many then queries.eval n else 1) [] }

/-- Given the public key from a uniform key tape, finding any tape giving that public key has
negligible success for every uniform polynomial-time inverter with polynomially many random
bits. Its output is truncated or zero-padded to the key tape length, not the parameter. -/
def KeyCoinsHard (S : SignatureAlgorithms) : Prop :=
  ∀ (q : Polynomial ℕ) (inv : Bits × Bits × Bits → Bits), IsPolyTime inv →
    NegligibleAdv fun n =>
      let pk := fun r : Fin (S.keyBits.eval n) → Bool => (S.gen (unary n, List.ofFn r)).1
      winProb (Lamport.invertGame pk fun y (c : Fin (q.eval n) → Bool) =>
        some fun i => (inv (unary n, y, List.ofFn c)).getD i.val false)

/-- A bitstring implementation of Lamport's scheme for $n$-bit messages. Encode a key as a
list of pairs in position order (false before true) and a signature as a list of preimages.
Key generation has exactly the encoded joint law, signing reveals the selected preimages,
and verification accepts exactly the encodings of valid signatures. -/
def ImplementsLamport (S : SignatureAlgorithms) (f : (n : ℕ) → (Fin n → Bool) → Bits) : Prop :=
  ∀ n,
    let L := Migration.lamport (f n) (ℓ := n)
    let key := fun k : Fin n × Bool → Bits =>
      bitEncode (List.ofFn fun i => (k (i, false), k (i, true)))
    let secret := fun sk : Fin n × Bool → Fin n → Bool => key (fun p => List.ofFn (sk p))
    let sig := fun σ : Fin n → Fin n → Bool => bitEncode (List.ofFn fun i => List.ofFn (σ i))
    (∀ x, S.normalize (unary n, x) = List.ofFn fun i : Fin n => x.getD i.val false) ∧
    (S.scheme n).gen = L.gen.map (fun p => (key p.1, secret p.2)) ∧
    (∀ sk (m : Fin n → Bool) (r : Fin (S.signBits.eval (n + n)) → Bool),
      S.sign (unary n, secret sk, List.ofFn m, List.ofFn r) = sig (Lamport.sign sk m)) ∧
    ∀ pk (m : Fin n → Bool) s, S.verify (unary n, key pk, List.ofFn m, s) = true ↔
      ∃ σ, s = sig σ ∧ Lamport.Verify (f n) pk m σ

end SignatureAlgorithms

/-- **One-time signatures and one-way functions.** The roadmap attributes the following
claims to Rompel and Lamport, respectively.

(a) Rompel's necessity claim is that a correct efficient signature family secure against
existential forgery with at most one or polynomially many adaptive chosen-message queries
implies the existence of a one-way family on $n$-bit inputs. The map from key-generation coins
to the public key is hard to invert. Its input length may be a polynomial in $n$ rather than
$n$ itself.

(b) Lamport's construction is claimed to turn every one-way family on $n$-bit inputs into a
correct efficient signature scheme for $n$-bit messages secure against existential forgery
with at most one chosen-message query. Together the two claims give the equivalence between
existence of one-time signatures and existence of one-way functions. The formulation here uses
perfect correctness, uniform polynomial-time attackers and negligible success probabilities.

Source: ATLAS roadmap, *Secure signatures imply one-way functions, and one-way functions give
one-time signatures* (signatures-and-one-way-functions.md, parts (a) and (b)). The formulation
follows this page and credits the works it lists below.

Source: (a) J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*,
Proceedings of the 22nd Annual ACM Symposium on Theory of Computing (STOC),
1990 (not read; unverified).

Source: (b) L. Lamport, *Constructing Digital Signatures from a One-Way Function*,
Technical Report CSL-98, SRI International, 1979 (not read; unverified).

Source: O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*,
Cambridge University Press, 2004 (not read; unverified). -/
theorem_wanted signatures_and_one_way_functions :
    (∀ (S : SignatureAlgorithms) (many : Bool), S.Secure many →
      S.KeyCoinsHard ∧ ∃ f, IsOneWayFunction f) ∧
    (∀ f, IsOneWayFunction f → ∃ S : SignatureAlgorithms, S.ImplementsLamport f ∧ S.Secure false) ∧
    ((∃ S : SignatureAlgorithms, S.Secure false) ↔ ∃ f, IsOneWayFunction f)

end Cslib.Crypto.Signatures

end
