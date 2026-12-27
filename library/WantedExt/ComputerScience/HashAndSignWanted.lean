/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction

/-!
# Hash-and-sign security reductions

This module records the two standard ways to extend a signature scheme to a new message space by
hashing before signing.

* `collisionScheme` samples one hash key during key generation, publishes it with the verification
  key, and signs the hash of the message.
* `targetCollisionScheme` samples a fresh hash key for every signature and signs the key together
  with the resulting digest.

The reductions are explicit wrappers around a forger. Their signing oracles are deterministic
algorithms supplied with presampled uniform coin tapes. `hashAndSign_secure` records the concrete
bounds: an additive collision-finding term for the first construction; for the second, only the
underlying-signature term at zero queries, and that term plus `Q` times the target-collision
advantage when `Q` is positive. The Framework does not model running time, so the asymptotic
conclusion that the schemes are secure is not stated; an admissible class must additionally be
closed under these wrappers.

For the collision-resistant construction, the source's unkeyed hash is the one-point key case; the
roadmap page instead publishes a uniformly sampled key. The definitions allow any `HashFamily.gen`.
For the target-collision construction, the bound assumes that `HashFamily.gen` is uniform, as in the
source and the roadmap page.

## Reference

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, 2017,
  Section 13.2, constructions (13.1) and (13.2), and Theorems 13.1 and 13.2.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.HashAndSign

open Cslib.Crypto.Framework

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-- Hash-and-sign with one public hash key: key generation samples both the signature key pair and
one hash key, signing hashes the message with that key, and verification recomputes the hash. The
hash key is retained in both the public and secret key so the `SigScheme` signing interface can use
it. -/
noncomputable def collisionScheme {M PK SK S K X : Type*}
    (Sg : SigScheme M PK SK S) (H : HashFamily K X M) :
    SigScheme X (PK × K) (SK × K) S where
  gen := Sg.gen.bind fun keys => H.gen.map fun k => ((keys.1, k), (keys.2, k))
  sign keys message := Sg.sign keys.1 (H.hash keys.2 message)
  verify keys message signature := Sg.verify keys.1 (H.hash keys.2 message) signature

/-- Hash-and-sign with a fresh hash key for each signature: signing samples `k`, signs
`(k, H k message)`, and returns `(signature, k)`; verification recomputes the digest using the
included key. -/
noncomputable def targetCollisionScheme {T PK SK S K X : Type*}
    (Sg : SigScheme (K × T) PK SK S) (H : HashFamily K X T) :
    SigScheme X PK SK (S × K) where
  gen := Sg.gen
  sign sk message := H.gen.bind fun k =>
    (Sg.sign sk (k, H.hash k message)).map fun signature => (signature, k)
  verify pk message signature :=
    Sg.verify pk (signature.2, H.hash signature.2 message) signature.1

/-! ### Collision-resistant hashing -/

/-- The signature-forger reduction for the collision-resistant construction. Its coins are a hash
key followed by the original forger's coins. It runs the forger with public key `(pk, k)`, maps
every signing query `m` to `H k m`, and maps the forged message the same way. -/
noncomputable def collisionSignatureReduction {M PK S K X R : Type*}
    (H : HashFamily K X M) (A : SigForger X (PK × K) S R) :
    SigForger M PK S (K × R) where
  coins := H.gen.bind fun k => A.coins.map fun r => (k, r)
  forge pk coins := OracleComp.relabel (H.hash coins.1) (A.forge (pk, coins.1) coins.2)

private theorem isQueryBounded_relabel {X X' Y : Type*} (e : X → X') :
    ∀ {Q : ℕ} {c : OracleComp X Y (X × Y)}, FreeM.IsQueryBounded Q c →
      FreeM.IsQueryBounded Q (OracleComp.relabel e c)
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, h => h.elim
  | _ + 1, .liftBind _ _cont, h => fun y => isQueryBounded_relabel e (h y)

/-- The collision signature reduction makes no more signing queries than the original forger. -/
theorem collisionSignatureReduction_queryBounded {M PK S K X R : Type*}
    (H : HashFamily K X M) (A : SigForger X (PK × K) S R) {Q : ℕ}
    (hA : A.QueryBounded Q) : (collisionSignatureReduction H A).QueryBounded Q := by
  intro pk coins
  exact isQueryBounded_relabel (H.hash coins.1) (hA (pk, coins.1) coins.2)

/-- Read entry `i` of a finite tape, using the default value once its length has been passed. -/
def tapeGet {α : Type*} [Inhabited α] {Q : ℕ} (tape : Fin Q → α) (i : ℕ) : α :=
  if h : i < Q then tape ⟨i, h⟩ else default

/-- Coins for the collision finder: an independently generated signature key pair, the original
forger's coins, and a tape of signing randomness. -/
structure CollisionFinderCoins (PK SK R Rnd : Type*) (Q : ℕ) where
  /-- The independently generated public verification key. -/
  publicKey : PK
  /-- The matching secret signing key. -/
  secretKey : SK
  /-- The original forger's coins. -/
  adversary : R
  /-- One signing-randomness value for each possible query position. -/
  signingTape : Fin Q → Rnd

/-- The first queried message whose digest equals the forged message's digest, or a default message
if there is no such query. -/
def matchingQuery {K X M : Type*} [DecidableEq M] [Inhabited X]
    (H : K → X → M) (k : K) (queries : List X) (forged : X) : X :=
  (queries.find? fun message => H k message = H k forged).getD default

/-- The collision finder from Theorem 13.1. It generates a signature key pair, runs the forger
against a deterministic signer supplied with a uniform tape, and returns a queried message and the
forged message with the same digest. -/
noncomputable def collisionFinder {M PK SK S K X R Rnd : Type*} [DecidableEq M] [Inhabited X]
    [Fintype Rnd] [Nonempty Rnd] [Inhabited Rnd]
    (Sg : SigScheme M PK SK S) (H : HashFamily K X M) (Q : ℕ)
    (A : SigForger X (PK × K) S R) (signR : SK → M → Rnd → S) :
    CollisionFinder K X (CollisionFinderCoins PK SK R Rnd Q) where
  coins := Sg.gen.bind fun keys => A.coins.bind fun r =>
    (U (Fin Q → Rnd)).map fun tape => ⟨keys.1, keys.2, r, tape⟩
  find k coins :=
    let signer := fun i message =>
      signR coins.secretKey (H.hash k message) (tapeGet coins.signingTape i)
    let run := OracleComp.runStateful signer 0 (A.forge (coins.publicKey, k) coins.adversary)
    let forged := run.1.1
    (matchingQuery H.hash k (run.2.map Prod.fst) forged, forged)

/-- The concrete security claim for collision-resistant hash-and-sign. The forger makes at most
`Q` signing queries, and the collision finder receives a signing-coin tape of exactly that length.
The source's randomized signer is represented by the deterministic `signR` on a uniform coin, and
the bound names the explicit signature forger and collision finder above. -/
def CollisionSecurity : Prop :=
  ∀ {M PK SK S K X R Rnd : Type*} [DecidableEq M] [DecidableEq X] [Inhabited X]
    [Fintype Rnd] [Nonempty Rnd] [Inhabited Rnd]
    (Sg : SigScheme M PK SK S) (H : HashFamily K X M) (Q : ℕ)
    (A : SigForger X (PK × K) S R) (signR : SK → M → Rnd → S),
    (∀ sk message, Sg.sign sk message = (U Rnd).map (signR sk message)) →
    A.QueryBounded Q →
    sigAdvantage (collisionScheme Sg H) A ≤
      sigAdvantage Sg (collisionSignatureReduction H A) +
        collAdvantage H (collisionFinder Sg H Q A signR)

/-! ### Target-collision-resistant hashing -/

/-- Relabel a forger's first `Q` signing queries using a tape of fresh hash keys. A query `m` at
position `i` becomes `(kᵢ, H kᵢ m)`; the signature returned to the forger is `(σ, kᵢ)`. The final
forgery is relabeled using the key included in its signature. -/
def targetProgram {T S K X : Type*} [Inhabited T] [Inhabited S] [Inhabited K]
    (H : K → X → T) : OracleComp X (S × K) (X × (S × K)) → (Q : ℕ) →
      (Fin Q → K) → OracleComp (K × T) S ((K × T) × S)
  | .pure output, _, _ => .pure ((output.2.2, H output.2.2 output.1), output.2.1)
  | .liftBind _ _, 0, _ => .pure default
  | .liftBind message cont, Q + 1, keys =>
      .liftBind (keys 0, H (keys 0) message) fun signature =>
        targetProgram H (cont (signature, keys 0)) Q (Fin.tail keys)

/-- The signature-forger reduction for the target-collision construction. It presamples `Q` uniform
hash keys, uses them to translate the original forger's signing queries, and translates the final
forgery back to a message for the underlying scheme. -/
noncomputable def targetSignatureReduction {T PK S K X R : Type*} [Fintype K] [Nonempty K]
    [Inhabited K] [Inhabited T] [Inhabited S]
    (H : HashFamily K X T) (Q : ℕ) (A : SigForger X PK (S × K) R) :
    SigForger (K × T) PK S ((Fin Q → K) × R) where
  coins := (U (Fin Q → K)).bind fun keys => A.coins.map fun r => (keys, r)
  forge pk coins := targetProgram H.hash (A.forge pk coins.2) Q coins.1

private theorem isQueryBounded_targetProgram {T S K X : Type*} [Inhabited T] [Inhabited S]
    [Inhabited K] (H : K → X → T) :
    ∀ {Q : ℕ} (c : OracleComp X (S × K) (X × (S × K))) (keys : Fin Q → K),
      FreeM.IsQueryBounded Q c → FreeM.IsQueryBounded Q (targetProgram H c Q keys)
  | Q, .pure output, keys, _ => by
      change FreeM.IsQueryBounded Q
        (.pure ((output.2.2, H output.2.2 output.1), output.2.1))
      trivial
  | 0, .liftBind _ _, _, h => h.elim
  | Q + 1, .liftBind _ cont, keys, h => fun signature =>
      isQueryBounded_targetProgram H (cont (signature, keys 0)) (Fin.tail keys)
        (h (signature, keys 0))

/-- The target-collision signature reduction makes no more signing queries than the original
forger. -/
theorem targetSignatureReduction_queryBounded {T PK S K X R : Type*} [Fintype K] [Nonempty K]
    [Inhabited K] [Inhabited T] [Inhabited S]
    (H : HashFamily K X T) (Q : ℕ) (A : SigForger X PK (S × K) R)
    (hA : A.QueryBounded Q) : (targetSignatureReduction H Q A).QueryBounded Q := by
  intro pk coins
  exact isQueryBounded_targetProgram H.hash (A.forge pk coins.2) coins.1 (hA pk coins.2)

/-- Coins for the target-collision adversary: a signature key pair, the original forger's coins, a
uniformly guessed query position, tapes of hash keys and signing coins. -/
structure TargetCollisionCoins (PK SK R K Rnd : Type*) (Q : ℕ) where
  /-- The independently generated public verification key. -/
  publicKey : PK
  /-- The matching secret signing key. -/
  secretKey : SK
  /-- The original forger's coins. -/
  adversary : R
  /-- The uniformly guessed signing-query position. -/
  guess : Fin Q
  /-- The fresh hash key assigned to each possible query position. -/
  hashTape : Fin Q → K
  /-- One signing-randomness value for each possible query position. -/
  signingTape : Fin Q → Rnd

/-- The deterministic signing oracle used by the target-collision reduction. -/
def targetSigner {T SK S K X Rnd : Type*} [Inhabited K] [Inhabited Rnd]
    (H : K → X → T) (signR : SK → K × T → Rnd → S) (sk : SK)
    {Q : ℕ} (hashTape : Fin Q → K) (signingTape : Fin Q → Rnd) (i : ℕ) (message : X) : S × K :=
  let k := tapeGet hashTape i
  (signR sk (k, H k message) (tapeGet signingTape i), k)

/-- The target-collision adversary from Theorem 13.2. Before seeing the challenge key it commits to
the message at a uniformly guessed signing-query position. After receiving the challenge key it
replays the forger with that key substituted at the guessed position and outputs the forged
message. -/
noncomputable def targetCollisionAdversary {T PK SK S K X R Rnd : Type*}
    [Fintype K] [Nonempty K] [Inhabited K] [Fintype Rnd] [Nonempty Rnd] [Inhabited Rnd]
    [Inhabited X]
    (Sg : SigScheme (K × T) PK SK S) (H : HashFamily K X T) (Q : ℕ) [NeZero Q]
    (A : SigForger X PK (S × K) R) (signR : SK → K × T → Rnd → S) :
    TCRAdversary K X (TargetCollisionCoins PK SK R K Rnd Q) where
  coins := Sg.gen.bind fun keys => A.coins.bind fun r =>
    (U (Fin Q)).bind fun guess => (U (Fin Q → K)).bind fun hashTape =>
      (U (Fin Q → Rnd)).map fun signingTape =>
        ⟨keys.1, keys.2, r, guess, hashTape, signingTape⟩
  commit coins :=
    let signer := targetSigner H.hash signR coins.secretKey coins.hashTape coins.signingTape
    (OracleComp.queryAt signer 0 (A.forge coins.publicKey coins.adversary) coins.guess.val).getD
      default
  find challenge coins :=
    let hashTape := Function.update coins.hashTape coins.guess challenge
    let signer := targetSigner H.hash signR coins.secretKey hashTape coins.signingTape
    (OracleComp.runStateful signer 0 (A.forge coins.publicKey coins.adversary)).1.1

/-- The concrete security claim for target-collision-resistant hash-and-sign. The hash and signer
coins are uniform finite tapes. A zero-query forger has no target-collision loss; for every positive
`Q`, the bound names the explicit signature and TCR reductions above. -/
def TargetCollisionSecurity : Prop :=
  ∀ {T PK SK S K X R Rnd : Type*} [DecidableEq T] [DecidableEq K] [DecidableEq X]
    [Fintype K] [Nonempty K] [Inhabited K] [Fintype Rnd] [Nonempty Rnd] [Inhabited Rnd]
    [Inhabited X] [Inhabited T] [Inhabited S]
    (Sg : SigScheme (K × T) PK SK S) (H : HashFamily K X T)
    (A : SigForger X PK (S × K) R) (signR : SK → K × T → Rnd → S),
    H.gen = U K →
    (∀ sk message, Sg.sign sk message = (U Rnd).map (signR sk message)) →
    (A.QueryBounded 0 →
      sigAdvantage (targetCollisionScheme Sg H) A ≤
        sigAdvantage Sg (targetSignatureReduction H 0 A)) ∧
    (∀ (Q : ℕ) [NeZero Q], A.QueryBounded Q →
      sigAdvantage (targetCollisionScheme Sg H) A ≤
        sigAdvantage Sg (targetSignatureReduction H Q A) +
          (Q : ℝ) * tcrAdvantage H (targetCollisionAdversary Sg H Q A signR))

/-- **Concrete hash-and-sign reduction bounds.** Suppose signing is a deterministic function of a
finite uniform coin, and the forger makes at most `Q` signing queries. For the one-key construction,
the forgery advantage is at most the sum of the advantages of `collisionSignatureReduction` and
`collisionFinder`, whose signing-coin tape has length `Q`. For the fresh-key construction, assume
also that the hash keys are uniform. At zero queries its advantage is at most that of
`targetSignatureReduction`; for positive `Q`, it is at most that advantage plus `Q` times the
advantage of `targetCollisionAdversary`.

These are concrete bounds for the elementary wrappers of Boneh and Shoup, Theorems 13.1 and 13.2;
they do not state the asymptotic security conclusion. -/
theorem_wanted hashAndSign_secure : CollisionSecurity ∧ TargetCollisionSecurity

end Cslib.Crypto.Signatures.HashAndSign
