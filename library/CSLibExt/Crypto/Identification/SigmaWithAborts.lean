/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.Sigma

/-!
# Sigma protocols with aborts

A **Sigma protocol with aborts** for a relation `Rel : X → W → Prop` is a three-move protocol of
the shape of `SigmaProtocol` in which the prover may refuse to answer: holding `(x, w)` and coins
`k : K`, the prover sends the commitment `commit x w k : Cm`, receives a challenge `e : Ch`, and
replies with `respond x w k e : Option Z`, where `some z` is the response `z` and `none` is the
abort symbol `⊥`. An abort is the protocol's third message: the verifier, as a participant,
receives it, and `transcript` records it as `none`. The verification predicate `verify x a e z` is
applied only to an ordinary response `z`; it takes no `⊥`, and whether an aborted run counts as
accepted or rejected is left open.

* `SigmaProtocolWithAborts.CompleteUpToAborts`: every non-aborting answer of the honest prover on a
  statement–witness pair in the relation is accepted.
* `SigmaProtocolWithAborts.transcript`: the honest transcripts, with uniform coins and a uniform
  challenge; the response of an aborted run is `none`.
* `SigmaProtocolWithAborts.acceptedView`: for a fixed challenge `e`, the honest prover's output
  with the commitment of an aborted run erased: `some (a, z)` when the prover answers `z`, and
  `none` when it aborts. The abort probability is kept, as the mass of `none`; this is not the
  transcript law conditioned on not aborting.
* `SigmaProtocolWithAborts.NonAbortSpecialHVZK`: a simulator that receives the statement and the
  challenge outputs exactly the accepted view, for every challenge. The simulator is any function
  to distributions, with no efficiency condition.

Every Sigma protocol is a Sigma protocol with aborts that never aborts
(`SigmaProtocol.toWithAborts`). For it, completeness up to aborts is completeness
(`SigmaProtocol.completeUpToAborts_toWithAborts_iff`), and non-abort special honest-verifier zero
knowledge with the simulator `fun x e => (sim x e).map some` is special honest-verifier zero
knowledge with `sim` (`SigmaProtocol.nonAbortSpecialHVZK_toWithAborts_iff`).

## References

* [V. Lyubashevsky, *Fiat-Shamir With Aborts: Applications to Lattice and Factoring-Based
  Signatures* (§1.3, Fig. 1, p. 6; §3.1, Fig. 3, pp. 12–13)][lyubashevsky2009fiatshamir]:
  identification schemes in which the prover answers a uniform challenge with a response or `⊥`,
  and an honest prover who does not abort is always accepted.
* [M. Barbosa et al., *Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and
  Dilithium* (§2, pp. 6–7)][barbosa2023fixing], Cryptology ePrint Archive 2023/246:
  commit-challenge-response identification schemes whose response algorithm may output `⊥`, and
  the accepting honest-verifier zero knowledge of their Definition 1. The refereed version is
  [M. Barbosa et al., *Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and
  Dilithium*, CRYPTO 2023][barbosa2023fixingcrypto] (not read; unverified).
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][lyubashevsky2012lattice] (not read;
  unverified): credited, as Barbosa et al. (§1, p. 2) credit it, with the Fiat–Shamir with aborts
  paradigm.
-/

@[expose] public section

namespace Cslib.Crypto.Identification

/-- **A Sigma protocol with aborts** for the relation `Rel`: statements in `X`, witnesses in `W`,
prover coins in `K`, commitments in `Cm`, challenges in `Ch` and responses in `Z`. The prover sends
the commitment `commit x w k`, receives a challenge `e`, and replies with `respond x w k e`, which
is `some z` for the response `z` or `none` for the abort symbol `⊥`. An abort is sent to the
verifier as the third message. The verification predicate `verify x a e z` checks an ordinary
response `z` to the challenge `e` on the commitment `a`; it takes no `⊥`, and the structure does
not say whether an aborted run is accepted or rejected. As in `SigmaProtocol`, all of
the prover's randomness is the coins `k`, drawn before the commitment, and the challenge is drawn
uniformly when transcripts are sampled (`SigmaProtocolWithAborts.transcript`).

Source: [V. Lyubashevsky, *Fiat-Shamir With Aborts: Applications to Lattice and Factoring-Based
Signatures* (§1.3, Fig. 1, p. 6; §3.1, Fig. 3, pp. 12–13)][lyubashevsky2009fiatshamir] gives
identification schemes of this shape, with a uniform challenge from a challenge set and a reply
that is a response or `⊥`. [M. Barbosa et al., *Fixing and Mechanizing the Security Proof of
Fiat-Shamir with Aborts and Dilithium* (§2, pp. 6–7)][barbosa2023fixing] (Cryptology ePrint
Archive 2023/246; refereed version [CRYPTO 2023][barbosa2023fixingcrypto] (not read;
unverified)) describes commit-challenge-response identification schemes whose response algorithm
may output `⊥`, and (§1, p. 2) credits the Fiat–Shamir with aborts paradigm to Lyubashevsky
(2009) and to [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][lyubashevsky2012lattice]
(not read; unverified). The abstraction over an arbitrary relation, with the coins as the
prover's only randomness, is this definition's convention, the one of `SigmaProtocol`. -/
structure SigmaProtocolWithAborts (X W K Cm Ch Z : Type*) where
  /-- The relation: `w` is a witness for the statement `x`. -/
  Rel : X → W → Prop
  /-- The prover's first message, from the statement, the witness and its coins. -/
  commit : X → W → K → Cm
  /-- The prover's reply to the challenge: `some z` for the response `z`, `none` for an abort. -/
  respond : X → W → K → Ch → Option Z
  /-- The verifier's check of a response `z` to the challenge `e` on the commitment `a`. -/
  verify : X → Cm → Ch → Z → Bool

namespace SigmaProtocolWithAborts

variable {X W K Cm Ch Z : Type*} (P : SigmaProtocolWithAborts X W K Cm Ch Z)

/-- **Completeness up to aborts**: for every statement–witness pair in the relation, all prover
coins `k` and all challenges `e`, if the honest prover does not abort and answers `z`, then the
verifier accepts `z`. Runs in which the prover aborts are unconstrained, so in particular a prover
that always aborts is complete up to aborts.

Source: [V. Lyubashevsky, *Fiat-Shamir With Aborts: Applications to Lattice and Factoring-Based
Signatures* (§3.1, p. 12)][lyubashevsky2009fiatshamir] shows this property
for its lattice-based identification scheme: an honest prover who does not abort is always
accepted. The general definition for every Sigma protocol with aborts is this definition's
abstraction. -/
def CompleteUpToAborts : Prop :=
  ∀ x w, P.Rel x w → ∀ k e z, P.respond x w k e = some z → P.verify x (P.commit x w k) e z = true

section Transcripts

variable [Fintype K] [Nonempty K]

/-- **The distribution of honest transcripts** of a Sigma protocol with aborts: uniform prover
coins `k` and a uniform challenge `e`, output `(commit x w k, e, respond x w k e)`, whose last
entry is `none` for an aborted run. -/
noncomputable def transcript [Fintype Ch] [Nonempty Ch] (x : X) (w : W) :
    PMF (Cm × Ch × Option Z) :=
  (Cslib.Probability.PMF.uniformOfFintype (K × Ch)).map fun ke =>
    (P.commit x w ke.1, ke.2, P.respond x w ke.1 ke.2)

/-- **The accepted view** for the statement `x`, the witness `w` and a **fixed** challenge `e`:
the honest prover's output with uniform coins `k`, with the commitment of an aborted run erased.
It is `some (commit x w k, z)` when `respond x w k e = some z`, and `none` when the prover
aborts. The probability of aborting is kept, as the probability of `none`: the accepted view is
not the law of the transcript conditioned on not aborting. -/
noncomputable def acceptedView (x : X) (w : W) (e : Ch) : PMF (Option (Cm × Z)) :=
  (Cslib.Probability.PMF.uniformOfFintype K).map fun k =>
    (P.respond x w k e).map fun z => (P.commit x w k, z)

/-- **Non-abort special honest-verifier zero knowledge** with the simulator `sim`, which receives
the statement and a challenge `e` and outputs a commitment–response pair `some (a, z)` or the abort
symbol `none`: for every statement–witness pair in the relation and **every** challenge `e`, the
accepted view for `e` (the honest prover's output with the commitments of aborted runs erased)
equals `sim x e`. The equality is exact (perfect zero knowledge).

Source: [M. Barbosa et al., *Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts
and Dilithium* (§2, Definition 1, p. 7)][barbosa2023fixing] (Cryptology ePrint Archive
2023/246; refereed version [CRYPTO 2023][barbosa2023fixingcrypto] (not read; unverified))
defines accepting honest-verifier zero knowledge (acHVZK), in which a polynomial-time simulator
given only the public key outputs whole transcripts that are statistically close to honest
transcripts conditioned on not aborting. The form here, perfect and per challenge, with an aborted
run recorded as `none` and its commitment erased, is this definition's convention; the
per-challenge simulator is the one of `SigmaProtocol.SpecialHVZK`. Here `sim` is any function to
distributions: no efficiency condition is placed on it. -/
def NonAbortSpecialHVZK (sim : X → Ch → PMF (Option (Cm × Z))) : Prop :=
  ∀ x w, P.Rel x w → ∀ e, P.acceptedView x w e = sim x e

end Transcripts

end SigmaProtocolWithAborts

namespace SigmaProtocol

variable {X W K Cm Ch Z : Type*} (P : SigmaProtocol X W K Cm Ch Z)

/-- **A Sigma protocol as a Sigma protocol with aborts** that never aborts: the same relation,
commitment and verifier, and the reply `some (respond x w k e)`. -/
def toWithAborts : SigmaProtocolWithAborts X W K Cm Ch Z where
  Rel := P.Rel
  commit := P.commit
  respond x w k e := some (P.respond x w k e)
  verify := P.verify

/-- **Completeness up to aborts of a Sigma protocol that never aborts** is completeness. -/
theorem completeUpToAborts_toWithAborts_iff : P.toWithAborts.CompleteUpToAborts ↔ P.Complete := by
  constructor
  · intro h x w hw k e
    exact h x w hw k e _ rfl
  · rintro h x w hw k e z hz
    cases hz
    exact h x w hw k e

section Transcripts

variable [Fintype K] [Nonempty K]

/-- **The accepted view of a Sigma protocol that never aborts** is its honest commitment–response
distribution for the challenge `e`, each pair wrapped in `some`. -/
theorem acceptedView_toWithAborts (x : X) (w : W) (e : Ch) :
    P.toWithAborts.acceptedView x w e = (P.challengeTranscript x w e).map some := by
  rw [SigmaProtocolWithAborts.acceptedView, challengeTranscript, PMF.map_comp]
  rfl

/-- **Non-abort special HVZK of a Sigma protocol that never aborts** with the simulator
`fun x e => (sim x e).map some` is special honest-verifier zero knowledge with `sim`. -/
theorem nonAbortSpecialHVZK_toWithAborts_iff (sim : X → Ch → PMF (Cm × Z)) :
    P.toWithAborts.NonAbortSpecialHVZK (fun x e => (sim x e).map some) ↔ P.SpecialHVZK sim := by
  have hsome : ∀ (r : PMF (Cm × Z)) (a : Cm × Z), r.map some (some a) = r a := by
    intro r a
    rw [PMF.map_apply, tsum_eq_single a, ite_eq_left rfl]
    intro b hb
    exact ite_eq_right fun h => hb (Option.some_injective _ h).symm
  have hinj : ∀ p q : PMF (Cm × Z), p.map some = q.map some → p = q := by
    intro p q h
    ext a
    rw [← hsome p a, ← hsome q a, h]
  constructor
  · intro h x w hw e
    exact hinj _ _ (by rw [← acceptedView_toWithAborts]; exact h x w hw e)
  · intro h x w hw e
    rw [acceptedView_toWithAborts, h x w hw e]

end Transcripts

end SigmaProtocol

end Cslib.Crypto.Identification
