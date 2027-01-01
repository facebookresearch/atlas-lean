/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.KeyAgreement
public import WantedExt.Complexity.KeyTheorems.FiveWorldsWanted

/-!
# Public-key encryption and key agreement from one-way functions

This module records the target statement for the open questions asking whether the existence of
one-way functions (`OWFExists`) implies the existence of public-key encryption (`PKExists`) or of
a two-party key-agreement protocol (`KeyAgreementExists`), all with security against non-uniform
families of polynomial-size flat Boolean circuits.

## References

* [R. Impagliazzo and S. Rudich, *Limits on the Provable Consequences of One-way Permutations*
  (Abstract, p. 1; §1, pp. 1–5; Table 1, p. 3; §2, p. 5)][impagliazzo1995limits]
* [R. Impagliazzo, *A Personal View of Average-Case Complexity*
  (§2, p. 3; §2.4–2.5, pp. 7–9)][impagliazzo1995average]
* [B. Barak and M. Mahmoody-Ghidary, *Merkle Puzzles are Optimal*
  (Abstract, p. 1; §1, Theorem 1.1, p. 2; §3, p. 3)][barak2008merkle]
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.KeyAgreement

open MetaMathlibExt.Complexity.KeyTheorems.FiveWorlds

/-- **Public-key encryption and key agreement from one-way functions.** Both of the following
implications hold, with security against non-uniform families of polynomial-size flat Boolean
circuits throughout:

1. If one-way functions exist (a uniformly polynomial-time computable family of functions on
   $n$-bit inputs with polynomially bounded output lengths whose inversion probability by every
   polynomial-size flat Boolean circuit family is negligible), then public-key encryption exists
   (polynomial-time key generation, encryption, and decryption on bitstrings with one-bit
   messages, exact decryption correctness, and negligible eavesdropping advantage for every
   polynomial-size flat Boolean circuit family).
2. If one-way functions exist, then a two-party key-agreement protocol exists (polynomial-time
   next-message and output-bit functions with polynomial coin, round, and message-length bounds,
   negligible disagreement probability $1 - \Pr[k_A = k_B]$, and negligible excess guessing
   probability $\Pr[E_n(\mathrm{tr}) = k_A] - 1/2$ for every polynomial-size flat Boolean circuit
   family $E_n$).

As of 19 September 1995 (Impagliazzo and Rudich, §1, p. 5) and 17 April 1995 (Impagliazzo, §2.4,
pp. 7–8), the cited manuscripts pose the question of basing public-key cryptography or key
agreement on one-way functions as open; this wanted statement records the affirmative conjunction
of both questions and neither asserts nor certifies their present status.

The source's claims beyond the statement above. Impagliazzo and Rudich (§1, pp. 2–5, and
Table 1, p. 3) show that no black-box or relativizing construction yields secret-key agreement
from one-way permutations, and note that a non-relativizing construction remains open (§1, p. 5).
Barak and Mahmoody-Ghidary (Abstract, p. 1, and Theorem 1.1, p. 2) show that in the random-oracle
or random-permutation model, for any two-party protocol using at most $n$ combined oracle queries
and attaining agreement probability at least $\rho$, an eavesdropper issuing $O((n/\delta)^2)$
oracle queries recovers Bob's output with probability at least $\rho - \delta$, ruling out
relativizing proofs of $\omega(n^2)$ security from one-way functions or one-way permutations.
Impagliazzo (§2.4–2.5, pp. 7–9) names the world with one-way functions and no public-key
cryptography Minicrypt and the world with public-key cryptography Cryptomania. The cited copies
are authors' manuscripts and an unrefereed arXiv preprint.

Source: [R. Impagliazzo and S. Rudich, *Limits on the Provable Consequences of One-way
Permutations* (Abstract, p. 1; §1, pp. 1–5; Table 1, p. 3; §2, p. 5)][impagliazzo1995limits],
conference version in *Proceedings of the 21st Annual ACM Symposium on Theory of Computing* (STOC
1989) (not read; unverified); [R. Impagliazzo, *A Personal View of Average-Case Complexity* (§2,
p. 3; §2.4–2.5, pp. 7–9)][impagliazzo1995average], conference version in *Proceedings of the 10th
Annual Structure in Complexity Theory Conference* (1995) (not read; unverified); [B. Barak and
M. Mahmoody-Ghidary, *Merkle Puzzles are Optimal* (Abstract, p. 1; §1, Theorem 1.1, p. 2; §3,
p. 3)][barak2008merkle], conference version in *Advances in Cryptology: CRYPTO 2009* (not read;
unverified). Departures defined here: the statement fixes non-uniform polynomial-size flat Boolean
circuit adversaries matching the five-worlds formulations of one-way functions and public-key
encryption, uses single-bit key agreement, and states the affirmative target of both questions
together as a conjunction. -/
public theorem_wanted publicKeyCryptography_from_oneWayFunctions_holds :
    (OWFExists → PKExists) ∧ (OWFExists → KeyAgreementExists)

end Cslib.Complexity.KeyAgreement
