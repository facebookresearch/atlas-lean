/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Goldwasser-Sipser: private coins add no power to interactive proofs

Source:
S. Goldwasser and M. Sipser, "Private coins versus public coins in interactive proof systems",
Proceedings of the Eighteenth Annual ACM Symposium on Theory of Computing (STOC 1986),
59-68 (journal version in Advances in Computing Research 5 (1989), 73-90).
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.GoldwasserSipserDefs
import CSLibExt.Complexity.InteractiveProofs.PublicCoin.ToPrivate
import CSLibExt.Complexity.InteractiveProofs.PublicCoin.PSPACE

namespace MetaMathlibExt.Complexity.KeyTheorems.GoldwasserSipser

open Cslib.Complexity.Classes

/-!
# Goldwasser-Sipser: private coins add no power to interactive proofs

In the shared `IP` definition the prover never sees the verifier's coins (the transcript
contains verifier messages and prover replies only): those are *private* coins. In a
*public-coin* (Arthur-Merlin) protocol with polynomially many rounds, the prover sees the
verifier's coins at every round, but only the coins revealed so far: the total coin tape
is divided into one block of `chunk` fresh coins per round, the verifier's message in a
round depends only on the prefix revealed up to that round, and the prover in that round
sees only that prefix, never future coins. (Handing the prover the whole tape at once
would collapse the game toward one-round AM.) Goldwasser and Sipser showed the two
models coincide: `IP = AM` with polynomially many rounds, i.e. private coins add no power
to interactive proofs. (The one-round class of the shared file, `AM`, is the `k = 1` case;
the theorem needs polynomially many rounds.)

## Proof

* `PubIP ⊆ IP` (`Cslib.Complexity.InteractiveProofs.PublicCoin.pubIP_subset_IP`): a private-coin
  verifier sends the revealed coins along with each public-coin message.
* `IP ⊆ PubIP` (`Cslib.Complexity.InteractiveProofs.PublicCoin.ip_subset_pubIP`): through
  `IP ⊆ PSPACE`, the reduction of every problem in `PSPACE` to TQBF, and a public-coin form of
  Shamir's interactive proof for TQBF whose challenges are read from coin blocks that the prover
  sees only after replying.
-/

/-- **Goldwasser-Sipser: private coins add no power to interactive proofs.** The class
$\mathsf{IP}$ of decision problems with (private-coin) interactive proofs equals the class
$\mathsf{PubIP}$ of decision problems with public-coin interactive proofs with polynomially many
rounds.

Source: S.
Goldwasser and M. Sipser, "Private coins versus public coins in interactive proof systems",
Proceedings of the Eighteenth Annual ACM Symposium on Theory of Computing (STOC 1986),
59-68 (journal version in Advances in Computing Research 5 (1989), 73-90). -/
public theorem goldwasser_sipser :
    IP = PubIP :=
  Set.Subset.antisymm Cslib.Complexity.InteractiveProofs.PublicCoin.ip_subset_pubIP
    Cslib.Complexity.InteractiveProofs.PublicCoin.pubIP_subset_IP

end MetaMathlibExt.Complexity.KeyTheorems.GoldwasserSipser
