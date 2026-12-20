/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.Classes

/-!
# Inclusions of CLP in P, of CLP in CZPLP and of CZPLP in ZPP

The inclusions $\mathsf{CLP} \subseteq \mathsf{P}$ and
$\mathsf{CLP} \subseteq \mathsf{CZPLP} \subseteq \mathsf{ZPP}$ for the catalytic classes, defined
on CSLib's multi-tape Turing machines in `CSLibExt.Computability.Complexity.CatalyticLogspace`,
where $\mathsf{CLP} \subseteq \mathsf{CL}$ is proved (`Cslib.Complexity.Catalytic.clp_subset_cl`).
Here $\mathsf{P}$ is the class `Cslib.Turing.MultiTapeTM.Classes.P` of languages decided in
polynomial time by multi-tape Turing machines, applied to the language
$\{x : L(x) = \mathrm{true}\}$ of a decision problem $L$, and
$\mathsf{ZPP} = \mathsf{RP} \cap \mathsf{coRP}$ is `Cslib.Complexity.Classes.ZPP`, whose
verifiers run in polynomial time on Mathlib's multi-stack Turing machines.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read): §1.2 before Theorem 1.2, and §1.3 (p. 555); Definitions 2.1, 2.3 and 2.4
(pp. 558–559).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CatalyticLogspaceWanted

open Cslib.Complexity.Catalytic Cslib.Complexity.Classes

/-- **CLP is contained in P.** For every decision problem $L$ in $\mathsf{CLP}$, its language
$\{x : L(x) = \mathrm{true}\}$ lies in the class $\mathrm{P}$ of languages decided in polynomial
time by multi-tape Turing machines: $\mathsf{CLP} \subseteq \mathsf{P}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), §1.2, before Theorem 1.2 (p. 555). -/
public theorem_wanted clp_subset_p : CLP ⊆ {L | langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.P}

/-- **CLP is contained in CZPLP.** Every decision problem in $\mathsf{CLP}$ lies in
$\mathsf{CZPLP}$: $\mathsf{CLP} \subseteq \mathsf{CZPLP}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), Definitions 2.1, 2.3 and 2.4 (pp. 558–559), for the classes.
The source does not state this inclusion separately. -/
public theorem_wanted clp_subset_czplp : CLP ⊆ CZPLP

/-- **CZPLP is contained in ZPP.** Every decision problem in $\mathsf{CZPLP}$ lies in
$\mathsf{ZPP} = \mathsf{RP} \cap \mathsf{coRP}$: $\mathsf{CZPLP} \subseteq \mathsf{ZPP}$. Here
$\mathsf{RP}$ and $\mathsf{coRP}$ are defined by verifiers that run in polynomial time on
Mathlib's multi-stack Turing machines, while $\mathsf{CZPLP}$ is defined on CSLib's multi-tape
Turing machines.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), §1.3, after Theorem 1.7 (p. 555). -/
public theorem_wanted czplp_subset_zpp : CZPLP ⊆ ZPP

end Cslib.CatalyticLogspaceWanted
