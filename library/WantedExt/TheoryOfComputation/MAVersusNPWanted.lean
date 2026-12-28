/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

/-!
# Derandomizing Merlin–Arthur: MA versus NP

This file states the question whether every Merlin–Arthur language is in NP: the inclusion
$\mathsf{MA} \subseteq \mathsf{NP}$.
-/

public section

namespace Cslib.Complexity.MAVersusNPWanted

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- **Derandomizing Merlin–Arthur: MA versus NP.** Can Merlin–Arthur proof systems be derandomized
unconditionally? This target statement is the question whether every Merlin–Arthur language is in
NP, that is, whether $\mathsf{MA} \subseteq \mathsf{NP}$: whether Arthur's randomized
polynomial-time check of Merlin's single message can always be replaced by a deterministic check of
a polynomial-length certificate.

Here $\mathsf{MA}$ is `Cslib.Complexity.Classes.MA` and $\mathsf{NP}$ is
`MetaMathlibExt.ComplexityTheory.NP`, classes of decision problems on bitstrings.

Source: as stated on the repository page
[Derandomizing Merlin–Arthur: MA versus NP](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/arthur-merlin-and-merlin-arthur-classes/open-conjectures/ma-versus-np.md),
which credits the question to L. Babai (*Trading group theory for randomness*, STOC 1985), L. Babai
and S. Moran (J. Comput. System Sci. 36, 1988), R. Impagliazzo and A. Wigderson (STOC 1997),
A. R. Klivans and D. van Melkebeek (SIAM J. Comput. 31, 2002), R. Impagliazzo, V. Kabanets and
A. Wigderson (J. Comput. System Sci. 65, 2002), V. Kabanets and R. Impagliazzo
(Comput. Complexity 13, 2004) and S. Arora and B. Barak (*Computational Complexity: A Modern
Approach*, 2009) (not read; unverified). -/
public theorem_wanted ma_subset_np : MA ⊆ NP

end Cslib.Complexity.MAVersusNPWanted
