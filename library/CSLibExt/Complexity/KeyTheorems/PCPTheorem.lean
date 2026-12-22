/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The PCP theorem: NP = PCP(O(log n), O(1))

Source:
S. Arora, C. Lund, R. Motwani, M. Sudan, and M. Szegedy, "Proof verification and the hardness
of approximation problems", Journal of the ACM 45 (1998), 501-555 (FOCS 1992); S. Arora and S.
Safra, "Probabilistic checking of proofs: a new characterization of NP", Journal of the ACM 45
(1998), 70-122. The proof of NP ⊆ PCP follows I. Dinur, The PCP theorem by gap amplification,
ECCC TR05-046, Revision 1 (2005), Theorem 4.1 and Corollary 4.2.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Nat.Log
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.PCPTheorem.DinurAmplify

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# The PCP theorem: NP = PCP(O(log n), O(1))

Every `NP` language has a probabilistically checkable proof using `O(log n)` random bits and
`O(1)` queries to the proof: `NP = PCP(O(log n), O(1))`. `PCP` is the non-adaptive verifier
definition of the shared file; the randomness coefficient and the query constant are
existentially quantified per language, as in the cited theorems: the class is the union over
constants.

The proof follows Dinur's combinatorial gap-amplification framework (JACM 2007):

* `PCP(O(log n), O(1)) ⊆ NP` (`Cslib.Complexity.PCPTheorem.pcp_subset_np`): an NP witness lists
  the `q`-bit answer block for each of the `2 ^ (c * Nat.log 2 (n + 1))` random strings, and a
  polynomial-time verifier checks pairwise query consistency and the `2 / 3` acceptance threshold.
* `NP ⊆ PCP(O(log n), O(1))`: `3-COLOR` (`Cslib.Complexity.Karp.col3Dec`) is NP-hard under
  polynomial-time many-one reductions (`col3Dec_npHard`), `PCP(O(log n), O(1))` is closed under
  such reductions (`pcp_of_polyManyOneRed`), and `col3Dec ∈ PCP(O(log n), O(1))`
  (`col3Dec_mem_pcp`) via `O(log n)` rounds of expander preprocessing, graph powering, and
  Hadamard alphabet reduction.

## References

* [I. Dinur, *The PCP theorem by gap amplification* (Theorem 4.1, Corollary 4.2)][dinur2005pcp]: the
  proof of NP ⊆ PCP followed here; the inclusion PCP ⊆ NP is not taken from it.
-/

/-- **The PCP theorem: NP = PCP(O(log n), O(1)).** A decision problem belongs to NP if and only
if, for some natural numbers $c$ and $q$, it belongs to $\mathrm{PCP}(r, s)$, where the
randomness bound is $r(n) = c \lfloor \log_2(n + 1) \rfloor$ and the query bound is the constant
function $s(n) = q$.

Source: S. Arora, C. Lund, R. Motwani, M.
Sudan, and M. Szegedy, "Proof verification and the hardness of approximation problems",
Journal of the ACM 45 (1998), 501-555 (FOCS 1992); S. Arora and S. Safra, "Probabilistic
checking of proofs: a new characterization of NP", Journal of the ACM 45 (1998), 70-122. -/
public theorem pcp_theorem :
    MetaMathlibExt.ComplexityTheory.NP =
      {L : MetaMathlibExt.ComplexityTheory.DecisionProblem |
        ∃ c q, L ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q)} := by
  refine Set.Subset.antisymm ?_ Cslib.Complexity.PCPTheorem.pcp_subset_np
  intro L hL
  obtain ⟨c₀, q, hcol⟩ := Cslib.Complexity.PCPTheorem.col3Dec_mem_pcp
  obtain ⟨c, hc⟩ := Cslib.Complexity.PCPTheorem.pcp_of_polyManyOneRed
    (Cslib.Complexity.Karp.col3Dec_npHard L hL) hcol
  exact ⟨c, q, hc⟩

end MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem
