/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.PQTreeSearch
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted

/-!
# Complexity of PQ-tree search for gene clusters

The bit model is for the decision language, the arithmetic model for the explicit DP bounds.
In particular, polynomial time on exponentially padded strings alone would not specify the
base of the exponential in a RAM instruction count.
-/

@[expose] public section

namespace Cslib.Bioinformatics.PQTreeSearch

open MetaMathlibExt.Complexity.KeyTheorems.Parameterized (FPT)

/-- **Hardness and degree-parameterized search for a PQ-tree.** Match a reordered tree
frontier to a contiguous part of the genome, allowing up to `dT` leaf and `dS` letter
omissions. P-nodes allow arbitrary permutations of their children, Q-nodes only the given
order and its reverse. The decision problem with a table of allowed letter-label pairs is
NP-hard under polynomial-time many-one reductions.

One unit-cost arithmetic RAM program must tabulate the best score for each subtree, start
and exact deletion counts, and return a maximizing alignment (or report infeasibility).
Scores add over paired symbols and subtract the charges for deleted symbols; a missing
substitution score forbids that pair. Write `m` for the leaf count, `n` for the genome
length, `p` and `q` for the counts of P- and Q-nodes and `γ` for maximum arity. With
`d = 1 + min dT m` and `e = 1 + min dS n` deletion counts including zero, the bounds are
`O(n γ d² e² (p 2^γ + q))` instructions and `O(d e (m n + 2^γ))` words. More precisely,
use `n + 1` start gaps and replace `γ` and `p 2^γ + q` by at least one, to include an empty
genome or a single leaf.

The same program must also meet the `O*(2^γ)` time bound, with polynomial factor
`(m + n + 1)^7` (including for Boolean compatibility).
On bitstrings, the language accepting feasible instances of degree at most the supplied
parameter is fixed-parameter tractable; malformed inputs are rejected.

Source: ATLAS `af_7169c606ca6d80a4ea8720c1`, Theorem, items 1–2 and the FPT consequence,
and Expansion, Algorithm. The page attributes these targets to G. R. Zimerman, D. Svetlitsky,
M. Zehavi and M. Ziv-Ukelson, *Approximate Search for Known Gene Clusters in New Genomes
Using PQ-Trees*, arXiv:2007.03589 (2020), NP-hardness theorem, main algorithm running-time
lemma and FPT theorem (not read; unverified). The machine and boundary conventions are ours. -/
theorem_wanted search_npHard_dp_and_fpt :
    Complexity.NPHard (search fun _ => True) ∧
    (∃ (code : List Computability.RealExpRAM.Instruction) (C : ℕ), ∀ (I : Input) (σ : Scoring),
      let m := I.tree.leaves.length
      let n := I.genome.length
      let p := I.tree.nodes.countP (fun u => u.record.1 == 1)
      let q := I.tree.nodes.countP (fun u => u.record.1 == 2)
      let γ := I.tree.degree
      let d := min I.dT m + 1
      let e := min I.dS n + 1
      let time := (n + 1) * max 1 γ * d ^ 2 * e ^ 2 * max 1 (p * 2 ^ γ + q)
      let space := d * e * (m * (n + 1) + 2 ^ γ)
      I.SolvedBy σ code (C * min time (2 ^ γ * (m + n + 1) ^ 7)) (C * space)) ∧
    FPT (fun bits k => search (· ≤ k) bits)

end Cslib.Bioinformatics.PQTreeSearch
