/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.MECWordRAM
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance

/-!
# The complexity dichotomy for the sigma-k double distance

A genome on a fixed alphabet is represented by the matching of its gene extremities.
Unmatched extremities are telomeres. The duplicated input has two indexed copies of each
family; its labeling is fixed while choosing either matching on each lifted adjacency
square of the singular genome. In particular, the choices are **per adjacency**, not per
gene: switching one adjacency of a circular chromosome can concatenate its two copies.
Both copies of a singular telomere remain unmatched in the doubled genome.

Cunha, Lopes, Souza, Bohnenkämper, Braga and Stoye, *Closing the Complexity Gap of the
Double Distance Problem*, IEEE Transactions on Computational Biology and Bioinformatics 22
(2025), 2194–2205, doi:10.1109/tcbbio.2025.3590588; arXiv:2411.01691, Sections 2–5.
The decision problem has a bound on **twice** the distance, so half-integral values at
finite cutoffs are preserved.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)

/-- **The σ_2 distance is the breakpoint distance, and the σ_k distance is nonincreasing in
$k$.** Let $A$ and $B$ be genomes on the same $N$ genes: simple graphs on the $2N$ extremities
`Fin (2 * N)` in which each extremity lies in at most one adjacency. Let $c_i$ and $p_j$ be the
numbers of cycles of length $i$ and of paths of length $j$ in their breakpoint graph, let
$\sigma_k = c_2 + c_4 + \dots + c_k + \frac12 (p_0 + p_2 + \dots + p_{k-2})$ for even $k \ge 2$,
let $\sigma_\infty$ be the total number of cycles plus half the number of paths of even length
(`twiceScore k A B` is $2\sigma_k$), and let $d_k(A, B) = N - \sigma_k$ be their σ_k distance.
Then:

1. $d_2(A, B) = N - |\mathcal A(A) \cap \mathcal A(B)| -
   \frac12 |\mathcal T(A) \cap \mathcal T(B)|$, the breakpoint distance, where
   $\mathcal A(A) \cap \mathcal A(B)$ is the set of adjacencies of both genomes and
   $\mathcal T(A) \cap \mathcal T(B)$ is the set of extremities that are telomeres of both;
2. $d_{k'}(A, B) \le d_k(A, B)$ for all even $k$ and $k'$ with $2 \le k \le k'$;
3. $d_\infty(A, B) \le d_k(A, B)$ for every even $k \ge 2$.

All three are stated for twice the distances, $2N - 2\sigma_k$, as integers; the finite cutoff
`.finite r` is $k = 2(r + 1)$.

Source: [L. Cunha, T. Lopes, U. Souza, L. Bohnenkämper, M. D. V. Braga and J. Stoye, *Closing the
complexity gap of the double distance problem* (§2.1, p. 4)][cunha2025closing]. -/
public theorem_wanted sigmaKDistance_breakpoint_and_antitone {N : ℕ}
    (A B : SimpleGraph (Fin (2 * N))) (hA : IsGenome A) (hB : IsGenome B) :
    2 * (N : ℤ) - twiceScore (.finite 0) A B =
        2 * (N : ℤ) - 2 * (Nat.card (A ⊓ B).edgeSet : ℤ) -
          (Nat.card {v // IsTelomere A v ∧ IsTelomere B v} : ℤ) ∧
      (∀ r r' : ℕ, r ≤ r' →
        2 * (N : ℤ) - twiceScore (.finite r') A B ≤ 2 * (N : ℤ) - twiceScore (.finite r) A B) ∧
      ∀ r : ℕ, 2 * (N : ℤ) - twiceScore .unbounded A B ≤ 2 * (N : ℤ) - twiceScore (.finite r) A B

open Classical in
/-- The threshold language over canonical bitstrings. Accept exactly well-formed inputs
with some resolution of cost at most the supplied bound. The bound is in half units.
Undecodable inputs, and those violating the requested layout, are rejected. -/
noncomputable def language (layout : Layout) (k : Cutoff) : Cslib.Complexity.DecisionProblem :=
  fun bits => match bitDecode (α := InstanceData × ℕ) bits with
    | none => false
    | some (i, bound) => decide (WellFormed layout i ∧
        ∃ choose, resolutionCost k i choose ≤ (bound : ℤ))

open Cslib.Computability.Machines.MECWordRAM in
/-- Read-only word-RAM input: the family count, the two adjacency-list lengths, and the
endpoints of the indexed singular or duplicated edge. Endpoint `0` or `1` selects its
first or second coordinate. Out-of-range reads return zero. The reused machine calls
these fields `rowCount` (families), `siteCount` and `depth` (list lengths), and `row`
and `allele` (the two lists' indexed edge endpoints). -/
def ramInput (i : InstanceData) : InputField → ℕ → ℕ → ℕ :=
  let a := i.2.1.toArray
  let b := i.2.2.toArray
  let endpoint (edges : Array (ℕ × ℕ)) (j p : ℕ) :=
    match edges[j]? with
    | none => 0
    | some e => if p = 0 then e.1 else if p = 1 then e.2 else 0
  fun field j p => match field with
    | .rowCount => familyCount i
    | .siteCount => a.size
    | .depth => b.size
    | .row => endpoint a j p
    | .allele => endpoint b j p

open Cslib.Computability.Machines.MECWordRAM in
/-- A fixed word-RAM program computes the optimal doubled distance in $O(n+1)$ steps on
valid inputs with $n$ families, using words of $\lfloor \log_2(4n+1) \rfloor + c$ bits and
random access to the two adjacency arrays. The output is register zero, and the program
must halt. This is not a linear-time assertion on the bit-level encoding of the decision
problem. -/
def HasLinearTimeAlgorithm (k : Cutoff) : Prop :=
  ∃ (program : List Instruction) (c C : ℕ), ∀ i, WellFormed .unrestricted i →
    let n := familyCount i
    let state := run (2 ^ (Nat.log2 (4 * n + 1) + c)) program (ramInput i) (C * (n + 1))
    state.halted = true ∧ IsOptimum k i (state.registers 0 : ℤ)

/-- **The linear-time cases.** For `k = 2, 4, 6`, the exact sigma-k double distance is
computable in linear time on a word RAM, with the linear bound measured in the number
of families of the valid singular/duplicated input pair. Cunha et al., arXiv:2411.01691,
Section 2.2, state linear time, citing the algorithms in their references 3 and 7.
That section does not specify a machine model or an input encoding, and does not prove
the particular word-RAM statement recorded here. -/
public theorem_wanted finite_small_linearTime (r : ℕ) (hr : r ≤ 2) :
    HasLinearTimeAlgorithm (.finite r)

/-- **The finite hard cases.** For each fixed even `k ≥ 8`, its threshold problem is
NP-complete when both input genomes are circular, when both are linear, and without a
layout restriction. Here `k = 2 * (r + 1)`. Source: Cunha et al., arXiv:2411.01691,
Theorems 1–2 and Corollary 1. -/
public theorem_wanted finite_large_npComplete (r : ℕ) (hr : 3 ≤ r) (layout : Layout) :
    Cslib.Complexity.NPComplete (language layout (.finite r))

/-- **The double-cut-and-join case.** Counting cycles and even paths of any length gives
an NP-complete threshold problem in both pure layouts and with no layout restriction.
Source: Cunha et al., arXiv:2411.01691, Section 5 and Theorem 3, including Tannier,
Zheng and Sankoff's antecedent for circular genomes (doi:10.1186/1471-2105-10-120). -/
public theorem_wanted unbounded_npComplete (layout : Layout) :
    Cslib.Complexity.NPComplete (language layout .unbounded)

end Cslib.Bioinformatics.SigmaKDoubleDistance
