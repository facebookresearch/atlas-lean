/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.ChainCover
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Word-RAM instruction bound for the matching reduction on finite posets -/

namespace Cslib.Algorithms.Lean.ChainCover

open BipartiteMatching Cslib.Computability.Machines.WordRAM

open Classical in
/-- **Chain cover and antichain in $O(n^{5/2})$ word-RAM instructions.** One finite program
and natural constants `b, C` work for every finite poset enumerated by `x`, including the
empty one. Input is `n` followed by the row-major comparability matrix: entry `(i,j)` is
one if `x i < x j`, zero otherwise. For `m` input words use `w = ⌊log₂ (m+1)⌋ + b + 1`
bits per word and `2^w` addressable cells. Starting with the other cells, registers and
counter zero, the program halts after at most `C (n+1)² (⌊√n⌋+1)` successful instructions.

The first three blocks of `n` cells hold chain labels, antichain membership bits, and the
Hopcroft–Karp right-to-left partners (zero for unmatched, one plus the index otherwise).
Two labels agree exactly for elements in a common chain obtained by merging the matched
pairs. The bits select the elements missed on both sides by `hopcroftKarpCover`. These
are a minimum chain cover and a maximum antichain by `chainCoverViaMatching` and
`hopcroftKarpCover_spec`. The matching specifies the result of Hopcroft–Karp, not the
cost of evaluating the reference Lean definitions.

Source: ATLAS, *Minimum chain cover and maximum antichain by bipartite matching*, final
sentence. The word layout and output conventions specify the target here.

Source: J. E. Hopcroft and R. M. Karp, *An $n^{5/2}$ Algorithm for Maximum Matchings in
Bipartite Graphs*, SIAM Journal on Computing 2(4), 1973 (not read; unverified). -/
public theorem_wanted chainCover_wordRAM :
    ∃ (program : List Instruction) (b C : ℕ),
      let w := fun m : ℕ => Nat.log2 (m + 1) + b + 1
      let S := fun m => 2 ^ w m
      ∀ (n : ℕ) (α : Type*) [order : PartialOrder α] (x : Fin n ≃ α),
        let m := n * n + 1
        let input : Fin m → BitVec (w m) := Fin.cons (BitVec.ofNat (w m) n) fun k =>
          let ij : Fin n × Fin n := finProdFinEquiv.symm k
          if x ij.1 < x ij.2 then 1 else 0
        let mate := hopcroftKarp (strictAdj x)
        let chains := mergedChains x (pairs mate)
        let anti := uncovered x (hopcroftKarpCover (strictAdj x))
        ∃ (t : ℕ) (s : State (w m) (S m)) (label flag partner : Fin n → Fin (S m)),
          RunsIn program w S input t s ∧ t ≤ C * (n + 1) ^ 2 * (Nat.sqrt n + 1) ∧
          (∀ i, (label i).val = i.val ∧ (flag i).val = n + i.val ∧
            (partner i).val = 2 * n + i.val ∧
            (s.mem (flag i)).toNat = (if x i ∈ anti then 1 else 0) ∧
            (s.mem (partner i)).toNat = (mate i).elim 0 (fun j => j.val + 1)) ∧
          ∀ i j, s.mem (label i) = s.mem (label j) ↔ ∃ c ∈ chains, x i ∈ c ∧ x j ∈ c

end Cslib.Algorithms.Lean.ChainCover
