/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.IncompleteBreakpointGraph
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for incomplete multi-colour breakpoint graphs

The genomes of Fig. 1 of Kolmogorov, Raney, Paten and Pham (Ragout, Bioinformatics 30(12) (2014)),
with the blocks `1, …, 5` written `0, …, 4`: the circular reference genomes `+1 +2 +3 +4 +5`,
`+1 +3 +4 +5` and `+1 -4 -3 +5`, and the assembly `+1 | +2 +3 | +4 | +5` of four contigs. A signed
block `(b, true)` is `+b`, and the extremity `(b, true)` is the head of `b`.
-/

namespace DomainsTest.Biology.ComputationalBiology.IncompleteBreakpointGraph

open Domains.Biology.ComputationalBiology.IncompleteBreakpointGraph

@[expose] public section

def ref1 : Genome (Fin 5) :=
  [⟨[(0, true), (1, true), (2, true), (3, true), (4, true)], true⟩]

def ref2 : Genome (Fin 5) := [⟨[(0, true), (2, true), (3, true), (4, true)], true⟩]

def ref3 : Genome (Fin 5) := [⟨[(0, true), (3, false), (2, false), (4, true)], true⟩]

def asm : Genome (Fin 5) :=
  [⟨[(0, true)], false⟩, ⟨[(1, true), (2, true)], false⟩, ⟨[(3, true)], false⟩,
    ⟨[(4, true)], false⟩]

def refs : Fin 3 → Genome (Fin 5) := ![ref1, ref2, ref3]

/-! Two chromosomes, a linear one and a circular one, with reversed blocks at both ends. -/

def mixed : Genome (Fin 5) :=
  [⟨[(0, true), (1, false)], false⟩, ⟨[(2, false), (3, true), (4, false)], true⟩]

/-! Two genomes with a repeated block: `twice` has every block, and block `0` a second time;
`loop` has block `0` twice and no other block. -/

def twice : Genome (Fin 5) :=
  [⟨[(0, true), (1, true), (2, true), (3, true), (4, true), (0, false)], false⟩]

def loop : Genome (Fin 5) := [⟨[(0, true), (0, false)], false⟩]

/-! A circular chromosome of one block. -/

def single : Genome (Fin 5) := [⟨[(4, false)], true⟩]

/-! The ends of signed blocks. -/

example : leftEnd ((2 : Fin 5), true) = (2, false) := by decide
example : leftEnd ((2 : Fin 5), false) = (2, true) := by decide
example : rightEnd ((2 : Fin 5), true) = (2, true) := by decide
example : rightEnd ((2 : Fin 5), false) = (2, false) := by decide

/-! Adjacencies of chromosomes: the circular `+1 -4 -3 +5` closes with `{5^h, 1^t}`; read
linearly it does not. A circular chromosome of one block joins the head and the tail of its
block. -/

example :
    (⟨[(0, true), (3, false), (2, false), (4, true)], true⟩ : Chromosome (Fin 5)).adjacencies =
    [s((0, true), (3, true)), s((3, false), (2, true)), s((2, false), (4, false)),
      s((4, true), (0, false))] := by decide

example :
    (⟨[(0, true), (3, false), (2, false), (4, true)], false⟩ : Chromosome (Fin 5)).adjacencies =
    [s((0, true), (3, true)), s((3, false), (2, true)), s((2, false), (4, false))] := by decide

example : (⟨[(4, false)], true⟩ : Chromosome (Fin 5)).adjacencies = [s((4, false), (4, true))] := by
  decide

example : (⟨[(4, false)], false⟩ : Chromosome (Fin 5)).adjacencies = [] := by decide

example : (⟨[], true⟩ : Chromosome (Fin 5)).adjacencies = [] := by decide

/-! Ends of chromosomes. -/

example : (⟨[(1, false), (2, true), (3, false)], false⟩ : Chromosome (Fin 5)).ends =
    [(1, true), (3, false)] := by decide

example : (⟨[(1, true)], false⟩ : Chromosome (Fin 5)).ends = [(1, false), (1, true)] := by decide

example : (⟨[(1, true), (2, true)], true⟩ : Chromosome (Fin 5)).ends = [] := by decide

example : (⟨[], false⟩ : Chromosome (Fin 5)).ends = [] := by decide

/-! Blocks, adjacencies and ends of genomes. -/

example : asm.blocks = [0, 1, 2, 3, 4] := by decide
example : ref3.blocks = [0, 3, 2, 4] := by decide
example : mixed.blocks = [0, 1, 2, 3, 4] := by decide

example : asm.adjacencies = [s((1, true), (2, false))] := by decide

example : ref1.adjacencies =
    [s((0, true), (1, false)), s((1, true), (2, false)), s((2, true), (3, false)),
      s((3, true), (4, false)), s((4, true), (0, false))] := by decide

example : mixed.adjacencies =
    [s((0, true), (1, true)), s((2, false), (3, false)), s((3, true), (4, true)),
      s((4, false), (2, true))] := by decide

example : asm.ends =
    [(0, false), (0, true), (1, false), (2, true), (3, false), (3, true), (4, false),
      (4, true)] := by decide

example : mixed.ends = [(0, false), (1, false)] := by decide

example : ref1.ends = [] := by decide

/-! Which genomes contain every block once, and which are circular. -/

example : asm.ContainsEachOnce := by decide
example : ref1.ContainsEachOnce := by decide
example : mixed.ContainsEachOnce := by decide
example : ¬ ref2.ContainsEachOnce := by decide
example : ¬ twice.ContainsEachOnce := by decide

example : ref1.IsCircular := by decide
example : ¬ asm.IsCircular := by decide
example : ¬ mixed.IsCircular := by decide
example : ¬ Genome.IsCircular [⟨[(2, false), (3, true), (4, false)], true⟩,
    (⟨[(0, true), (1, false)], false⟩ : Chromosome (Fin 5))] := by decide

/-! Edges of one colour. -/

example : (adjGraph asm).Adj (1, true) (2, false) := by decide
example : (adjGraph asm).Adj (2, false) (1, true) := by decide
example : ¬ (adjGraph asm).Adj (1, true) (2, true) := by decide
example : ¬ (adjGraph asm).Adj (0, true) (1, false) := by decide
example : (adjGraph mixed).Adj (2, true) (4, false) := by decide
example : ¬ (adjGraph loop).Adj (0, true) (0, true) := by decide
example : ¬ (adjGraph asm).Adj (1, true) (1, false) := by decide
example : (adjGraph single).Adj (4, true) (4, false) := by decide

/-! The incomplete multi-colour breakpoint graph of Fig. 1, colour by colour. -/

example : (incompleteBreakpointGraph asm refs none).Adj (1, true) (2, false) := by decide
example : ¬ (incompleteBreakpointGraph asm refs none).Adj (0, true) (1, false) := by decide
example : (incompleteBreakpointGraph asm refs (some 0)).Adj (0, true) (1, false) := by decide
example : ¬ (incompleteBreakpointGraph asm refs (some 1)).Adj (0, true) (1, false) := by decide
example : (incompleteBreakpointGraph asm refs (some 1)).Adj (0, true) (2, false) := by decide
example : ¬ (incompleteBreakpointGraph asm refs (some 0)).Adj (0, true) (2, false) := by decide
example : (incompleteBreakpointGraph asm refs (some 2)).Adj (0, true) (3, true) := by decide
example : ¬ (incompleteBreakpointGraph asm refs (some 1)).Adj (0, true) (3, true) := by decide

/-! Filtered blocks: the assembly has every block once, the references at most once. -/

example : IsFiltered asm refs := by decide
example : ¬ IsFiltered ref2 refs := by decide
example : ¬ IsFiltered asm ![ref1, twice] := by decide
example : ¬ IsFiltered twice ![ref1] := by decide
example : IsFiltered asm ![[]] := by decide

/-! The partner map. In `twice`, `1^h` lies on two adjacencies, and `partner` takes the first. -/

example : partner ref3 (0, true) = (3, true) := by decide
example : partner ref3 (3, true) = (0, true) := by decide
example : partner ref1 (4, true) = (0, false) := by decide
example : partner ref1 (0, false) = (4, true) := by decide
example : partner asm (2, false) = (1, true) := by decide
example : partner asm (0, true) = (0, true) := by decide
example : partner loop (0, true) = (0, true) := by decide
example : partner twice (0, true) = (1, false) := by decide

/-! The theorems on the fixtures: the edges of the circular genome `ref1`, which has every block
once, form a perfect matching, the contig end `1^h` of Fig. 1 has no red edge, and `2^h` and
`3^t` are adjacent in `ref1` through `partner`. -/

example : (⊤ : (adjGraph ref1).Subgraph).IsPerfectMatching :=
  isPerfectMatching_top (by decide) (by decide)

example : ∀ w, ¬ (incompleteBreakpointGraph asm refs none).Adj (0, true) w :=
  (forall_not_adj_red_iff (by decide) _).2 (by decide)

example : (adjGraph ref1).Adj (1, true) (2, false) :=
  (adj_iff_partner (by decide)).2 ⟨by decide, by decide⟩

end

end DomainsTest.Biology.ComputationalBiology.IncompleteBreakpointGraph
