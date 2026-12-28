/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespanDefs
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling

/-!
# SAT reduces to PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|C_max`

`satDec_polyManyOneRed_unitPrecedenceParallelBatchingMakespan`: a polynomial-time many-one
reduction from SAT to unit-time parallel batching with precedence constraints and bounded batch
capacity `b < n`.

The instances of this problem are those of PRECEDENCE CONSTRAINED SCHEDULING, read with the
number of processors as the batch capacity, and the question is the same; the only new
requirement is `b < n`. The reduction first applies the library's reduction from SAT to
3-COLOR. A graph `H` on `n` vertices is then sent to a unit-time instance with bound `K = 3` and
batch capacity `b = 9n² + 3n + 1`. This is the clique construction of Lenstra and Rinnooy Kan,
applied to the graph whose `n`-cliques are the 3-colorings of `H`:

* a vertex job `(v, a)` for every vertex `v` and color `a < 3`;
* a pair job for every ordered pair of vertex jobs. It is an edge job, preceded by its two vertex
  jobs, when `(v, a)` and `(w, b)` are compatible: `v ≠ w`, and `a ≠ b` or `vw` is not an edge
  of `H`. Otherwise it is a dummy job that must run in the last batch;
* three blocks of filler jobs, pinned to the three batches, whose sizes leave room for exactly
  `n` vertex jobs in the first batch and `n² - n` edge jobs in the second.

There are exactly `3b` jobs, so every batch is full and `b < 3b` is the job count bound. In a
feasible schedule, the vertex jobs in the first batch form a set of `n` pairwise compatible
vertex jobs, that is, a 3-coloring. Malformed inputs are sent to an instance with batch capacity
`0`, a no-instance. The instance is emitted with bounded loops over unary counters.

Source:
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel batching problems".
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan

open BitstringEncoding (bitDecode_bitEncode)
open PrecedenceConstrainedScheduling
  (exists_polyManyOneRed_threeSlots precedenceConstrainedSchedulingDec)

/-- **SAT reduces to PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|C_max`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (reduction from
`P|prec;p_i=1|C_max`, Ullman 1975). -/
public theorem satDec_polyManyOneRed_unitPrecedenceParallelBatchingMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitPrecedenceParallelBatchingMakespanDec
    := by
  obtain ⟨f, hf, h⟩ := exists_polyManyOneRed_threeSlots
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨hsat, i, hi, hshape⟩ := h x
  simp only [hsat, hi, precedenceConstrainedSchedulingDec,
    unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode]
  apply decide_eq_decide.mpr
  -- A well-formed output cannot have zero processors, so it has exactly `3b` jobs.
  refine and_congr_left' ⟨fun hw => ⟨hw, ?_⟩, fun hw => hw.1⟩
  have hpos := hw.2.1
  rcases hshape with hz | ⟨_, hlen, _⟩ <;> omega

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan
