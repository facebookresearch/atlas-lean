/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Reduction
public import CSLibExt.Computability.Complexity.SpaceInclusions
public import CSLibExt.Computability.Complexity.Classes

/-!
# PSPACE-hardness of TQBF, given polynomial time of the reduction

Every decision problem in `Cslib.Complexity.Classes.PSPACE` is decided by the machine of a code
`c` within space `c₁ n^d + c₂` and time `A 2^(n^D) + B` (`mem_DSPACE_iff`,
`SpaceBoundedBy.exists_exponential_timeBoundedBy`, `Code.exists_code_isRelabelling`), and
`Machine.reduce c b` maps its instances to TQBF instances with the same answer
(`Machine.tqbfDec_reduce`). Hence, once every such map is polynomial-time computable
(`ReducePolyTime`), every PSPACE problem polynomial-time many-one reduces to TQBF
(`polyManyOneRed_tqbfDec_of_reducePolyTime`).

Source: L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time", STOC 1973,
1-9; S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009, Theorem 4.13;
M. Sipser, Introduction to the Theory of Computation, 3rd ed., 2013, Theorem 8.9.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF

open Cslib.Turing.MultiTapeTM Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

/-- **Polynomial time of the TQBF reductions.** For every number $k$ of work tapes, every code $c$
for machines with $k$ work tapes and all resource constants $b$, the reduction
$x \mapsto \mathrm{reduce}(c, b, x)$ is polynomial-time computable. -/
def ReducePolyTime : Prop :=
  ∀ (k : ℕ) (c : Code k) (b : Machine.Bounds),
    MetaMathlibExt.ComplexityTheory.IsPolyTime (Machine.reduce c b)

/-- **Every PSPACE decision problem has a correct reduction to TQBF.** For every decision problem
$L$ in PSPACE there are a number $k$, a code $c$ for machines with $k$ work tapes and resource
constants $b$ such that $L(x) = \mathrm{TQBF}(\mathrm{reduce}(c, b, x))$ for every bitstring $x$. -/
theorem exists_reduce_eq (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) (hL : L ∈ PSPACE) :
    ∃ (k : ℕ) (c : Code k) (b : Machine.Bounds), ∀ x, L x = tqbfDec (Machine.reduce c b x) := by
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
  obtain ⟨c₁, c₂, k, State, hS, tm, hdec, hs, -⟩ := mem_DSPACE_iff.mp hd
  obtain ⟨D, A, B, ht⟩ := hs.exists_exponential_timeBoundedBy hdec
  obtain ⟨c, e, -, he⟩ := Code.exists_code_isRelabelling tm
  refine ⟨k, c, ⟨c₁, c₂, d, A, B, D⟩, fun x => ?_⟩
  rw [Machine.tqbfDec_reduce c ⟨c₁, c₂, d, A, B, D⟩ (he.decides_iff.mpr hdec)
    (he.spaceBoundedBy_iff.mpr hs) (he.timeBoundedBy_iff.mpr ht) x]
  unfold _root_.Turing.MultiTapeTM.indicator
  cases h : L x <;> simp [langOf, h]

/-- **TQBF is PSPACE-hard, given polynomial time of the reductions.** If every reduction
$\mathrm{reduce}(c, b)$ is polynomial-time computable, then every decision problem in PSPACE has a
polynomial-time many-one reduction to TQBF. -/
theorem polyManyOneRed_tqbfDec_of_reducePolyTime (hpoly : ReducePolyTime) :
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L tqbfDec := by
  intro L hL
  obtain ⟨k, c, b, h⟩ := exists_reduce_eq L hL
  exact ⟨Machine.reduce c b, hpoly k c b, h⟩

end Cslib.Complexity.TQBF
