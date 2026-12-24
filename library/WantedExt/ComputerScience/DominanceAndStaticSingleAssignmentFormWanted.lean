/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.StaticSingleAssignment

/-!
# The dominator tree

The immediate-dominator and tree results for a reachable control-flow graph.

## References

* Fabrice Rastello and Florent Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer,
  2022; public draft of 8 June 2018, Section 2.3.
* Matthias Braun, Sebastian Buchwald, Sebastian Hack, Roland Leißa, Christoph Mallon, and
  Andreas Zwinkau, "Simple and Efficient Construction of Static Single Assignment Form",
  CC 2013, Section 4.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.SSA

universe u v w

namespace Program

/-- **Existence and uniqueness of immediate dominators.** In a control-flow graph in which every
block is reachable from the entry, every block other than the entry has a unique immediate
dominator.

Source: M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and efficient
construction of static single assignment form", CC 2013, LNCS 7791, Section 4; F. Rastello and
F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022, Section 2.3. -/
theorem_wanted existsUnique_immediatelyDominates
    {Block : Type u} {Name : Type v} {Variable : Type w}
    (P : Program Block Name Variable) (block : Block) (hne : block ≠ P.entry) :
    ∃! immediate, P.ImmediatelyDominates immediate block

/-- **Dominance is ancestry in the dominator tree.** A block `first` dominates `second` exactly
when `second` is reachable from `first` by zero or more immediate-dominator edges.

Source: M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and efficient
construction of static single assignment form", CC 2013, LNCS 7791, Section 4; F. Rastello and
F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022, Section 2.3. -/
theorem_wanted dominates_iff_reflTransGen_immediatelyDominates
    {Block : Type u} {Name : Type v} {Variable : Type w}
    (P : Program Block Name Variable) (first second : Block) :
    P.Dominates first second ↔ Relation.ReflTransGen P.ImmediatelyDominates first second

end Program

end Cslib.StaticAnalysis.SSA
