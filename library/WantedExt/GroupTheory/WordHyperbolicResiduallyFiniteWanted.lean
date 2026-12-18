/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Word-hyperbolic groups are residually finite
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import MathlibExt.GroupTheory.WordHyperbolicFourPoint
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.WordHyperbolicResiduallyFiniteWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-010-0115`), CC BY 4.0: Bestvina, Questions in Geometric
Group Theory (2004), Question 1.15 (PDF page 4): is every word-hyperbolic
group residually finite?
https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf -/

open Group (IsWordHyperbolic)

/-- Open question [AMR-010-0115]: is every word-hyperbolic group residually
finite? Stated as the universal implication over all groups. -/
def conjecture : Prop :=
  ∀ (G : Type*) [Group G], IsWordHyperbolic G → Group.ResiduallyFinite G

/--
Claimed not to hold (unrefereed): The registered target is reported, unrefereed. The construction is AI-generated
and was worked through by A. Thom; an independent AI-assisted proof (Douglas-Mghirbi) exists.
Unrefereed. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: H. Sandhu, A. Thom, An example of a non-sofic hyperbolic group,
arXiv:2610.24836 (17 Oct 2026), Theorem A and Introduction, https://arxiv.org/abs/2610.24836; N.
Mghirbi, S. Douglas, Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive
characteristic, arXiv:2611.04599 (independent non-sofic hyperbolic example, Lean),
https://arxiv.org/abs/2611.04599. Moved from
`OpenConjectures/GroupTheory/WordHyperbolicResiduallyFinite`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.WordHyperbolicResiduallyFiniteWanted
