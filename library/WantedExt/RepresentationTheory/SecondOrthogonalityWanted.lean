/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Subgroup.Centralizer

namespace WantedExt.RepresentationTheory.SecondOrthogonalityWanted

open Classical in
/-- **Second orthogonality relation for characters.** Let $G$ be a finite group, and for each
isomorphism class $c$ of simple finite-dimensional complex representations of $G$ let $\chi_c$ be
its character. Let $g, h \in G$, and let $Z_g = \{x \in G : xg = gx\}$ be the centralizer of $g$.
Then, summing over all such classes $c$,
$$\sum_c \chi_c(g)\, \overline{\chi_c(h)} =
\begin{cases} |Z_g| & \text{if $g$ and $h$ are conjugate in $G$,} \\
0 & \text{otherwise.} \end{cases}$$

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
*Introduction to representation theory*, arXiv:0901.0827v5, Theorem 3.9 and the remark after its
proof, p. 38. -/
theorem_wanted secondOrthogonality (G : Type) [Group G] [Fintype G] (g h : G) :
  ∑ c : BurnsidePaqb.Irr G, BurnsidePaqb.Irr.charFun G c g *
      starRingEnd ℂ (BurnsidePaqb.Irr.charFun G c h) =
    if IsConj g h then (Fintype.card (Subgroup.centralizer {g}) : ℂ) else 0

end WantedExt.RepresentationTheory.SecondOrthogonalityWanted
