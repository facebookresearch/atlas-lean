/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# The Kropholler group

The group `G` is defined by generators `x, y, t` and the relators `baseRelators ∪ twistRelators`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted

open scoped commutatorElement

/-- **Base relators of the Kropholler group.** Let $F$ be the free group on $x, y$, viewed inside
the free group on $x, y, t$. The base relators are the elements $[[a, b], [c, d]]$ and $[a, b]^2$
for all $a, b, c, d \in F$.

These elements generate $F''(F')^2$ as a normal subgroup of $F$, so they are relators for
$K = F/F''(F')^2$. -/
def baseRelators : Set (FreeGroup (Fin 3)) :=
  FreeGroup.map Fin.castSucc ''
    ({w : FreeGroup (Fin 2) | ∃ a b c d : FreeGroup (Fin 2), w = ⁅⁅a, b⁆, ⁅c, d⁆⁆} ∪
      {w : FreeGroup (Fin 2) | ∃ a b : FreeGroup (Fin 2), w = ⁅a, b⁆ ^ 2})

/-- **Twist relators of the Kropholler group.** In the free group on $x, y, t$, the twist relators
are the two elements $t x t^{-1} y^{-1}$ and $t y t^{-1} (x y)^{-1}$; they encode the relations
$t x t^{-1} = y$ and $t y t^{-1} = x y$, so conjugation by $t$ acts as the automorphism
$\varphi \colon x \mapsto y,\ y \mapsto x y$. -/
def twistRelators : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹,
    FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹}

/-- **The Kropholler group.** The Kropholler group $G$ is the group with generators $x, y, t$ whose
relators are the base relators, namely $[[a, b], [c, d]]$ and $[a, b]^2$ for all $a, b, c, d$ in
the free group $F$ on $x, y$, together with the twist relators $t x t^{-1} y^{-1}$ and
$t y t^{-1} (x y)^{-1}$.

With $K = F/F''(F')^2$ and $\varphi$ the automorphism $x \mapsto y$, $y \mapsto x y$ of $K$, this is
the mapping torus of $\varphi$, that is, the semidirect product $K \rtimes \langle \varphi \rangle$
($\varphi$ has infinite order on $K$). -/
abbrev KrophollerGroup : Type :=
  PresentedGroup (baseRelators ∪ twistRelators)

end MathlibExt.GroupTheory.CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted
