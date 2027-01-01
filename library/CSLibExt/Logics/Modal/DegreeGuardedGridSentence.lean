/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.DegreeGuardedTransGrid

/-! # The degree-guarded grid sentence Γ -/

@[expose] public section

namespace Cslib.Modal

open MathlibExt.Logic.DegreeGuardedTransGridWanted

/-- **The degree-guarded grid sentence Γ.** In the frame language with binary relation $R$,
universally quantify $x,y,u,z$ and eight fresh witnesses in the following implication.
If $xRy$, $xRu$ and $uRz$, and the three witness groups give two successors of $x$,
four of $u$ and two of $z$, respectively, each group pairwise distinct, then $yRz$.
Equality occurs only in the within-group disequalities. The worlds $x,y,u,z$ may coincide.

Source: J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*, LICS 2012,
§VIII, p. 9 of the authors' copy (Γ); [J. Michaliszyn, J. Otop and P. Witkowski,
*Satisfiability vs. Finite Satisfiability in Elementary Modal Logics* (§§2–3, pp. 144–145,
degree abbreviation and Γ)][michaliszyn2012satisfiability]. -/
def degreeGuardedGridSentence : frameLanguage.Sentence :=
  let x : Fin 12 := 0
  let y : Fin 12 := 1
  let u : Fin 12 := 2
  let z : Fin 12 := 3
  let guard := frameRel x y ⊓ frameRel x u ⊓ frameRel u z ⊓
    degGe 2 x ![4, 5] ⊓ degGe 4 u ![6, 7, 8, 9] ⊓ degGe 2 z ![10, 11]
  (guard.imp (frameRel y z)).alls

end Cslib.Modal
