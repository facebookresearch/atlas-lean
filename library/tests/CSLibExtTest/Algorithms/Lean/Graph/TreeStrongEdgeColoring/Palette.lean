/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring.Palette
meta import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring.Palette

/-! Proper edge coloring alone does not rule out two same-color edges joined by a third. -/

namespace Cslib.Algorithms.Lean.TreeStrongEdgeColoring.PaletteTests

open SimpleGraph

private abbrev path := fromRel fun x y : Fin 4 => x.val + 1 = y.val
private def c (e : Sym2 (Fin 4)) := if e = s(1,2) then 1 else 0

example : ¬ Strong path c := by
  intro strong
  have eq := strong 1 0 2 3 (by decide) (by decide) (.inr (by decide)) (by decide)
  exact (by decide : s((1 : Fin 4),0) ≠ s(2,3)) eq

private def check : IO Unit := do
  unless starBound path == 3 && starBound (⊥ : SimpleGraph (Fin 0)) == 0 &&
      starBound (⊥ : SimpleGraph (Fin 4)) == 0 do throw (IO.userError "path or edgeless bound")

#eval check

end Cslib.Algorithms.Lean.TreeStrongEdgeColoring.PaletteTests
