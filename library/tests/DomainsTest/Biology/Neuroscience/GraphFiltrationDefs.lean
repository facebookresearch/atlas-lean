/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.GraphFiltrationDefs

namespace WantedExt.Biology.GraphFiltrationWanted

/-- A pair whose weight exceeds the threshold is an edge of the binary network. -/
example : (binaryNetwork (fun _ : Sym2 (Fin 2) => (1 : ℝ)) 0).Adj 0 1 := by
  simp [binaryNetwork]

/-- A pair whose weight equals the threshold is not an edge, since the comparison is strict. -/
example : ¬ (binaryNetwork (fun _ : Sym2 (Fin 2) => (1 : ℝ)) 1).Adj 0 1 := by
  simp [binaryNetwork]

/-- Diagonal pairs are never edges, whatever their weight. -/
example : ¬ (binaryNetwork (fun _ : Sym2 (Fin 2) => (1 : ℝ)) 0).Adj 0 0 := by
  simp

/-- The empty set is not a face of a graph complex. -/
example : (∅ : Finset (Fin 2)) ∉ (graphComplex (⊥ : SimpleGraph (Fin 2))).faces := by
  simp [graphComplex]

/-- A single vertex is a face of the graph complex, even of the edgeless graph. -/
example : ({0} : Finset (Fin 2)) ∈ (graphComplex (⊥ : SimpleGraph (Fin 2))).faces := by
  simp [graphComplex]

end WantedExt.Biology.GraphFiltrationWanted
