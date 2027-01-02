/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Equivalence

namespace MathlibExt.GraphTheory.HamiltonianBook

example (G : SimpleGraph (Fin 1)) :
    G.IsPlanar ↔ BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2 :=
  planar_iff_book (SimpleGraph.IsHamiltonian.of_card_eq_one (by simp))

example (G : SimpleGraph (Fin 4)) (h : G.IsHamiltonian) (hp : G.IsPlanar) :
    BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2 :=
  (planar_iff_book h).mp hp

end MathlibExt.GraphTheory.HamiltonianBook
