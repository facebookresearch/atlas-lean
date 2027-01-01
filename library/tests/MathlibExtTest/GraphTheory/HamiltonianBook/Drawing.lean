/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Drawing
import Mathlib.Data.Fintype.EquivFin

namespace MathlibExt.GraphTheory.HamiltonianBook

-- Three positions admit no strictly alternating pair of edges.
example : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  apply planar_of_book
  refine ⟨Fin.val, Fin.val_injective, fun _ => 0, ?_⟩
  rintro _ _ ⟨v, w, x, y, _, _, _, _, _, _, h⟩
  omega

end MathlibExt.GraphTheory.HamiltonianBook
