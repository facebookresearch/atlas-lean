/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Assembly

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Drawing

example : Drawn 2 312 4 (wire false 4 312) :=
  Or.inr (.seam false (.inl ⟨rfl, by unfold Horizontal; decide⟩))

example : Drawn 1 317 629 (wire true 317 629) :=
  Or.inl (.seam true (.inr ⟨1, by decide⟩))
