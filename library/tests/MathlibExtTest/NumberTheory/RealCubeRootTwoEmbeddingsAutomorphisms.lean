/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealCubeRootTwoEmbeddingsAutomorphisms

open MetaMathlibExt IntermediateField
open scoped IntermediateField

example (t : ℝ) (h : t ^ 3 = 2) : ¬ Normal ℚ ℚ⟮t⟯ :=
  (real_cube_root_two_embeddings_automorphisms t h).2.2.2
