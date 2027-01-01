/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Galleries

/-! # Length across a change of label and shortening across a repeated label -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {X I : Type*} {F : Turns X I} {x y z : X} {i j : I}

example (c : F.Connected) (h : F.Acyclic) (a : F.step x i y) (b : F.step y j z)
    (hne : i ≠ j) : (c.tree h).dist x z = 2 :=
  c.dist_eq h (.cons a hne (.one b))

example (c : F.Connected) (h : F.Acyclic) (a : F.step x i y) (b : F.step y i z) :
    (c.tree h).dist x z ≤ 1 :=
  c.dist_le h ((Turns.Gallery.one b).fold_first a)

example (h : F.Acyclic) (a : F.step x i y) (b : F.step y j x) : i = j :=
  h.start (.one a) (.one (F.flip b))
