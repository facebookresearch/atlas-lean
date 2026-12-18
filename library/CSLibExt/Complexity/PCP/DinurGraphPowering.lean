/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap

@[expose] public section

set_option autoImplicit false

namespace DinurGraphPowering

open MathlibExt.Combinatorics

/-- **Constraint graph.** A `d`-regular constraint multigraph on `V` with alphabet `S`: a rotation
map `graph` with ports `Fin d`, and for each port `e` a relation `constraint e a b` between the
labels `a` of `e.1` and `b` of `(graph.rot e).1`, with
`constraint e a b ↔ constraint (graph.rot e) b a`. -/
structure ConstraintGraph (V : Type*) (d : ℕ) (S : Type*) where
  graph : RotationMap V (Fin d)
  constraint : V × Fin d → S → S → Prop
  constraint_reverse : ∀ (e : V × Fin d) (a b : S),
    constraint e a b ↔ constraint (graph.rot e) b a

end DinurGraphPowering
