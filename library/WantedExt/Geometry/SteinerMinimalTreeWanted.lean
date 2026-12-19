/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SteinerRatio

@[expose] public section

namespace WantedExt.Geometry.SteinerMinimalTreeWanted

open MathlibExt.Geometry.SteinerRatio

def steinerPoints (M W : Finset Plane) : Set Plane :=
  (W : Set Plane) \ (M : Set Plane)

def IsSteinerMinimalTree (M W : Finset Plane) (G : SimpleGraph W) : Prop :=
  M ⊆ W ∧ G.IsTree ∧ totalLength G = mstLength W ∧
    totalLength G = steinerLength M

/-- **Steiner minimal tree for planar terminals.** For a nonempty finite set `M` of points in
the Euclidean plane, the predicate `IsSteinerMinimalTree M W G` holds exactly when the finite
vertex set `W` contains `M`, `G` is a tree on `W`, `totalLength G = mstLength W`, and
`totalLength G = steinerLength M`. Thus the length is minimal over both the containing vertex
set and the tree on it. The vertices in `W \ M`, given by `steinerPoints M W`, are its Steiner
points. This declaration records a proposition equivalent to that predicate for the supplied
`W` and `G`.

Source: A. O. Ivanov and A. A. Tuzhilin,
[*Optimal Networks*](https://arxiv.org/pdf/1210.6228v1#page=4), §1.2.2, pp. 3–4,
specialised from a metric space to the Euclidean plane. -/
def_wanted isSteinerMinimalTree (M : Finset Plane) (hM : M.Nonempty)
    (W : Finset Plane) (G : SimpleGraph W) :
    { P : Prop // P ↔ IsSteinerMinimalTree M W G }

end WantedExt.Geometry.SteinerMinimalTreeWanted
