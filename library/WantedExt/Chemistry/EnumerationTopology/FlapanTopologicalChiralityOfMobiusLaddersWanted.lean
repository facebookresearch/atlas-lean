/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.SpatialGraphModels
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Flapan's topological chirality of Möbius ladders -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (R3)

/-- **Achiral with the loop preserved.** A polygonal embedding $f$ of the Möbius ladder $M_n$ is
topologically achiral with its loop preserved if some orientation-reversing homeomorphism $h$ of
$\mathbb{R}^3$, in the sense of isotopy to a reflection, maps the image of $f$ onto itself and
the image of the loop $v_0 v_1 \cdots v_{2n-1} v_0$ onto itself.

Source: E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283 (Introduction,
p. 272, and Theorem 2, p. 274), where the homeomorphism is an orientation-reversing
diffeomorphism of the three-sphere. -/
def IsAchiralLoopPreserved {n : ℕ} (f : SpatialGraph (mobiusLadder n)) : Prop :=
  ∃ h : R3 ≃ₜ R3, IsOrientationReversing h ∧ h '' f.image = f.image ∧
    h '' loopImage f = loopImage f

/-- **Flapan's topological chirality of Möbius ladders.** Let $M_n$ be the Möbius ladder on the
vertices $v_0, \dots, v_{2n-1}$, with the sides $v_i v_{i+1}$ of its loop and the rungs
$v_i v_{i+n}$, indices modulo $2n$. Then

1. $M_3$ is isomorphic to the complete bipartite graph $K_{3,3}$;
2. for every odd $n \ge 3$, no polygonal embedding of $M_n$ in $\mathbb{R}^3$ is topologically
   achiral with its loop preserved: no homeomorphism of $\mathbb{R}^3$ isotopic to a reflection
   maps the image of the embedding and the image of the loop onto themselves;
3. for every even $n \ge 4$, some polygonal embedding of $M_n$ is topologically achiral with its
   loop preserved.

Source: E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283
(Introduction, p. 272, for (1); Theorem 2, p. 274, for (2); §2, p. 275, for (3), with the loop
in a plane and the homeomorphism a reflection in that plane followed by a quarter turn). The
source states (2) for orientation-reversing diffeomorphisms of the three-sphere and any embedding.
The cited source does not state the form of (2) for homeomorphisms of $\mathbb{R}^3$ isotopic to a
reflection, or that the embedding in (3) can be taken polygonal; they are part of the target
statement to prove here. -/
public theorem_wanted flapan_mobius_ladder_chirality :
    Nonempty (SimpleGraph.Iso (mobiusLadder 3) (completeBipartiteGraph (Fin 3) (Fin 3))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n → ∀ f : SpatialGraph (mobiusLadder n),
      ¬ IsAchiralLoopPreserved f) ∧
    ∀ n : ℕ, 4 ≤ n → Even n → ∃ f : SpatialGraph (mobiusLadder n), IsAchiralLoopPreserved f

end WantedExt.Chemistry.EnumerationTopology
