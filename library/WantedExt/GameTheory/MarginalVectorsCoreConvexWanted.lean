/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BondarevaShapley

@[expose] public section

open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

namespace MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted

/-- A normalized transferable-utility game on a finite nonempty player set is convex if
the marginal vector of every arrival order is a core allocation. An arrival order `σ`
enumerates the players by `Fin (Fintype.card Player)`; the predecessors of `i` are the players
`j` with `σ.symm j < σ.symm i`. Normalization is bundled in `CoopGame.empty`. Convexity means
supermodularity of the characteristic function on all coalitions.

Source: Hans Peters, *Game Theory: A Multi-Leveled Approach*, second edition, Springer (2015),
chapter 18, §18.2, Definition 18.4 and the proof of Theorem 18.6(b), pp. 329–331,
https://doi.org/10.1007/978-3-662-46950-7_18. -/
theorem_wanted convex_of_marginal_vectors_mem_core
    {Player : Type*} [Fintype Player] [Nonempty Player] [DecidableEq Player]
    (v : CoopGame Player)
    (hcore : ∀ σ : Fin (Fintype.card Player) ≃ Player,
      IsCoreAllocation v (fun i =>
        v.charFun (insert i {j | σ.symm j < σ.symm i}) -
          v.charFun {j | σ.symm j < σ.symm i})) :
    ∀ S T : Set Player,
      v.charFun S + v.charFun T ≤ v.charFun (S ∪ T) + v.charFun (S ∩ T)

end MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted
