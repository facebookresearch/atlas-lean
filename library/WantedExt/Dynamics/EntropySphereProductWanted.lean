/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.PNat.Notation

/-! # The sphere product in the zero-entropy example -/

@[expose] public section

namespace Dynamics.EntropyExample

/-- For a positive integer $q$, the space $X_q = S^1 \times (S^2)^{q+1}$ is the product of
one unit circle in $\mathbb R^2$ and $q+1$ unit spheres in $\mathbb R^3$, all centred at zero.

Source: ATLAS, *A noninvertible C¹ map with zero entropy and homological growth, as a statement*
(9 December 2026, line 3, definition of $X_q$),
https://github.com/facebookresearch/atlas-lean/commit/8921593030753227e20a368fc267728b461bc88c. -/
abbrev SphereProduct (q : ℕ+) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    (Fin (q.val + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- For a positive integer $q$, embed $X_q = S^1 \times (S^2)^{q+1}$ into
$\mathbb R^2 \times (\mathbb R^3)^{q+1}$ by including each origin-centred unit sphere in
its Euclidean space. The topology on $X_q$ is the subspace topology under this inclusion.

Source: ATLAS, *A noninvertible C¹ map with zero entropy and homological growth, as a statement*
(9 December 2026, line 3, standard embeddings of the factors of $X_q$),
https://github.com/facebookresearch/atlas-lean/commit/8921593030753227e20a368fc267728b461bc88c. -/
public def_wanted sphereProductInclusion (q : ℕ+) :
    {ι : SphereProduct q →
        EuclideanSpace ℝ (Fin 2) × (Fin (q.val + 1) → EuclideanSpace ℝ (Fin 3)) //
      Topology.IsEmbedding ι ∧ ∀ x, ι x = (x.1.val, fun i ↦ (x.2 i).val)}

end Dynamics.EntropyExample
