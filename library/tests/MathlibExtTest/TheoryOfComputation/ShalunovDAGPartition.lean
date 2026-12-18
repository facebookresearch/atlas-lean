/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.ShalunovDAGPartition

/-! Tests for the low-degree DAG partition: the general form on a directed path of in-degree one
whose part size exceeds the number of vertices, and the reason for the vertex-count
hypothesis. -/

set_option linter.privateModule false

namespace MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartitionTests

open MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

-- The directed path `0 → 1 → 2 → 3`.
private def path4 : Digraph (Fin 4) where
  Adj u v := v.val = u.val + 1

private theorem path4_wellFounded : WellFounded path4.Adj :=
  Subrelation.wf (fun {u v} (h : v.val = u.val + 1) => show u.val < v.val by omega)
    (InvImage.wf (fun v : Fin 4 => v.val) wellFounded_lt)

private theorem path4_inDegree (v : Fin 4) : ({u | path4.Adj u v} : Set (Fin 4)).ncard ≤ 1 :=
  (Set.ncard_le_one).2 fun u (hu : v.val = u.val + 1) u' (hu' : v.val = u'.val + 1) =>
    Fin.ext (by omega)

-- In-degree one and part size five lie outside the range `1 < d ≤ b ≤ s` of the source's
-- statement. With `5 ℓ < 4` every quotient path has no edge.
example : HasBoundedPartition path4 5 2 (fun ℓ => 5 * ℓ < 1 * 4) :=
  (shalunov_dag_partition 4 1 5 path4 path4_wellFounded path4_inDegree (by omega)
    (by omega) (by omega)).1

example : HasBoundedPartition path4 5 (1 + 1) (fun ℓ => 5 * ℓ ≤ 4) :=
  (shalunov_dag_partition 4 1 5 path4 path4_wellFounded path4_inDegree (by omega)
    (by omega) (by omega)).2

-- The first bound needs a vertex: on no vertices, the empty list is a quotient path with
-- `0` edges, and `b * 0 < d * 0` fails.
example (G : Digraph (Fin 0)) (b d k : ℕ) :
    ¬ HasBoundedPartition G b k (fun ℓ => b * ℓ < d * 0) := by
  rintro ⟨n, H, -, P, -, -, -, h⟩
  simpa using h [] List.IsChain.nil List.nodup_nil

end MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartitionTests
