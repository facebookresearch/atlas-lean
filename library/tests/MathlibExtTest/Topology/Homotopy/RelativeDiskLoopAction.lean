/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.RelativeDiskLoopAction
import Mathlib.Tactic

noncomputable section
open Set Metric CategoryTheory RelativeHomotopy RelativeHomotopy.Endpoint
variable {X : Type} [TopologicalSpace X] {A : Set X}
variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}) (x : A)

-- Multiplication appends h FIRST and g SECOND, also for paths not starting at the mark.
example {a : A} (p : Path.Homotopic.Quotient a.val x.val) (g h : FundamentalGroup X x.val) :
    (g * h) • fromPath s x p = fromPath s x ((p.trans h.toPath).trans g.toPath) := by
  rw [mul_smul, smul_path, smul_path]

-- The moving component can be read on the actual antipodal endpoint of a representative.
example (d : DiskMap s x) (g : FundamentalGroup X x.val) :
    boundary s x (g • d.toClass) = boundary s x d.toClass := by
  obtain ⟨a, p, hp⟩ := represents s x d.toClass
  rw [← hp, smul_path, boundary_path, boundary_path]

end
