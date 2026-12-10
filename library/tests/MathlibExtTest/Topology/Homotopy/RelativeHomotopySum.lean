/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeHomotopySum

/-!
# Tests of addition in relative homotopy groups
-/

open RelativeHomotopy Set Metric
open scoped unitInterval

namespace MathlibExtTest.RelativeHomotopySum

variable {X : Type*} [TopologicalSpace X] {A : Set X} (x : A)

-- No free coordinate in degree one: the comparison is a bijection with path components,
-- without imposing a group on the relative classes.
noncomputable example {s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}}
    (P : DiskCubePresentation (m := 0) s) : DiskClass s x ≃ ZerothHomotopy (RelativePath x) :=
  (P.classEquiv x).trans HomotopyGroup.pi0EquivZerothHomotopy

section DegreeTwo

local notation "D₂" => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
variable {s : {z : D₂ // ‖z.val‖ = 1}} (P : DiskCubePresentation (m := 1) s)

-- Only the marked homeomorphism in the disk description is needed; no operation is an input.
noncomputable example (e : Quotient (BasedCWComplex.collapseSetoid
    {z : (Fin 1 → I) × I | z.1 ∈ Cube.boundary _ ∨ z.2 = 1}) ≃ₜ D₂)
    (hs : e (Quotient.mk _ (0, 1)) = s.val)
    (hb : (fun z ↦ e (Quotient.mk _ z)) ''
      {z : (Fin 1 → I) × I | (z.1 ∈ Cube.boundary _ ∨ z.2 = 1) ∨ z.2 = 0} =
      {z : D₂ | ‖z.val‖ = 1}) : AddGroup (DiskClass s x) :=
  (DiskCubePresentation.ofHomeomorph e hs hb).addGroup x

-- The representatives in degree two give the sum in the specified, potentially nonabelian order.
example (f g : DiskMap s x) : (P.concat (0 : Fin 1) f g).toClass =
    (P.addGroup x).add f.toClass g.toClass := (P.add_toClass 0 f g).symm

-- The group identity is the original constant disk class, not a new choice of basepoint.
example (a : DiskClass s x) : (P.addGroup x).add (0 : DiskClass s x) a = a := by
  rw [← P.addGroup_zero]; exact (P.addGroup x).zero_add a

-- On the common face both halves give precisely the chosen target point, at every height.
example (f g : DiskMap s x) (t : I) :
    (P.concat (0 : Fin 1) f g).val (P.q (fun _ ↦ ⟨1/2, by constructor <;> norm_num⟩, t)) = x :=
  P.concat_midpoint 0 f g _ t rfl

-- At three quarters of the first coordinate the second summand is read halfway along.
example (f g : DiskMap s x) (t : I) :
    (P.concat (0 : Fin 1) f g).val (P.q (fun _ ↦ ⟨3/4, by constructor <;> norm_num⟩, t)) =
      g.val (P.q (fun _ ↦ ⟨1/2, by constructor <;> norm_num⟩, t)) := by
  rw [P.concat_apply_right]; swap; norm_num
  congr 2
  apply congrArg (fun v : Fin 1 → I ↦ (v, t))
  funext j; obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [Function.update_self]
  apply Subtype.ext; norm_num [coe_projIcc]

end DegreeTwo

section DegreeThree

variable {s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 // ‖z.val‖ = 1}}
  (P : DiskCubePresentation (m := 2) s)

example (a b : DiskClass s x) : (P.addGroup x).add a b = (P.addGroup x).add b a := by
  rw [← P.addCommGroup_add]; exact (P.addCommGroup x).add_comm a b

end DegreeThree
end MathlibExtTest.RelativeHomotopySum
