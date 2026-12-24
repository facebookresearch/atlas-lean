/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.IrrationalTorus.Indiscrete
import MathlibExt.Topology.Algebra.IrrationalTorus.Parametrization
import Mathlib.Tactic

/-!
# The orbit, its time parametrization and the quotient of the torus
-/

noncomputable section
open Set Function Topology Topology.IrrationalTorus
open scoped unitInterval
namespace IrrationalTorusTest

local notation "T" => UnitAddCircle × UnitAddCircle
local notation "Strip" c:arg => Ioo (c : ℝ) ((c : ℝ) + 1)
local notation "Space" a:arg => Quotient (@AddAction.orbitRel ℝ T _ (flow a))

variable {a : ℝ} (ha : Irrational a)

example : Injective (winding a) := winding_inj ha
example (z : T) : Dense (orbit a z) := orbit_dense ha z
example (z : T) : z+axis (1/2) ∉ orbit a z := orbit_proper ha z
example (z : T) : stab a z = ⊥ := stab_bot ha z
example (z : T) : PathConnectedSpace (orbit a z) := (no_homeomorphism ha z).2.1
example (z : T) : IsEmpty ((ℝ ⧸ stab a z) ≃ₜ orbit a z) := (no_homeomorphism ha z).2.2.2
example (z : T) : ¬ Continuous (naturalMap a z).symm := (orbit_bijection ha z).2
example (z : T) (t : ℝ) : (parameter ha z t).val = winding a t+z := parameter_read ..
example (z : T) (p : C(I, orbit a z)) : Continuous ((parameter ha z).symm ∘ p) :=
  (time_on_paths ha z).2 p
example (z : T) (p : C(I, orbit a z)) : ∃! v : C(I, ℝ), ∀ t, (p t).val = winding a (v t)+z :=
  path_times ha z p
example (c : ℝ) (p : Box a c) : (flow_box a c p).2.val = p.val.val.2-turn (a*(clock a c p).val) :=
  (box_read ..).2
example (c : ℝ) (u : Strip c × transverse a) :
    ((flow_box a c).symm u).val.val = (turn u.1.val,turn (a*u.1.val)+u.2.val) := box_inverse ..
example (c : ℝ) (u : Strip c) (h : transverse a) :
    connectedComponent (u,h) = univ ×ˢ {h} := component_slice ..
example : turn (1/2) ∉ transverse a := half_missing ha
example (u v : ℝ) : project a (turn u,turn v) = project a (axis (v-a*u)) := shear ..
example (u v : ℝ) : orbit_space a (project a (turn u,turn v)) = QuotientAddGroup.mk (v-a*u) :=
  orbit_space_read ..
example : IndiscreteTopology (Space a) := (orbit_indiscrete ha).1
example : project a (axis (1/2)) ≠ project a 0 := (orbit_indiscrete ha).2
example : project (Real.sqrt 2) (axis 1) = project (Real.sqrt 2) (axis 0) := by
  rw [axis_eq,QuotientAddGroup.eq]
  have h : (1 : ℝ) ∈ periods (Real.sqrt 2) := AddSubgroup.subset_closure (by simp)
  simpa using (periods (Real.sqrt 2)).neg_mem h

end IrrationalTorusTest
