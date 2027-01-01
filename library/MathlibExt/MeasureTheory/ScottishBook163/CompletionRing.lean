/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Exhaustive
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.UniformRing

/-!
# The Boolean ring completion for the submeasure distance

The Hausdorff completion of the clopen Boolean ring for the mass seminorm is again a Boolean
ring. The canonical bounded lattice homomorphism from clopens has dense image and sends each
clopen to an element whose norm is its mass. The completed algebra is nontrivial.

## References

* [M. Talagrand, *Maharam's problem* (§7, proof of Theorem 1.2)][talagrand2006maharam]
-/

@[expose] public section

open UniformSpace
open scoped symmDiff

namespace MathlibExt.MeasureTheory.Talagrand

/-- The ring of clopens, equipped below with the topology of the constructed mass. -/
def MassRing := AsBoolRing Event

instance instBooleanRingMassRing : BooleanRing MassRing :=
  inferInstanceAs (BooleanRing (AsBoolRing Event))

/-- Group seminorm whose distance is the mass of the symmetric difference. -/
noncomputable def massSeminorm : AddGroupSeminorm MassRing where
  toFun a := mass (ofBoolRing (α := Event) a)
  map_zero' := mass_bot
  add_le' _ _ := (mass_mono symmDiff_le_sup).trans (mass_sup_le _ _)
  neg' _ := rfl

noncomputable instance instSeminormedMassRing : SeminormedAddCommGroup MassRing :=
  massSeminorm.toSeminormedAddCommGroup

/-- Intersecting clopens cannot increase the mass of the first factor. -/
theorem norm_mul_le_fst (a b : MassRing) : ‖a * b‖ ≤ ‖a‖ :=
  mass_mono (show ofBoolRing (α := Event) a ⊓ ofBoolRing b ≤ ofBoolRing a from inf_le_left)

/-- Intersecting clopens cannot increase the mass of the second factor. -/
theorem norm_mul_le_snd (a b : MassRing) : ‖a * b‖ ≤ ‖b‖ :=
  mass_mono (show ofBoolRing (α := Event) a ⊓ ofBoolRing b ≤ ofBoolRing b from inf_le_right)

/-- Multiplication is continuous for the mass pseudometric because each factor acts by
contractions. -/
instance instTopoMassRing : IsTopologicalRing MassRing where
  continuous_add := continuous_add
  continuous_neg := continuous_neg
  continuous_mul := by
    apply Metric.continuous_iff.mpr
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q h ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at h
    calc dist (q.1 * q.2) (p.1 * p.2) ≤
          dist (q.1 * q.2) (p.1 * q.2) + dist (p.1 * q.2) (p.1 * p.2) := dist_triangle _ _ _
         _ ≤ dist q.1 p.1 + dist q.2 p.2 := by
           simp only [dist_eq_norm, ← sub_mul, ← mul_sub]
           exact add_le_add (norm_mul_le_fst _ _) (norm_mul_le_snd _ _)
         _ < _ := by linarith [h.1, h.2]

/-- The Hausdorff completion of the clopen Boolean ring for its mass seminorm. -/
abbrev Completed := Completion MassRing

noncomputable instance instBooleanRingCompleted : BooleanRing Completed where
  __ := (inferInstance : Ring Completed)
  isIdempotentElem a := by
    change a * a = a
    refine Completion.induction_on a
      (isClosed_eq (continuous_id.mul continuous_id) continuous_id) ?_
    intro x
    rw [← Completion.coe_mul, BooleanRing.mul_self]

noncomputable instance instBACompleted : BooleanAlgebra Completed := BooleanRing.toBooleanAlgebra

/-- A clopen considered as an element of the seminormed ring. -/
def asMassRing (a : Event) : MassRing := toBoolRing a

/-- Canonical homomorphism from clopens into the completed Boolean algebra. -/
noncomputable def intoCompletion : BoundedLatticeHom Event Completed where
  toFun a := (Completion.coeRingHom : MassRing →+* Completed) (asMassRing a)
  map_bot' := Completion.coe_zero
  map_top' := Completion.coe_one _
  map_inf' a b := Completion.coe_mul (asMassRing a) (asMassRing b)
  map_sup' a b := by
    let e : MassRing →+* Completed := Completion.coeRingHom
    change e (asMassRing (a ⊔ b)) =
      e (asMassRing a) + e (asMassRing b) + e (asMassRing a) * e (asMassRing b)
    have he : asMassRing (a ⊔ b) = asMassRing a + asMassRing b + asMassRing a * asMassRing b :=
      toBoolRing_sup a b
    rw [he, map_add, map_add, map_mul]

/-- The extended norm restricts to the original mass on clopens. -/
@[simp] theorem norm_intoCompletion (a : Event) : ‖intoCompletion a‖ = mass a :=
  Completion.norm_coe (asMassRing a)

/-- Clopen images approximate every point of the completion to any positive precision. -/
theorem exists_dist_lt (a : Completed) {δ : ℝ} (hd : 0 < δ) :
    ∃ x : Event, dist a (intoCompletion x) < δ := by
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp (Completion.denseRange_coe (α := MassRing)) a δ hd
  exact ⟨ofBoolRing v, hv⟩

/-- The completion is nontrivial because its unit has the mass of the whole space. -/
instance instNontrivialCompleted : Nontrivial Completed := by
  refine ⟨⟨intoCompletion ⊤, intoCompletion ⊥, fun h ↦ ?_⟩⟩
  have he := congrArg norm h
  rw [norm_intoCompletion, norm_intoCompletion, mass_bot] at he
  exact mass_top_pos.ne' he

end MathlibExt.MeasureTheory.Talagrand
