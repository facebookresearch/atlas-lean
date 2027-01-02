/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Boundary
import Mathlib.Tactic

/-!
# The two faces of the boundary of the complex bidisk
-/

public noncomputable section
open Set Metric Topology Function
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "B" => sphere (0 : ℂ × ℂ) 1
local notation "swap" => Homeomorph.prodComm Circle Circle

@[expose]
def face (p : V) : B := ⟨((p.1 : ℂ), p.2.val), by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Circle.norm_coe]
  exact max_eq_left (mem_closedBall_zero_iff.mp p.2.property)⟩

@[expose]
def otherFace (p : V) : B := ⟨(p.2.val, (p.1 : ℂ)), by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Circle.norm_coe]
  exact max_eq_right (mem_closedBall_zero_iff.mp p.2.property)⟩

private lemma left_inj : Injective face := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg (fun z : B => z.val.1) h))
    (Subtype.ext (congrArg (fun z : B => z.val.2) h))
private lemma right_inj : Injective otherFace := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg (fun z : B => z.val.2) h))
    (Subtype.ext (congrArg (fun z : B => z.val.1) h))

private lemma bidisk_cover (z : B) : z ∈ range face ∨ z ∈ range otherFace := by
  have h : max ‖z.val.1‖ ‖z.val.2‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  rcases le_total ‖z.val.2‖ ‖z.val.1‖ with hle | hle
  · rw [max_eq_left hle] at h
    exact Or.inl ⟨(⟨z.val.1, mem_sphere_zero_iff_norm.mpr h⟩,
      ⟨z.val.2, mem_closedBall_zero_iff.mpr (hle.trans_eq h)⟩), rfl⟩
  · rw [max_eq_right hle] at h
    exact Or.inr ⟨(⟨z.val.2, mem_sphere_zero_iff_norm.mpr h⟩,
      ⟨z.val.1, mem_closedBall_zero_iff.mpr (hle.trans_eq h)⟩), rfl⟩

lemma bidisk_cross (p q : V) : face p = otherFace q ↔ ∃ b, p = rim b ∧ q = rim (swap b) := by
  constructor
  · intro h
    exact ⟨(p.1, q.1), Prod.ext rfl (Subtype.ext (congrArg (fun z : B => z.val.2) h)),
      Prod.ext rfl (Subtype.ext (congrArg (fun z : B => z.val.1) h.symm))⟩
  · rintro ⟨b, rfl, rfl⟩; rfl

/-- **The boundary of the bidisk is the swap gluing of two solid tori.**
Use the maximum norm on $\mathbb C^2$. The quotient of two solid tori by the boundary swap
is homeomorphic to $\max(|z|,|w|)=1$. The maps from the two copies are $(u,b)\mapsto(u,b)$
and $(u,b)\mapsto(b,u)$, where $|u|=1$ and $|b|\le1$.

Source: Derived here for the swap gluing posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.25, printed p. 123. -/
def bidisk : Space swap ≃ₜ B :=
  recognize swap ⟨face, by unfold face; fun_prop⟩ ⟨otherFace, by unfold otherFace; fun_prop⟩
    left_inj right_inj bidisk_cover bidisk_cross

lemma bidisk_left (p : V) : bidisk (left swap p) = face p := by rfl
lemma bidisk_right (p : V) : bidisk (right swap p) = otherFace p := by rfl

end Topology.SolidTorusGluing
