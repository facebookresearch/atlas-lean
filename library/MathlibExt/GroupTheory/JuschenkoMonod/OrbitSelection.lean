/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.LayerCake
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Selecting a single orbit in the finite Følner criterion

Orbit classes partition both a finite set and the points leaving it under each test map.
Averaging the total exit count gives a nonempty part in a single orbit with no larger
relative error threshold.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

variable {G X : Type*} [Group G]

/-- A finite set with small total relative exit count for a group action has a nonempty
part lying in a single orbit with small total relative exit count at the same threshold. -/
theorem exists_orbit_small_exits (ρ : G →* Equiv.Perm X) (K : Finset G) (d : ℝ) (S : Finset X)
    (small : (∑ g ∈ K, (exits (ρ g) S : ℝ)) < d * S.card) :
    ∃ (p : X) (A : Finset X), A.Nonempty ∧ (∀ x ∈ A, ∃ g : G, ρ g p = x) ∧
      (∑ g ∈ K, (exits (ρ g) A : ℝ)) < d * A.card := by
  classical
  let act := MulAction.compHom X ρ
  let q := Quotient.mk (MulAction.orbitRel G X)
  have inv (g : G) (x : X) : q (ρ g x) = q x := Quotient.sound ⟨g, rfl⟩
  let A (j) := S.filter (fun x => q x = j)
  let J := S.image q
  have incl (x : X) (hx : x ∈ S) : q x ∈ J := Finset.mem_image_of_mem _ hx
  have part (f : X → ℝ) : ∑ j ∈ J, ∑ x ∈ A j, f x = ∑ x ∈ S, f x :=
    Finset.sum_fiberwise_of_maps_to incl f
  have card : ∑ j ∈ J, ((A j).card : ℝ) = S.card := by simpa using part (fun _ => 1)
  have exit (g : G) (j) : (exits (ρ g) (A j) : ℝ) =
      ∑ x ∈ A j, if ρ g x ∉ S then (1 : ℝ) else 0 := by
    unfold exits
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    simp [A, inv g x, he]
  have total : ∑ j ∈ J, ∑ g ∈ K, (exits (ρ g) (A j) : ℝ) = ∑ g ∈ K, (exits (ρ g) S : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_congr rfl (fun j _ => exit g j), part, Finset.sum_boole]
    rfl
  obtain ⟨j, hj, hsmall⟩ : ∃ j ∈ J, (∑ g ∈ K, (exits (ρ g) (A j) : ℝ)) < d * (A j).card := by
    by_contra! h
    have hle := Finset.sum_le_sum h
    rw [← Finset.mul_sum, card, total] at hle
    exact small.not_ge hle
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
  refine ⟨p, A (q p), ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩, ?_, hsmall⟩
  intro x hx
  exact Quotient.exact (Finset.mem_filter.mp hx).2

end MathlibExt.GroupTheory.JuschenkoMonod
