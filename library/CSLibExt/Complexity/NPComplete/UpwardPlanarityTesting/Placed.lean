/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Encoding
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Weights
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Visibility

/-!
# Locating the mesh in a triangular extension

Only arc endpoints have to occur in the extension, so the index map is required to be
injective only on active sites. All path and auxiliary vertices of a link are active.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

open SimpleGraph.UpwardFaces

/-- Sites used by a mesh arc. -/
def Active (d : Grid) (u : Site) := ∃ v, (u, v) ∈ mesh d ∨ (v, u) ∈ mesh d

/-- A location of all active sites at distinct indices of a finite oriented spherical
triangulation. Each mesh arc is an edge in increasing order. The angular weights are
for the orientation by increasing position. -/
structure Placed (d : Grid) where
  k : ℕ
  F : Fin k → Fin k → Fin k → Prop
  rank : Site → Fin k
  ext₁ : Fin k
  ext₂ : Fin k
  ext₃ : Fin k
  cost : Fin k → Fin k → ℤ
  sph : Sphere F
  switches : Switches F (· < ·) cost ext₁ ext₂ ext₃
  inj : ∀ ⦃u v⦄, Active d u → Active d v → rank u = rank v → u = v
  arc : ∀ ⦃u v⦄, (u, v) ∈ mesh d → Edge F (rank u) (rank v) ∧ rank u < rank v

variable {d : Grid} {u v : Site} {e : Link} {i j : ℕ}

/-- An upward drawing of the mesh determines a placement in a triangular map with
angular weights. -/
theorem placed_of_feasible (h : UpwardPlanarityTestingFeasible (emit d)) : Nonempty (Placed d) := by
  obtain ⟨k, _, F, o, p, r, label, H, L, inj, _, arcs⟩ :=
    extension_of_feasible _ (wellFormed h) h
  obtain ⟨cost, W⟩ := L.switches H
  let _ : Nonempty (Fin k) := ⟨o⟩
  let rank (s : Site) := Function.invFun label (number d.1.length s)
  have rep {a b} (e : (a, b) ∈ mesh d) :
      label (rank a) = number d.1.length a ∧ label (rank b) = number d.1.length b ∧
      Edge F (rank a) (rank b) ∧ rank a < rank b := by
    obtain ⟨i, j, hi, hj, lt, eq⟩ := arcs (number d.1.length a, number d.1.length b)
      (mem_emit.mpr ⟨a, b, e, rfl, rfl⟩)
    have u : rank a = i := inj ((Function.invFun_eq ⟨i, hi⟩).trans hi.symm)
    have v : rank b = j := inj ((Function.invFun_eq ⟨j, hj⟩).trans hj.symm)
    rw [u, v]
    exact ⟨hi, hj, eq, lt⟩
  have spec {a} (ha : Active d a) : Fits d.1.length a ∧ label (rank a) = number d.1.length a := by
    rcases ha with ⟨b, e | e⟩
    · exact ⟨(fits_mesh e).1, (rep e).1⟩
    · exact ⟨(fits_mesh e).2, (rep e).2.1⟩
  refine ⟨k, F, rank, o, p, r, cost, H.toSphere, W, ?_, fun _ _ e => (rep e).2.2⟩
  intro u v hu hv e
  exact number_inj (spec hu).1 (spec hv).1
    ((spec hu).2.symm.trans ((congrArg label e).trans (spec hv).2))

/-- A template arc on a valid link occurs in the mesh. -/
theorem local_arc (h : e ∈ links d.1.length) (t : (i, j) ∈ template (sizeAt d e)) :
    (site e i, site e j) ∈ mesh d := by
  exact mem_mesh.mpr ⟨e, h, i, j, t, rfl, rfl⟩

/-- For a decoration of size `w ≤ 2`, the bare slots are zero, nine, and one through `2*w`. -/
def Bare (w i : ℕ) : Prop := i = 0 ∨ i = 9 ∨ (1 ≤ i ∧ i ≤ 2 * w)

/-- All positions of a valid link's bare path occur in the mesh. -/
theorem active_bare (h : e ∈ links d.1.length) (t : Bare (sizeAt d e) i) :
    Active d (site e i) := by
  have basic (w i : ℕ) (b : w ≤ 2) (m : Bare w i) :
      ∃ j, (i, j) ∈ template w ∨ (j, i) ∈ template w := by
    unfold Bare at m
    rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl
    · exact ⟨if i = 0 then 9 else 0, by simp [template]; omega⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 9) with rfl | rfl | rfl | rfl
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 9) with
        rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
        ⟨3, by decide⟩, ⟨4, by decide⟩]
  obtain ⟨j, m⟩ := basic _ _ (sizeAt_le d e) t
  exact ⟨site e j, m.imp (fun a => local_arc h a) (fun a => local_arc h a)⟩

/-- The auxiliary slot corresponding to each intermediate bare position occurs in the mesh. -/
theorem active_aux (h : e ∈ links d.1.length) (a : 1 ≤ i) (b : i ≤ 2 * sizeAt d e) :
    Active d (site e (i + 4)) := by
  have le := sizeAt_le d e
  have m : (i + 4, i) ∈ template (sizeAt d e) ∨ (i, i + 4) ∈ template (sizeAt d e) := by
    unfold template; split_ifs <;> simp <;> omega
  exact ⟨site e i, m.imp (local_arc h) (local_arc h)⟩

/-- Both ends of a valid link occur in the mesh. -/
theorem active_ends (h : e ∈ links d.1.length) : Active d (tail e) ∧ Active d (tip e) := by
  exact ⟨active_bare h (i := 0) (.inl rfl), active_bare h (i := 9) (.inr (.inl rfl))⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
