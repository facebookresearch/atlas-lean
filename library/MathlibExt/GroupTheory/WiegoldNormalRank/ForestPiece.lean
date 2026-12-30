/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ForestGauge
import Mathlib.Tactic.Group

/-!
# Flatness of a piece assembled along a tree of seams

The potential on each initial disk is determined only up to left translation. In a tree of disks
those translations can be chosen compatibly along every seam. The sewn perimeter then has a
potential after the seam darts are replaced by identity marks. A seam joining two sides of an
already connected piece need not satisfy the tree hypothesis.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D G : Type*} [DecidableEq D] [Group G]

/-- Original boundary letters, with both marks of every internal seam made neutral. -/
public noncomputable def seamWordLetter (es : List (Band D)) (lab : D → G) (d : D) : G := by
  classical
  exact if ∃ e ∈ es, d ∈ ends e then 1 else lab d

/-- A forest of seam identifications preserves flatness in each disk component. The potential
is read at the end of each dart, hence the label in the update is the arriving dart's label. -/
public theorem forest_piece_flat [Fintype D] (p : Equiv.Perm D) (es : List (Band D))
    (hd : Separate es) (lab : D → G) (u : D → G) (hu : ∀ d, u (p d) = u d * lab (p d))
    (hinv : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (ht : cycleQuotientCount p = es.length + Nat.card (Quotient (sew (disks p) es).cc)) :
    let q := pairing es * p
    ∃ h : D → G, ∀ d, h (q d) = h d * seamWordLetter es lab (q d) := by
  obtain ⟨g, hg, he⟩ := forest_potential (disks p) es
    (fun e ↦ u e.val.2 * lab e.val.1 * (u e.val.1)⁻¹) ht
  have hsame (d : D) : g d = g (p d) := hg d _ ((SameCycle.refl p d).apply_right)
  let H (d : D) := g d * u d
  have update (d : D) : H (p d) = H d * lab (p d) := by simp only [H, ← hsame, hu, mul_assoc]
  have twin (e : Band D) (hm : e ∈ es) : H e.val.1 = H e.val.2 * lab e.val.1 := by
    simp [H, he e hm, mul_assoc]
  refine ⟨H, fun d ↦ ?_⟩
  change H (pairing es (p d)) = H d * seamWordLetter es lab (pairing es (p d))
  by_cases paired : ∃ e ∈ es, p d ∈ ends e
  · obtain ⟨e, hm, hx⟩ := paired
    have htwin := twin e hm
    have hint := hinv e hm
    obtain ⟨h₁, h₂⟩ := pairing_pair hd hm
    have neutral (z : D) (h : z ∈ ends e) : seamWordLetter es lab z = 1 := by
      exact ite_eq_left (show ∃ a ∈ es, z ∈ ends a from ⟨e, hm, h⟩)
    have hu' := update d
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · rw [hx, h₁, neutral _ (by simp [ends]), mul_one]
      rw [hx, htwin] at hu'
      exact mul_right_cancel hu'
    · rw [hx, h₂, neutral _ List.mem_cons_self, mul_one]
      rw [hx] at hu'
      rw [htwin, hu', mul_assoc, (eq_inv_of_mul_eq_one_right hint), inv_mul_cancel, mul_one]
  · have hnone (e : Band D) (h : e ∈ es) : p d ∉ ends e := fun hm ↦ paired ⟨e, h, hm⟩
    rw [pairing_outside es hnone, seamWordLetter, ite_eq_right paired]
    exact update d

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
