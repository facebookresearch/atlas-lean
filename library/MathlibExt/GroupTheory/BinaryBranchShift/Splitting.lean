/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.ImageMotion

/-!
# Splitting the support of an image subgroup

For an automorphism of a finite-index subgroup, take a smallest subtree containing the
support of the image of a rigid subgroup. Both children see motion. Where vertex
stabilizers have full sections, this property propagates down the tree. To interchange
the children on one side, fix a sufficiently deep active vertex on the opposite side.
Such a group element normalizes the image subgroup by local silence.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {H : Subgroup Γ} {N : Subgroup H} {s : MulAut H} {v w : List Bool}

/-- Both child subtrees contain motion by the indicated subgroup. -/
def Splits (N : Subgroup H) (w : List Bool) := ∀ i : Bool, Active N (w ++ [i])

/-- An active vertex has an active child. -/
theorem Active.child (h : Active N v) : ∃ i : Bool, Active N (v ++ [i]) := by
  obtain ⟨x, hx, _, ⟨_ | ⟨i, t⟩, rfl⟩, hm⟩ := h
  · rw [List.append_nil] at hm
    exact ⟨true, x, hx, _, List.prefix_rfl, move_below hm (List.prefix_append _ _)⟩
  exact ⟨i, x, hx, _, ⟨t, by simp⟩, hm⟩

/-- An active subtree contains active vertices of arbitrarily large depth. -/
theorem Active.deep (h : Active N v) (d : ℕ) :
    ∃ t : List Bool, d ≤ (v ++ t).length ∧ Active N (v ++ t) := by
  obtain ⟨x, hx, _, ⟨r, rfl⟩, hm⟩ := h
  refine ⟨r ++ List.replicate d true, by simp; omega, x, hx, _, List.prefix_rfl, ?_⟩
  rw [← List.append_assoc]
  exact move_below hm (List.prefix_append _ _)

private theorem one_side (hs : N ≤ rigid H w) {i : Bool} (ha : ¬ Active N (w ++ [i])) :
    N ≤ rigid H (w ++ [!i]) := by
  intro x hx t ht
  have h : Supported x.val w := hs hx
  obtain ⟨_ | ⟨j, r⟩, rfl⟩ := h t ht
  · exact (ht (by simpa using h.fixes)).elim
  by_cases he : j = i
  · subst j
    exact (ht (inactive_iff.mp ha x hx _ ⟨r, by simp⟩)).elim
  have he' : (!i) = j := by cases i <;> cases j <;> simp_all
  exact ⟨r, by simp [he']⟩

private theorem refine_support (hs : N ≤ rigid H w) {x : H} (hx : x ∈ N)
    (t : List Bool) (ht : act x.val (w ++ t) ≠ w ++ t) :
    ∃ z : List Bool, w <+: z ∧ N ≤ rigid H z ∧ Splits N z := by
  induction t generalizing w with
  | nil => exact (ht (by simpa using Supported.fixes (hs hx))).elim
  | cons i t ih =>
    by_cases ha : Splits N w
    · exact ⟨w, List.prefix_rfl, hs, ha⟩
    obtain ⟨j, hj⟩ := not_forall.mp ha
    have hj' : (!j) = i := by
      have hne : i ≠ j := by
        rintro rfl
        exact hj ⟨x, hx, _, ⟨t, by simp⟩, ht⟩
      cases i <;> cases j <;> simp_all
    have hh := one_side hs hj
    rw [hj'] at hh
    obtain ⟨z, hz, hr⟩ := ih hh (by simpa using ht)
    exact ⟨z, (List.prefix_append w _).trans hz, hr⟩

variable [H.FiniteIndex]

/-- For an automorphism of a finite-index subgroup, any subtree supporting a rigid image
contains a subtree still supporting that image with motion in both children. -/
theorem split_inside (h : region s v ≤ rigid H w) :
    ∃ z : List Bool, w <+: z ∧ region s v ≤ rigid H z ∧ Splits (region s v) z := by
  obtain ⟨x, _, hx, hn⟩ := nested_rigid (⊤ : Subgroup H) v
  have hs := (apply_region (s := s)).mpr hx
  have hm : ∃ u, act (s x).val u ≠ u := by
    apply not_forall.mp
    intro he
    have ht : s x = 1 := Subtype.ext (act_ext he)
    exact hn (congrArg H.subtype (s.injective (ht.trans (map_one s).symm)))
  obtain ⟨u, hu⟩ := hm
  obtain ⟨t, rfl⟩ := h hs u hu
  exact refine_support h hs t hu

omit [H.FiniteIndex] in
private theorem shift_active (h : Active (region s v) w) (g : H) :
    Active (region s (act (s.symm g).val v)) (act g.val w) := by
  obtain ⟨x, hx, t, ht, hm⟩ := h
  exact ⟨_, region_conj hx g, _, act_prefix g.val ht, moves_conj hm _⟩

private theorem fix_source (s : MulAut H) (v : List Bool) :
    ∃ d : ℕ, ∀ w : List Bool, d ≤ w.length → Active (region s v) w →
      ∀ g : H, act g.val w = w → act (s.symm g).val v = v := by
  obtain ⟨d, hd⟩ := uniform_silence s v.length
  refine ⟨d, fun w hw ha g hg => ?_⟩
  by_contra he
  have ht := shift_active ha g
  rw [hg] at ht
  apply (inactive_iff.mpr _ : ¬ Active (region s (act (s.symm g).val v)) w) ht
  intro x hx
  exact hd v rfl w hw ha x fun _ hy =>
    region_commute (apart_of_ne (act_length _ _) he) hx hy

/-- In a finite-index subgroup, if a rigid image is active at both children of a vertex and the
ambient stabilizer has full section there, the image is active at both children of each of these
children. -/
theorem Splits.next (h : Splits (region s v) w) (hf : FullSection H w) (i : Bool) :
    Splits (region s v) (w ++ [i]) := by
  obtain ⟨d, hd⟩ := fix_source s v
  obtain ⟨t, ht, ha⟩ := (h (!i)).deep d
  obtain ⟨z, hz, hu⟩ := opposite_flip (!i) t
  obtain ⟨g, hg, he, hx⟩ := hf z
  have hk : act (s.symm ⟨g, hg⟩).val v = v := by
    apply hd _ ht ha
    change act g _ = _
    rw [List.append_assoc, act_append, he, hx]
    exact congrArg (w ++ ·) hz
  obtain ⟨j, hj⟩ := (h i).child
  intro k
  by_cases hjk : j = k
  · exact hjk ▸ hj
  have hjk' : (!j) = k := by cases j <;> cases k <;> simp_all
  have hp := shift_active hj ⟨g, hg⟩
  rw [hk] at hp
  have hu' : act z [i, j] = [i, k] := by simpa [hjk'] using hu j
  change Active _ (act g _) at hp
  rw [List.append_assoc, act_append, he, hx, List.singleton_append, hu',
    ← List.singleton_append, ← List.append_assoc] at hp
  exact hp

end MathlibExt.GroupTheory.BinaryBranchShift
