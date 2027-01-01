/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.LocalMotion

/-!
# Order and centralizers of rigid subgroups

In a finite-index subgroup, inclusion of rigid subgroups recovers the
reverse prefix order. Centralizing everything supported away from a
given vertex at the same level characterizes support at that vertex.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {H : Subgroup Γ} {g : Γ} {v w : List Bool}

/-- If every other subtree on a level is fixed pointwise, the element
is supported on the remaining subtree. -/
theorem supported_of_silent
    (h : ∀ w : List Bool, w.length = v.length → w ≠ v → Silent g w) : Supported g v := by
  have hf : act g v = v := by
    by_contra he
    exact he (g.val.symm.injective (h _ (act_length _ _) he _ List.prefix_rfl))
  intro u hu
  let t := u ++ v
  let w := t.take v.length
  have hw : w <+: t := List.take_prefix _ _
  have hl : w.length = v.length := by simp [w, t]
  have hh : w = v := by
    by_contra he
    exact move_below hu (List.prefix_append u v) (h w hl he t hw)
  rw [hh] at hw
  exact (List.prefix_or_prefix_of_prefix hw (List.prefix_append u v)).resolve_right
    (fun hp => move_below hu hp hf)

/-- An element of a rigid subgroup fixing its own subtree pointwise is trivial. -/
theorem Supported.eq_one (h : Supported g v) (hs : Silent g v) : g = 1 := by
  apply act_ext
  intro u
  rw [act_one]
  by_contra he
  exact he (hs _ (h _ he))

/-- A vertex strictly above or incomparable with `w` has a descendant
incomparable with `w`. -/
theorem apart_descendant (h : ¬ w <+: v) : ∃ t, v <+: t ∧ Apart t w := by
  by_cases hp : v <+: w
  · obtain ⟨_ | ⟨i, r⟩, rfl⟩ := hp
    · simp at h
    exact ⟨v ++ [!i], List.prefix_append _ _,
      by simp [Apart, ThompsonV.Incomp, List.cons_prefix_cons]⟩
  exact ⟨v, List.prefix_rfl, hp, h⟩

/-- Inclusion of rigid subgroups inside a finite-index subgroup is
equivalent to reverse prefix order. -/
theorem rigid_le [H.FiniteIndex] : rigid H v ≤ rigid H w ↔ w <+: v := by
  refine ⟨fun h => ?_, fun hp _ hx => Supported.up hx hp⟩
  by_contra he
  obtain ⟨t, ht, ha⟩ := apart_descendant he
  obtain ⟨x, hx, hs, hn⟩ := exists_rigid H t
  exact hn (hs.trivial (h (show (⟨x, hx⟩ : H) ∈ rigid H v from hs.up ht)) ha)

/-- Rigid subgroups of a finite-index subgroup distinguish vertices. -/
theorem rigid_injective (H : Subgroup Γ) [H.FiniteIndex] : Function.Injective (rigid H) := by
  intro v w he
  have hv := rigid_le.mp he.ge
  have hw := rigid_le.mp he.le
  exact hv.eq_of_length_le hw.length_le

/-- Rigid elements on disjoint subtrees commute inside any ambient subgroup. -/
theorem rigid_commute (ha : Apart v w) {x y : H} (hx : x ∈ rigid H v)
    (hy : y ∈ rigid H w) : Commute x y := commute_silent (Supported.silent hx ha) hy

/-- In a finite-index subgroup, an element centralizing every element of the centralizer of a
rigid subgroup belongs to that rigid subgroup. -/
theorem rigid_of_centralizes [H.FiniteIndex] {x : H}
    (h : ∀ y : H, (∀ z ∈ rigid H v, Commute y z) → Commute x y) : x ∈ rigid H v := by
  apply supported_of_silent
  intro w hw he
  apply silent_of_rigid
  exact fun y hy => h y fun _ hz => rigid_commute (apart_of_ne hw he) hy hz

/-- Let `H` be a finite-index subgroup. A subgroup of `H` containing all the rigid subgroups of
`H` at one level has finite index in `H`. -/
theorem relative_index [H.FiniteIndex] (N : Subgroup H) (n : ℕ)
    (h : ∀ v : List Bool, v.length = n → rigid H v ≤ N) : N.FiniteIndex := by
  have hi : (N.map H.subtype).FiniteIndex := by
    apply index_of_rigids H _ n
    intro v hv g hg hs
    exact ⟨⟨g, hg⟩, h v hv hs, rfl⟩
  have he := hi.index_ne_zero
  rw [index_map_subtype] at he
  exact finiteIndex_iff.mpr (left_ne_zero_of_mul he)

/-- The pointwise stabilizer of one level inside a subgroup. -/
def level (H : Subgroup Γ) (n : ℕ) : Subgroup H where
  carrier := {x | ∀ v : List Bool, v.length = n → act x.val v = v}
  one_mem' := fun _ _ => act_one _
  mul_mem' := fun {_x y} hx hy v hv => (congrArg (act y.val) (hx v hv)).trans (hy v hv)
  inv_mem' := fun {x} hx v hv => (congrArg (act x.val⁻¹) (hx v hv).symm).trans (undo _ _)

instance (n : ℕ) [H.FiniteIndex] : (level H n).FiniteIndex := by
  apply relative_index _ n
  intro v hv x hx w hw
  by_contra he
  have hp : v <+: w := hx _ he
  exact he ((hp.eq_of_length (hv.trans hw.symm)) ▸ Supported.fixes hx)

end MathlibExt.GroupTheory.BinaryBranchShift
