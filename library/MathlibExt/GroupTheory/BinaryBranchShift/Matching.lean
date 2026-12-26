/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.Splitting

/-!
# Matching sufficiently deep subtrees

An automorphism of a finite-index subgroup sends each sufficiently deep
rigid subgroup onto another rigid subgroup. Once the support splits in
a region with full sections, its centralizer fixes the entire region
pointwise. The double centralizer criterion turns containment into equality.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {H : Subgroup Γ} {s : MulAut H} {v w u t : List Bool}

/-- The automorphism matches the rigid subgroups at the two vertices. -/
def Matches (s : MulAut H) (v w : List Bool) := region s v = rigid H w

/-- Corresponding elements have corresponding support. -/
theorem Matches.mem (h : Matches s v w) (x : H) : s x ∈ rigid H w ↔ x ∈ rigid H v := by
  rw [← show region s v = rigid H w from h, apply_region]

/-- Elementwise support equivalences imply an exact match. -/
theorem matches_of_mem (h : ∀ x : H, s x ∈ rigid H w ↔ x ∈ rigid H v) : Matches s v w := by
  unfold Matches
  ext y
  obtain ⟨x, rfl⟩ := s.surjective y
  exact apply_region.trans (h x).symm

/-- The inverse automorphism reverses a match. -/
theorem Matches.symm (h : Matches s v w) : Matches s.symm w v := by
  apply matches_of_mem
  intro x
  simpa using (h.mem (s.symm x)).symm

/-- The whole descendant region has full sections. -/
def FullBelow (H : Subgroup Γ) (v : List Bool) : Prop := ∀ w, v <+: w → FullSection H w

/-- A full region remains full after restricting to a descendant. -/
theorem FullBelow.restrict (h : FullBelow H v) (hp : v <+: w) : FullBelow H w :=
  fun _ hq => h _ (hp.trans hq)

variable [H.FiniteIndex]

/-- For an automorphism of a finite-index subgroup, a match determines the target vertex
uniquely. -/
theorem Matches.unique (h : Matches s v w) (h' : Matches s v u) : w = u :=
  rigid_injective H (Eq.trans (Eq.symm h) h')

/-- For an automorphism of a finite-index subgroup, matches preserve and reflect the prefix
order. -/
theorem Matches.prefix (h : Matches s v w) (k : Matches s u t) : w <+: t ↔ v <+: u := by
  rw [← rigid_le (H := H), ← rigid_le (H := H)]
  constructor
  · exact fun hl x hx => (h.mem x).mp (hl ((k.mem x).mpr hx))
  exact fun hl x hx => (h.symm.mem x).mp (hl ((k.symm.mem x).mpr hx))

private theorem split_below (hf : FullBelow H w) (hs : Splits (region s v) w)
    (t : List Bool) : Splits (region s v) (w ++ t) := by
  induction t generalizing w with
  | nil => simpa
  | cons i t ih =>
    have h := ih (hf.restrict (List.prefix_append w [i])) (hs.next (hf w List.prefix_rfl) i)
    simpa using h

private theorem silent_all (hf : FullBelow H w) (hs : Splits (region s v) w)
    (y : H) (hy : ∀ x ∈ region s v, Commute y x) : Silent y.val w := by
  obtain ⟨d, hd⟩ := uniform_silence s v.length
  rintro _ ⟨r, rfl⟩
  by_contra he
  let t := r ++ List.replicate d true
  have ha := split_below hf hs t false
  have hl : d ≤ ((w ++ t) ++ [false]).length := by simp [t]; omega
  have hh := hd v rfl _ hl ha y hy _ List.prefix_rfl
  have hp : w ++ r <+: (w ++ t) ++ [false] := by
    apply List.prefix_append_of_prefix
    simp [t]
  exact move_below he hp hh

/-- For an automorphism of a finite-index subgroup, if a rigid image is contained in a rigid
subgroup with full sections of the ambient subgroup throughout its subtree and is active on both
children, the two subgroups are equal. -/
theorem match_of_splits (hf : FullBelow H w) (hs : Splits (region s v) w)
    (h : region s v ≤ rigid H w) : Matches s v w := by
  apply le_antisymm h
  intro x hx
  apply mem_region.mpr
  apply rigid_of_centralizes
  intro y hy
  have hc : ∀ z ∈ region s v, Commute (s y) z := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hy a ha).map s.toMonoidHom
  have ht := commute_silent (silent_all hf hs _ hc) hx
  simpa using ht.symm.map s.symm.toMonoidHom

/-- For an automorphism of a finite-index subgroup and a requested target depth, all
sufficiently deep vertices match vertices at least that deep. -/
theorem deep_match (s : MulAut H) (n : ℕ) :
    ∃ d : ℕ, ∀ v : List Bool, d ≤ v.length →
      ∃ w : List Bool, n ≤ w.length ∧ Matches s v w := by
  obtain ⟨m, hm⟩ := deep_full H
  obtain ⟨d, hd⟩ := confine s (max m n)
  refine ⟨d, fun v hv => ?_⟩
  obtain ⟨t, ht, hk⟩ := hd v hv
  obtain ⟨w, hw, hr, hs⟩ := split_inside hk
  have hl := hw.length_le
  exact ⟨w, by omega, match_of_splits
    (fun z hz => hm z (le_trans (by omega : m ≤ w.length) hz.length_le)) hs hr⟩

end MathlibExt.GroupTheory.BinaryBranchShift
