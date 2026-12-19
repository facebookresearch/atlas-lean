/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.CondorcetDomain

/-! # Unbounded-electorate examples of Condorcet domains -/

namespace MathlibExtTest.GameTheory.SocialChoice.CondorcetDomain

open MathlibExt.Order (StrictTotalOrder)
open MathlibExt.GameTheory.SocialChoice

-- Both directions of the axis are admissible single-peaked ballots.
-- This gives an explicit two-order domain on nine alternatives.
private def forward : StrictTotalOrder (Fin 9) where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  total := lt_or_gt_of_ne

private def backward : StrictTotalOrder (Fin 9) where
  lt := (· > ·)
  irrefl := lt_irrefl
  trans := fun h₁ h₂ => lt_trans h₂ h₁
  total := fun h => (lt_or_gt_of_ne h).symm

private theorem axes_differ : forward ≠ backward := by
  intro heq
  have h : forward.lt 0 8 := by change (0 : Fin 9) < 8; decide
  rw [heq] at h
  exact (by decide : ¬ (8 : Fin 9) < 0) h

private theorem forward_sp : IsSinglePeaked (fun _ : Unit => forward) := by
  intro _
  refine ⟨0, ?_, fun _ _ _ hab => hab⟩
  intro a b hab hb
  omega

private theorem backward_sp : IsSinglePeaked (fun _ : Unit => backward) := by
  intro _
  refine ⟨8, fun _ _ hab _ => hab, ?_⟩
  intro a b ha hab
  omega

private theorem axes_domain :
    IsCondorcetDomain ({forward, backward} : Set (StrictTotalOrder (Fin 9))) := by
  apply isCondorcetDomain_of_singlePeaked
  intro r hr
  rcases hr with rfl | hr
  · exact forward_sp
  · obtain rfl : r = backward := hr
    exact backward_sp

/-- Two distinct orders on nine alternatives form a domain for every odd electorate. This is a
small example of the definition, not evidence about the largest such domain. -/
public theorem exists_two_order_domain_nine :
    ∃ r s : StrictTotalOrder (Fin 9), r ≠ s ∧ IsCondorcetDomain ({r, s} : Set _) :=
  ⟨forward, backward, axes_differ, axes_domain⟩

example : ¬ IsCondorcetDomain (Set.univ : Set (StrictTotalOrder (Fin 3))) :=
  not_isCondorcetDomain_of_cyclic fun _ => Set.mem_univ _

end MathlibExtTest.GameTheory.SocialChoice.CondorcetDomain
