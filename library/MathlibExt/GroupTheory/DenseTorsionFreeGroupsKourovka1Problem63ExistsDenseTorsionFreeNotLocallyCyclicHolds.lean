/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63CommensurablePowersImpliesAbelianRefuted

/-!
# Dense torsion-free groups that are not locally cyclic

We prove `existsDenseTorsionFreeNotLocallyCyclic_holds` using the nonabelian torsion-free group
from part (b) of Kourovka 1.63. For any two nonidentity elements `x` and `y`, there are nonzero
integers `k` and `l` with `x ^ k = y ^ l`. An isolated subgroup containing `x` therefore contains
`y ^ |l|` and hence `y`, so the group is dense. Two noncommuting elements generate a noncyclic
subgroup, ruling out local cyclicity.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

/--
Resolved true: the Kourovka Archive answers 1.63(a) "Yes, such groups do exist", citing Adian
(1971). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63
(P. G. Kontorovich) (not read; unverified); resolution: S. I. Adian, On some torsion-free groups, Math. USSR-Izv. 5 (1971),
475-484, Kourovka Archive, Problem 1.63 (a) Yes, such groups do exist; (b) Not necessarily.
-/
public theorem existsDenseTorsionFreeNotLocallyCyclic_holds :
    existsDenseTorsionFreeNotLocallyCyclic
    := by
  classical
  have h := commensurablePowersImpliesAbelian_refuted
  simp only [commensurablePowersImpliesAbelian, not_forall] at h
  obtain ⟨G, groupG, htf, hpow, a, b, hab⟩ := h
  refine ⟨G, groupG, htf, fun H hH => ?_, fun hc => ?_⟩
  · rcases H.bot_or_exists_ne_one with hbot | ⟨x, hx, hx1⟩
    · exact Or.inl hbot
    right
    apply H.eq_top_iff'.mpr
    intro y
    rcases eq_or_ne y 1 with rfl | hy
    · exact H.one_mem
    obtain ⟨k, l, -, hl, he⟩ := hpow x y hx1 hy
    have hmem : y ^ l ∈ H := he ▸ H.zpow_mem hx k
    apply hH y l.natAbs (Int.natAbs_pos.mpr hl)
    rw [← zpow_natCast, Int.natCast_natAbs]
    rcases abs_choice l with e | e <;> simpa [e] using hmem
  · let C := Subgroup.closure (({a, b} : Finset G) : Set G)
    have : IsCyclic C := hc {a, b}
    let a' : C := ⟨a, Subgroup.subset_closure (by simp)⟩
    let b' : C := ⟨b, Subgroup.subset_closure (by simp)⟩
    exact hab (congrArg Subtype.val (IsMulCommutative.is_comm.comm a' b'))

end MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted
