/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.RimTrace

/-!
# The distinguished boundary after the cuts

Two nonempty enumerations of a face of a permutation which meet at a dart are cyclic rotations
of one another. This also covers singleton faces. Consequently, a flat circuit in the opened
exterior cannot meet the distinguished circle: its nonidentity word is invariant up to conjugacy.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D : Type*} [DecidableEq D]

private theorem orbit_iff (p : Equiv.Perm D) (f : List D) (nd : f.Nodup)
    (step : ∀ z ∈ f, f.formPerm z = p z) (a : D) (ha : a ∈ f) {z : D} :
    p.SameCycle a z ↔ z ∈ f := by
  have stable (d : D) : p d ∈ f ↔ d ∈ f := by
    constructor
    · intro hd
      let e := f.formPerm.symm (p d)
      have he : e ∈ f := List.formPerm_mem_iff_mem.mp (by simpa [e] using hd)
      have eq : p e = p d := (step e he).symm.trans (f.formPerm.apply_symm_apply _)
      exact p.injective eq ▸ he
    · intro hd; rw [← step _ hd]; exact List.formPerm_mem_iff_mem.mpr hd
  have keep : SameCycle.setoid p ≤ Setoid.ker (fun z ↦ z ∈ f) := sameCycle_setoid_le_iff.mpr
    (fun d ↦ propext (stable d).symm)
  refine ⟨fun h ↦ Eq.mp (show (a ∈ f) = (z ∈ f) from keep h) ha, fun hz ↦ ?_⟩
  have le : SameCycle.setoid f.formPerm ≤ SameCycle.setoid p := sameCycle_setoid_le_iff.mpr (by
    intro d
    by_cases hd : d ∈ f
    · rw [step d hd]; exact (SameCycle.refl p d).apply_right
    · rw [List.formPerm_apply_of_notMem hd])
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha)
  have reach (t : D) (ht : t ∈ x :: xs) : (x :: xs).formPerm.SameCycle x t := by
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem ht
    exact ⟨i, by simpa only [zpow_natCast, List.formPerm_pow_apply_head _ _ nd, Nat.mod_eq_of_lt hi]
      using eq⟩
  exact le ((reach a ha).symm.trans (reach z hz))

/-- A circuit meeting a nonflat face of the same permutation cannot have trivial word. -/
public theorem nonflat_of_common_dart {G : Type*} [Group G] (p : Equiv.Perm D) (lab : D → G)
    (f g : List D) (hf : f.Nodup) (hg : g.Nodup) (sf : ∀ d ∈ f, f.formPerm d = p d)
    (sg : ∀ d ∈ g, g.formPerm d = p d) (a : D) (ha : a ∈ f) (hb : a ∈ g)
    (hn : wordValue lab f ≠ 1) : wordValue lab g ≠ 1 := by
  have mem (d : D) : d ∈ f ↔ d ∈ g :=
    (orbit_iff p f hf sf a ha (z := d)).symm.trans (orbit_iff p g hg sg a hb)
  have eq : f.formPerm = g.formPerm := by
    apply Equiv.ext; intro d
    by_cases hd : d ∈ f
    · exact (sf d hd).trans (sg d ((mem d).mp hd)).symm
    · rw [List.formPerm_apply_of_notMem hd,
        List.formPerm_apply_of_notMem (fun h ↦ hd ((mem d).mpr h))]
  rcases (List.formPerm_eq_formPerm_iff hf hg).mp eq with rot | ⟨lf, lg⟩
  · obtain ⟨j, rfl⟩ := rot
    rw [List.rotate_eq_drop_append_take_mod]
    intro one
    apply hn
    calc wordValue lab f = wordValue lab (f.take (j % f.length)) *
          wordValue lab (f.drop (j % f.length)) := by simp [wordValue]
         _ = 1 := mul_eq_one_comm.mp (by simpa [wordValue] using one)
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    simp only [List.length_append, List.length_cons] at lf lg
    have hu := List.length_eq_zero_iff.mp (show u.length = 0 by omega)
    have hv := List.length_eq_zero_iff.mp (show v.length = 0 by omega)
    have hs := List.length_eq_zero_iff.mp (show s.length = 0 by omega)
    have ht := List.length_eq_zero_iff.mp (show t.length = 0 by omega)
    simpa [hu, hv, hs, ht] using hn

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
