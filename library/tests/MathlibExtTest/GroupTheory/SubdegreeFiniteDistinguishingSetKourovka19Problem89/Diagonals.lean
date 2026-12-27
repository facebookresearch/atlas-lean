/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Diagonals

/-!
# Diagonals of two identical simple projections
-/

open DistinguishingSet

example (G : Type) [Group G] [Finite G] (p : SimpleProjection G)
    (hd : DetectsDerived (Nat.card p.S) (G × G)) :
    ∃ a : G × G, ¬ ∀ s : p.S, ∃ x : G, (a⁻¹ * (x, x) * a).1 = (a⁻¹ * (x, x) * a).2 ∧
      p.proj x = s := by
  let B := (MonoidHom.id G).prod (MonoidHom.id G)
  let q : SimpleProjection (G × G) :=
    ⟨p.S, p.derived, p.proj.comp (.fst G G), p.onto.comp Prod.fst_surjective⟩
  let r : SimpleProjection (G × G) :=
    ⟨p.S, p.derived, p.proj.comp (.snd G G), p.onto.comp Prod.snd_surjective⟩
  obtain ⟨a, ha⟩ := hd.break_diagonals B.range
  refine ⟨a, fun h => ?_⟩
  have hl : q.support ≤ B.range := by
    refine ha q rfl fun s => ?_
    obtain ⟨x, hx, hs⟩ := h s
    exact ⟨(x, x), ⟨x, rfl⟩, ⟨_, Prod.ext rfl hx⟩, hs⟩
  obtain ⟨s, hs⟩ := exists_ne (1 : p.S)
  obtain ⟨x, hx⟩ := p.onto s
  have hne : q.proj.ker ≠ r.proj.ker := by
    intro he
    exact hs (hx.symm.trans (show (x, 1) ∈ q.proj.ker from
      he.ge (show (x, 1) ∈ r.proj.ker from map_one p.proj)))
  obtain ⟨z, hz, he⟩ := q.map_support.ge (Subgroup.mem_top s)
  obtain ⟨y, rfl⟩ := hl hz
  exact hs (he.symm.trans (q.support_le_other r hne hz))
