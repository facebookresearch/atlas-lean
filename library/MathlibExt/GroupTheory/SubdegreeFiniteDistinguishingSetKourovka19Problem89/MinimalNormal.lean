/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Sections
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
import MathlibExt.GroupTheory.FiniteCompositionSeries

/-!
# Simple quotients of residuals

For a group of order at most `d + 1`, each nontrivial normal subgroup contains
the residual at `d`. If this residual is nontrivial, conjugates of the kernel
of a simple quotient intersect trivially. On the derived subgroup only
nonabelian quotients are needed.
-/

namespace DistinguishingSet

open Function Subgroup

/-- A surjection onto a finite perfect simple group, with the target included. -/
public structure SimpleProjection (G : Type) [Group G] where
  /-- The target group. -/
  S : Type
  /-- The group structure on the target. -/
  [grp : Group S]
  /-- The target is finite. -/
  [fin : Finite S]
  /-- The target is simple. -/
  [simple : IsSimpleGroup S]
  /-- The target equals its derived subgroup. -/
  derived : commutator S = ⊤
  /-- The projection to the target. -/
  proj : G →* S
  /-- The projection is onto. -/
  onto : Surjective proj

attribute [instance] SimpleProjection.grp SimpleProjection.fin SimpleProjection.simple

/-- The simple projections of order at most `m` separate elements of the derived
subgroup of `G`, in the sense that their common kernel meets it trivially. -/
@[expose] public def DetectsDerived (m : ℕ) (G : Type) [Group G] : Prop :=
  ∀ x ∈ commutator G, (∀ p : SimpleProjection G, Nat.card p.S ≤ m → p.proj x = 1) → x = 1

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {d : ℕ}

/-- The homomorphism on residuals for bounded sections at `d` induced by a
homomorphism between finite groups. -/
@[expose] public def onResidual (d : ℕ) (f : G →* H) :
    sectionResidual d G →* sectionResidual d H :=
  (f.comp (sectionResidual d G).subtype).codRestrict _ fun x =>
    sectionResidual_le_comap d f x.property

/-- The homomorphism induced on residuals for bounded sections at `d` by a
surjection between finite groups is surjective. -/
public theorem onResidual_surjective (d : ℕ) {f : G →* H} (hf : Surjective f) :
    Surjective (onResidual d f) := by
  intro y
  have hy := (sectionResidual_map d f hf).ge y.property
  obtain ⟨x, hx, h⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext h⟩

private theorem small_residual_le (hG : Nat.card G ≤ d + 1) (K : Subgroup G)
    [K.Normal] (hK : K ≠ ⊥) : sectionResidual d G ≤ K := by
  apply sectionResidual_le_of_card
  by_contra! h
  have hinj := ((QuotientGroup.mk'_surjective K).bijective_of_nat_card_le
    (hG.trans h)).injective
  exact hK ((QuotientGroup.ker_mk' K).symm.trans ((MonoidHom.ker_eq_bot_iff _).mpr hinj))

private theorem detects_small (hG : Nat.card G ≤ d + 1) :
    DetectsDerived (d + 1) (sectionResidual d G) := by
  let R := sectionResidual d G
  intro x hx hall
  by_contra hne
  have : Nontrivial R := ⟨x, 1, hne⟩
  -- Use the last step of Subgroup.exists_composition_series.
  obtain ⟨n, s, h0, htop, hs⟩ := exists_composition_series R
  obtain _ | n := n
  · exact bot_ne_top (α := Subgroup R) (h0.symm.trans htop)
  obtain ⟨_, hn, hi⟩ := hs (Fin.last n)
  let L := (s (Fin.last n).castSucc).subgroupOf (s (Fin.last n).succ)
  have htop' : s (Fin.last n).succ = ⊤ := htop
  let e := (MulEquiv.subgroupCongr htop').trans topEquiv
  let S := (s (Fin.last n).succ) ⧸ L
  let p : R →* S := (QuotientGroup.mk' L).comp e.symm.toMonoidHom
  have hp : Surjective p := (QuotientGroup.mk'_surjective L).comp e.symm.surjective
  have hs : Nat.card S ≤ d + 1 :=
    (Nat.card_le_card_of_surjective p hp).trans (R.card_le_card_group.trans hG)
  let K := p.ker.map R.subtype
  have hcore : K.normalCore = ⊥ := by
    by_contra h
    have hle : R ≤ K := (small_residual_le hG K.normalCore h).trans K.normalCore_le
    have he : p.ker = ⊤ := top_unique fun y _ => by
      obtain ⟨z, hz, hzy⟩ := hle y.property
      exact (Subtype.ext hzy : z = y) ▸ hz
    have hbot : (⊤ : Subgroup S) = ⊥ := by
      rw [← p.range_eq_top_of_surjective hp, MonoidHom.range_eq_map, ← he]
      exact (Subgroup.map_eq_bot_iff _).mpr le_rfl
    exact top_ne_bot hbot
  have hmem : x.val ∈ K.normalCore := by
    intro g
    let c : MulAut R := MulAut.conjNormal g
    let q := p.comp c.toMonoidHom
    have hq : Surjective q := hp.comp c.surjective
    refine ⟨c x, ?_, MulAut.conjNormal_apply g x⟩
    change q x = 1
    rcases Normal.eq_bot_or_eq_top (commutator S) with h | h
    · have hm : q x ∈ (commutator R).map q := ⟨x, hx, rfl⟩
      rw [map_commutator_of_surjective hq, h] at hm
      exact hm
    · exact hall ⟨S, h, q, hq⟩ hs
  rw [hcore] at hmem
  exact hne (Subtype.ext (mem_bot.mp hmem))

/-- If surjections to groups of order at most `d + 1` separate elements of a
finite group, then simple projections of order at most `d + 1` separate the
derived subgroup of its residual at `d`. -/
public theorem SmallMaps.detects_residual (h : SmallMaps (d + 1) G) :
    DetectsDerived (d + 1) (sectionResidual d G) := by
  intro x hx hall
  apply Subtype.ext
  apply h
  intro T _ _ ht f hf
  let r := onResidual d f
  have hr := onResidual_surjective d hf
  have hm : r x ∈ (commutator (sectionResidual d G)).map r := ⟨x, hx, rfl⟩
  rw [map_commutator_of_surjective hr] at hm
  suffices r x = 1 from congrArg Subtype.val this
  apply detects_small ht _ hm
  intro p hp
  exact hall ⟨p.S, p.derived, p.proj.comp r, p.onto.comp hr⟩ hp

end DistinguishingSet
