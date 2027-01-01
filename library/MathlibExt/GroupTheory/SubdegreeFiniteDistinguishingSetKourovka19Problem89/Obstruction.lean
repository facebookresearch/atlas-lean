/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Marks

/-!
# Eliminating finite groups with witnesses

A uniform bound on stabilizer orbits puts every finite member of a class
with witnesses in one class of bounded sections. At each positive bound we
first decrease the order bound on the simple projections needed for the
residual, then use abelian marks to decrease the section bound.
-/

namespace DistinguishingSet

open Function MulAction Subgroup
open scoped Pointwise

variable {C : (G : Type) → [Group G] → Prop}

private theorem small_of_orbits {U Y : Type} [Group U] [Finite Y] [MulAction U Y]
    [FaithfulSMul U Y] {D : ℕ} (h : ∀ y : Y, Nat.card (orbit U y) ≤ D) :
    SmallMaps D.factorial U := by
  intro g hg
  apply eq_of_smul_eq_smul (α := Y)
  intro y
  let f := toPermHom U (orbit U y)
  have hcard : Nat.card f.range ≤ D.factorial :=
    f.range.card_le_card_group.trans (Nat.card_perm.le.trans (Nat.factorial_le (h y)))
  have he : f g = 1 := congrArg Subtype.val
    (hg f.range hcard f.rangeRestrict f.rangeRestrict_surjective)
  let z : orbit U y := ⟨y, mem_orbit_self y⟩
  rw [one_smul]
  exact congrArg Subtype.val (DFunLike.congr_fun he z)

private theorem onto_marks {F Y : Type} [Group F] {P : Subgroup (Equiv.Perm Y)}
    {π : P →* F} (hπ : ∀ B : Set Y, ∀ t : F, ∃ g : P, g.val '' B = B ∧ π g = t)
    (M : Set Y) : Surjective (π.comp (stabilizer P M).subtype) := by
  intro t
  obtain ⟨g, hg, he⟩ := hπ M t
  exact ⟨⟨g, mem_stabilizer_iff.mpr hg⟩, he⟩

private theorem residual_fixes_marks {Y : Type} {P : Subgroup (Equiv.Perm Y)}
    [Finite Y] (d : ℕ) (M : Set Y) (x : sectionResidual d (stabilizer P M)) :
    onResidual d (stabilizer P M).subtype x ∈ stabilizer (sectionResidual d P) M :=
  mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp x.val.property)

-- Decrease the detection bound. A projection at the current bound would
-- lift through the marked stabilizer onto another projection of the same order.
private theorem abelian_residuals (hC : HasWitnesses C) (d m : ℕ)
    (hd : ∀ (G : Type) [Group G] [Finite G], C G → DetectsDerived m (sectionResidual d G)) :
    ∀ (G : Type) [Group G] [Finite G], C G → IsMulCommutative (sectionResidual d G) := by
  induction m with
  | zero =>
    intro G _ _ hG
    apply (commutator_eq_bot_iff _).mp
    refine eq_bot_iff.mpr fun x hx => mem_bot.mpr (hd G hG x hx fun p hp => ?_)
    exact (Nat.card_pos.not_ge hp).elim
  | succ m ih =>
    apply ih
    intro F _ _ hF x hx hall
    apply hd F hF x hx
    intro p hp
    rcases Nat.lt_or_eq_of_le hp with hlt | he
    · exact hall p (Nat.le_of_lt_succ hlt)
    obtain ⟨Y, _, P, hP, π, hπ⟩ := hC.witness hF
    obtain ⟨M, hm⟩ := (hd P hP).marks Y
    let L := stabilizer P M
    let r := onResidual d (π.comp L.subtype)
    let i := onResidual d L.subtype
    have hr : Surjective r := onResidual_surjective d (onto_marks hπ M)
    have hi : Injective i := by
      intro u v huv
      have heq := congrArg Subtype.val huv
      exact Subtype.ext (Subtype.ext heq)
    let p' : SimpleProjection (sectionResidual d L) :=
      ⟨p.S, p.derived, p.proj.comp r, p.onto.comp hr⟩
    obtain ⟨q, hq, ho⟩ := (hd P hP).full_projection i hi p' he
    exfalso
    apply hm q hq
    refine top_unique fun s _ => ?_
    obtain ⟨z, rfl⟩ := ho s
    exact ⟨i z, residual_fixes_marks d M z, rfl⟩

private theorem trivial_of_sections (hC : HasWitnesses C) (d : ℕ)
    (hd : ∀ (G : Type) [Group G] [Finite G], C G → BoundedSection d G) :
    ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F := by
  induction d with
  | zero =>
    intro F _ _ hF
    obtain ⟨U, _, _, hu, f, hf⟩ := hd F hF
    have he (x : U) : x = 1 := hu x fun T _ _ hT => (Nat.card_pos.not_ge hT).elim
    have : Subsingleton U := ⟨fun x y => (he x).trans (he y).symm⟩
    exact hf.subsingleton
  | succ d ih =>
    have hab := abelian_residuals hC d (d + 1) fun G _ _ hG => (hd G hG).detects_residual
    apply ih
    intro F _ _ hF
    apply boundedSection_of_residual_eq_bot
    obtain ⟨Y, _, P, hP, π, hπ⟩ := hC.witness hF
    obtain ⟨M, hm⟩ := abelian_marks _ Y (hab P hP)
    let L := stabilizer P M
    let r := onResidual d (π.comp L.subtype)
    have hr : Surjective r := onResidual_surjective d (onto_marks hπ M)
    refine eq_bot_iff.mpr fun x hx => mem_bot.mpr ?_
    obtain ⟨z, hz⟩ := hr ⟨x, hx⟩
    have ht := mem_bot.mp (hm.le (residual_fixes_marks d M z))
    have heq := congrArg Subtype.val ht
    have he : z = 1 := Subtype.ext (Subtype.ext heq)
    exact congrArg Subtype.val (hz.symm.trans ((congrArg r he).trans (map_one r)))

/-- A class with witnesses and a uniform bound on the orbits of a suitable subset
stabilizer in each finite permutation action has only trivial finite members. -/
public theorem obstruction {C : (G : Type) → [Group G] → Prop}
    (hC : HasWitnesses C) (hb : HasSmallOrbits C) :
    ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F := by
  obtain ⟨D, hD⟩ := hb
  apply trivial_of_sections hC D.factorial
  intro F _ _ hF
  obtain ⟨Y, _, P, hP, π, hπ⟩ := hC.witness hF
  obtain ⟨M, hm⟩ := hD Y P hP
  exact ⟨stabilizer P M, inferInstance, inferInstance, small_of_orbits hm,
    π.comp (stabilizer P M).subtype, onto_marks hπ M⟩

end DistinguishingSet
