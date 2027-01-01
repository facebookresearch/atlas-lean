/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.MaximalSubgroups
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.NormalizerLift
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Triple

/-!
# Reduction from multiple transitivity to the triple estimate

Let `P` be a doubly transitive permutation group on a finite set `Y` with
`¬ alternatingGroup Y ≤ P`. Choose a largest subset on which every permutation
of `Y` agrees with some element of `P` and whose pointwise stabilizer is doubly
transitive on the complement. This action on the complement cannot be triply
transitive. The setwise stabilizer induces the full symmetric group on the chosen
subset. The kernel is the pointwise stabilizer and has trivial centralizer in the
setwise stabilizer.
-/

namespace DistinguishingSet

open Finset MulAction SubMulAction Equiv Equiv.Perm
open scoped Pointwise

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {P : Subgroup (Perm Y)}

-- Extend agreement on S by one point as long as the remaining action is
-- triply transitive.
private theorem maximal_set (h₂ : IsMultiplyPretransitive P Y 2)
    (hn : ¬alternatingGroup Y ≤ P) :
    ∃ S : Set Y, (∀ f : Perm Y, ∃ g : P, ∀ x ∈ S, g • x = f x) ∧
      IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 2 ∧
      ¬IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 3 := by
  classical
  let good (S : Set Y) := (∀ f : Perm Y, ∃ g : P, ∀ x ∈ S, g • x = f x) ∧
    IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 2
  have he : good ∅ := by
    refine ⟨fun f => ⟨1, by simp⟩, ?_⟩
    rw [is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨g, hg, hg'⟩ := is_two_pretransitive_iff.mp h₂
      (show a.val ≠ b.val from fun e => hab (Subtype.ext e))
      (show c.val ≠ d.val from fun e => hcd (Subtype.ext e))
    exact ⟨⟨g, by simp⟩, Subtype.ext hg, Subtype.ext hg'⟩
  obtain ⟨S, hS, hmax⟩ := (univ.filter good).exists_max_image Set.ncard
    ⟨∅, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨hmatch, ht⟩ := (mem_filter.mp hS).2
  refine ⟨S, hmatch, ht, fun h₃ => ?_⟩
  have ho : ∃ z, z ∉ S := by
    by_contra! hall
    apply hn
    intro f _
    obtain ⟨g, hg⟩ := hmatch f
    have eq : g.val = f := Equiv.ext fun x => hg x (hall x)
    exact eq ▸ g.property
  obtain ⟨z, hz⟩ := ho
  let L := fixingSubgroup P S
  let U := ofFixingSubgroup P S
  let a : U := ⟨z, hz⟩
  have : IsPretransitive L U := isPretransitive_of_is_two_pretransitive
  have hstab : IsMultiplyPretransitive (stabilizer L a) (ofStabilizer L a) 2 :=
    ofStabilizer.isMultiplyPretransitive.mp h₃
  have hnew : good (insert z S) := by
    constructor
    · intro f
      obtain ⟨g, hg⟩ := hmatch f
      have hz' : g⁻¹ • f z ∉ S := by
        intro h
        have e := hg _ h
        rw [smul_inv_smul] at e
        exact hz (f.injective e ▸ h)
      obtain ⟨l, hl⟩ := exists_smul_eq L a (⟨_, hz'⟩ : U)
      have hl' : l.val • z = g⁻¹ • f z := congrArg Subtype.val hl
      refine ⟨g * l.val, ?_⟩
      rintro x (rfl | hx)
      · rw [mul_smul, hl', smul_inv_smul]
      · rw [mul_smul, (mem_fixingSubgroup_iff P).mp l.property _ hx, hg x hx]
    · let V := ofFixingSubgroup P (insert z S)
      let j (x : V) : ofStabilizer L a :=
        ⟨⟨x.val, fun h => x.property (Set.mem_insert_of_mem z h)⟩,
          fun e => x.property (Or.inl (congrArg Subtype.val e))⟩
      have hj : Function.Injective j := fun _ _ e =>
        Subtype.ext (congrArg (fun x : ofStabilizer L a => x.val.val) e)
      rw [is_two_pretransitive_iff]
      intro b c d e hbc hde
      obtain ⟨g, hgb, hgc⟩ := is_two_pretransitive_iff.mp hstab (hj.ne hbc) (hj.ne hde)
      have hg : g.val.val ∈ fixingSubgroup P (insert z S) :=
        mem_fixingSubgroup_insert_iff.mpr
          ⟨congrArg Subtype.val (mem_stabilizer_iff.mp g.property), g.val.property⟩
      exact ⟨⟨_, hg⟩, Subtype.ext (congrArg (fun x : ofStabilizer L a => x.val.val) hgb),
        Subtype.ext (congrArg (fun x : ofStabilizer L a => x.val.val) hgc)⟩
  have h := hmax (insert z S) (mem_filter.mpr ⟨mem_univ _, hnew⟩)
  rw [Set.ncard_insert_of_notMem hz] at h
  exact Nat.not_succ_le_self _ h

private theorem faithful_complement (hp : IsPreprimitive P Y) (hn : ¬alternatingGroup Y ≤ P)
    {S : Set Y} (hm : ∀ f : Perm Y, ∃ g : P, ∀ x ∈ S, g • x = f x)
    {z : Y} (hz : z ∉ S) (c : P) (hc : ∀ y ∉ S, c • y = y) : c = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change c.val x = x
  by_contra h
  have hx : x ∈ S := by by_contra h'; exact h (hc _ h')
  have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
  have hzc : c.val z = z := hc z hz
  have hz' : z ≠ c.val x := fun e => hzx (c.val.injective (hzc.trans e))
  let t := swap z x
  obtain ⟨g, hg⟩ := hm t
  have hd : (t⁻¹ * g.val).Disjoint c.val := by
    intro y
    by_cases hy : y ∈ S
    · left
      change t⁻¹ (g • y) = y
      rw [hg _ hy, Perm.inv_def, Equiv.symm_apply_apply]
    · exact Or.inr (hc y hy)
  have hcomm := hd.commute.eq
  have he : g.val * c.val * g.val⁻¹ = t * c.val * t⁻¹ := by
    calc
      _ = t * ((t⁻¹ * g.val) * c.val) * g.val⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [hcomm]; simp [mul_assoc]
  have hprod : g.val * c.val * g.val⁻¹ * c.val⁻¹ = swap z x * swap z (c.val x) := by
    rw [he, show t⁻¹ = swap z x from swap_inv _ _, mul_assoc t c.val, mul_swap_eq_swap_mul,
      hzc, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  apply hn
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp
    (isThreeCycle_swap_mul_swap_same hzx hz' (Ne.symm h))
  rw [← hprod]
  exact P.mul_mem (P.mul_mem (P.mul_mem g.property c.property) (P.inv_mem g.property))
    (P.inv_mem c.property)

private theorem kernel_setup (hp : IsPreprimitive P Y) (hn : ¬alternatingGroup Y ≤ P)
    {S : Set Y} (hm : ∀ f : Perm Y, ∃ g : P, ∀ x ∈ S, g • x = f x)
    (ht : IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 2)
    (h₃ : ¬IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 3) :
    ∃ π : stabilizer P S →* Perm S, Function.Surjective π ∧
      (∀ g : stabilizer P S, g ∈ π.ker ↔ g.val ∈ fixingSubgroup P S) ∧
      ∀ c : stabilizer P S, (∀ x ∈ π.ker, x * c = c * x) → c = 1 := by
  classical
  let π := toPermHom (stabilizer P S) S
  have hk (g : stabilizer P S) : g ∈ π.ker ↔ g.val ∈ fixingSubgroup P S := by
    rw [MonoidHom.mem_ker, mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : S)),
      fun h => Equiv.ext fun x => Subtype.ext (h x x.property)⟩
  refine ⟨π, ?_, hk, ?_⟩
  · intro f
    obtain ⟨g, hg⟩ := hm (Perm.ofSubtype f)
    have hg' : g ∈ stabilizer P S := by
      rw [mem_stabilizer_set_iff_smul_set_subset S.toFinite]
      rintro _ ⟨x, hx, rfl⟩
      change g • x ∈ S
      rw [hg x hx, Perm.ofSubtype_apply_of_mem f hx]
      exact (f ⟨x, hx⟩).property
    refine ⟨⟨g, hg'⟩, Equiv.ext fun x => Subtype.ext ?_⟩
    exact (hg x x.property).trans (Perm.ofSubtype_apply_coe f x)
  intro c hc
  let U := ofFixingSubgroup P S
  have emb : Nonempty (Fin 3 ↪ U) := by
    by_contra h
    exact h₃ ⟨fun x _ => (h ⟨x⟩).elim⟩
  obtain ⟨e⟩ := emb
  have hu : 3 ≤ Fintype.card U := by simpa using Fintype.card_le_of_embedding e
  apply Subtype.ext
  apply faithful_complement hp hn hm (notMem_of_mem_ofFixingSubgroup (e 0)) c.val
  intro x hx
  by_contra hne
  let a : U := ⟨x, hx⟩
  let b : U := ⟨c.val • x, fun h => hx ((mem_stabilizer_set.mp c.property x).mp h)⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h.symm)
  obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a, b} : Finset U) < #(univ : Finset U) by
      rw [card_univ]
      have h := card_insert_le a ({b} : Finset U)
      rw [card_singleton] at h
      omega)
  simp only [mem_insert, mem_singleton, not_or] at hd
  obtain ⟨g, hga, hgb⟩ := is_two_pretransitive_iff.mp ht hab (Ne.symm hd.1)
  let l : stabilizer P S := ⟨g.val, fixingSubgroup_le_stabilizer P S g.property⟩
  have hcomm : g.val * c.val = c.val * g.val :=
    congrArg Subtype.val (hc l ((hk l).mpr g.property))
  have he : g.val • (c.val • x) = c.val • x := by
    rw [← mul_smul, hcomm, mul_smul, show g.val • x = x from congrArg Subtype.val hga]
  exact hd.2 (hgb.symm.trans (Subtype.ext he))

omit [DecidableEq Y] in
private theorem small_complement_base {S : Set Y}
    (ht : IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 2)
    (h₃ : ¬IsMultiplyPretransitive (fixingSubgroup P S) (ofFixingSubgroup P S) 3)
    {s k : ℕ} (hs : 1 < s) (hsize : Fintype.card Y ^ 2 * s < 2 ^ k)
    (hm : 2 * s ^ 3 * k ≤ Fintype.card Y) :
    ∃ B : Finset Y, s * #B ≤ 2 * Fintype.card Y ∧ fixingSubgroup P (S ∪ B) = ⊥ := by
  classical
  let L := fixingSubgroup P S
  let U := ofFixingSubgroup P S
  have faithful : FaithfulSMul L U := by
    constructor
    intro g f h
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ S
    · exact ((mem_fixingSubgroup_iff P).mp g.property x hx).trans
        ((mem_fixingSubgroup_iff P).mp f.property x hx).symm
    exact congrArg Subtype.val (h (⟨x, hx⟩ : U))
  have hle : Fintype.card U ≤ Fintype.card Y :=
    Fintype.card_le_of_injective (fun x : U => x.val) Subtype.val_injective
  have ex : ∃ B : Finset U, s * #B ≤ 2 * Fintype.card Y ∧ fixingSubgroup L (B : Set U) = ⊥ := by
    by_cases h : 4 * (s ^ 2 * k) ≤ Fintype.card U
    · obtain ⟨B, hb, hf⟩ := triple_base L ht h₃ hs
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _)) hsize) h
      exact ⟨B, hb.trans (Nat.mul_le_mul_left _ hle), hf⟩
    refine ⟨univ, ?_, Subgroup.eq_bot_iff_forall _ |>.mpr ?_⟩
    · rw [card_univ]
      calc
        _ ≤ s * (4 * (s ^ 2 * k)) := Nat.mul_le_mul_left _ (le_of_not_ge h)
        _ = 2 * (2 * s ^ 3 * k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    · intro g hg
      exact FaithfulSMul.eq_of_smul_eq_smul fun x : U =>
        ((mem_fixingSubgroup_iff L).mp hg x (mem_univ _)).trans (one_smul _ x).symm
  obtain ⟨B, hb, hf⟩ := ex
  refine ⟨B.image Subtype.val, (Nat.mul_le_mul_left _ card_image_le).trans hb, ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [mem_fixingSubgroup_iff] at hg
  let l : L := ⟨g, (mem_fixingSubgroup_iff P).mpr fun x hx => hg x (Or.inl hx)⟩
  have hl : l ∈ fixingSubgroup L (B : Set U) := by
    rw [mem_fixingSubgroup_iff]
    exact fun x hx => Subtype.ext (hg x.val (Or.inr (mem_image_of_mem _ hx)))
  rw [hf, Subgroup.mem_bot] at hl
  exact congrArg Subtype.val hl

/-- Consider a doubly transitive permutation group on a finite set of size `n` which
does not contain the alternating group. Suppose `1 < s`, `n ^ 2 * s < 2 ^ k`, and
`2 * s ^ 3 * k ≤ n`. It has a base of size at most `t + b` for some `t ≤ n` and
`s * b ≤ 2 * n`. There is a positive integer `m ≤ n ^ b` such that every prime
`r ≤ t` either divides `m` or satisfies `2 ^ (r - 1) ≤ m`. -/
public theorem multiple_base (h₂ : IsMultiplyPretransitive P Y 2)
    (hn : ¬alternatingGroup Y ≤ P) {s k : ℕ} (hs : 1 < s)
    (hsize : Fintype.card Y ^ 2 * s < 2 ^ k) (hm : 2 * s ^ 3 * k ≤ Fintype.card Y) :
    ∃ (A : Finset Y) (t b m : ℕ), fixingSubgroup P (A : Set Y) = ⊥ ∧
      #A ≤ t + b ∧ t ≤ Fintype.card Y ∧ s * b ≤ 2 * Fintype.card Y ∧
      0 < m ∧ m ≤ Fintype.card Y ^ b ∧
      ∀ r : ℕ, r.Prime → r ≤ t → r ∣ m ∨ 2 ^ (r - 1) ≤ m := by
  classical
  obtain ⟨S, hmatch, ht, h₃⟩ := maximal_set h₂ hn
  obtain ⟨π, hπ, hk, hc⟩ := kernel_setup (isPreprimitive_of_is_two_pretransitive h₂)
    hn hmatch ht h₃
  obtain ⟨B, hb, hf⟩ := small_complement_base ht h₃ hs hsize hm
  refine ⟨S.toFinset ∪ B, Nat.card S, #B, Nat.card π.ker, ?_, ?_, ?_, hb, Nat.card_pos,
    ?_, fun r hr hrt => ?_⟩
  · simpa using hf
  · simpa [Nat.card_eq_fintype_card] using card_union_le S.toFinset B
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  · let e (g : π.ker) (x : B) := g.val.val • x.val
    have hi : Function.Injective e := by
      intro a b he
      have hm : b.val.val⁻¹ * a.val.val ∈ fixingSubgroup P (S ∪ B) := by
        rw [mem_fixingSubgroup_iff]
        rintro x (hx | hx)
        · have ha := (hk a.val).mp a.property
          have hb' := (hk b.val).mp b.property
          exact (mem_fixingSubgroup_iff P).mp ((fixingSubgroup P S).mul_mem
            ((fixingSubgroup P S).inv_mem hb') ha) x hx
        · rw [mul_smul, inv_smul_eq_iff]
          exact congrFun he (⟨x, hx⟩ : B)
      rw [hf, Subgroup.mem_bot, inv_mul_eq_one] at hm
      exact Subtype.ext (Subtype.ext hm.symm)
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective e hi
  · have : Fact r.Prime := ⟨hr⟩
    exact symmetric_kernel_bound π hπ hc hrt

end DistinguishingSet
