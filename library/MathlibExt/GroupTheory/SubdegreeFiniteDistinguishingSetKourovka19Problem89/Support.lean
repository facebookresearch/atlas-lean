/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Support in doubly transitive groups

If two supports meet in exactly one point, the two permutations do not commute
but their commutator moves at most three points. In a primitive group this forces
the alternating group. Averaging over a point stabilizer therefore gives a lower
bound on the size of every nonempty support in a doubly transitive group that
does not contain the alternating group.
-/

namespace DistinguishingSet

open Finset MulAction Equiv Equiv.Perm

variable {Y : Type*} [DecidableEq Y]

/-- Suppose a finite group acts on a set and any two points of a finite subset `U`
lie in the same orbit. For finite subsets `A` and `B` with `B ⊆ U`, the sum over group
elements of the number of points of `A` sent into `B`, multiplied by the size of `U`,
is at most the product of the sizes of the group and the two subsets `A` and `B`. -/
public theorem translate_sum_le (G : Type*) [Group G] [Fintype G] [MulAction G Y]
    (U A B : Finset Y) (ht : ∀ x ∈ U, ∀ y ∈ U, ∃ g : G, g • x = y)
    (hb : B ⊆ U) :
    (∑ g : G, #{x ∈ A | g • x ∈ B}) * #U ≤ Fintype.card G * #A * #B := by
  have point (x : Y) :
      #{g : G | g • x ∈ B} * #U ≤ Fintype.card G * #B := by
    let c (y : Y) := #{g : G | g • x = y}
    have eq (y) (hy : y ∈ B) (z) (hz : z ∈ U) : c y = c z := by
      obtain ⟨t, rfl⟩ := ht y (hb hy) z hz
      apply card_bij' (fun g _ => t * g) (fun g _ => t⁻¹ * g)
      · intro g hg
        exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, (mem_filter.mp hg).2]⟩
      · intro g hg
        exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, (mem_filter.mp hg).2, inv_smul_smul]⟩
      · exact fun _ _ => inv_mul_cancel_left _ _
      · exact fun _ _ => mul_inv_cancel_left _ _
    rw [← sum_card_fiberwise_eq_card_filter univ B (fun g : G => g • x), sum_mul]
    calc
      _ ≤ ∑ _y ∈ B, Fintype.card G := by
        refine sum_le_sum fun y hy => ?_
        calc
          _ = ∑ z ∈ U, c z := by
            rw [sum_congr (s₂ := U) rfl (fun z hz => (eq y hy z hz).symm),
              sum_const, smul_eq_mul, mul_comm]
          _ ≤ Fintype.card G := by
            unfold c
            rw [sum_card_fiberwise_eq_card_filter]
            exact card_le_univ _
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  simp_rw [card_filter]
  rw [sum_comm, sum_mul]
  refine (sum_le_sum fun x _ => ?_).trans_eq (show (∑ _ ∈ A, Fintype.card G * #B) = _
    by rw [sum_const, smul_eq_mul]; ring)
  rw [← card_filter]; exact point x

variable [Fintype Y] {P : Subgroup (Perm Y)}

/-- In a primitive permutation group on a finite set that does not contain the alternating
group, every element moving at most three points is the identity. This combines
`subgroup_eq_top_of_isPreprimitive_of_isSwap_mem` and
`alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem`. -/
private theorem eq_one_of_small_support (hp : IsPreprimitive P Y)
    (h : ¬alternatingGroup Y ≤ P) {f : Perm Y} (hf : f ∈ P) (hs : #f.support ≤ 3) :
    f = 1 := by
  by_contra hn
  have hmin := two_le_card_support_of_ne_one hn
  apply h
  rcases show #f.support = 2 ∨ #f.support = 3 by omega with h₂ | h₃
  · rw [subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hp f (card_support_eq_two.mp h₂) hf]
    exact le_top
  · exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp
      (card_support_eq_three_iff.mp h₃) hf

private theorem overlap (hp : IsPreprimitive P Y) (h : ¬alternatingGroup Y ≤ P)
    {f g : Perm Y} (hf : f ∈ P) (hg : g ∈ P) {x : Y}
    (hx : x ∈ f.support) (hy : x ∈ g.support) :
    ∃ y ∈ f.support, y ∈ g.support ∧ y ≠ x := by
  by_contra! hall
  have dis {a b : Perm Y}
      (ht : ∀ y ∈ a.support, y ∈ b.support → y = x) (y : Y)
      (hb : b y = y) (ha : a y ≠ x) : a (b y) = b (a y) := by
    by_cases hfix : a y = y
    · rw [hb, hfix, hb]
    rw [hb]
    exact (of_not_not fun hn => ha
      (ht _ (apply_mem_support.mpr (mem_support.mpr hfix)) (mem_support.mpr hn))).symm
  have hs : ((f * g) * (g * f)⁻¹).support ⊆
      ({x, f⁻¹ x, g⁻¹ x} : Finset Y).image (g * f) := by
    intro z hz
    obtain ⟨y, rfl⟩ := (g * f).surjective z
    rw [mem_support, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply,
      Perm.mul_apply, Perm.mul_apply] at hz
    refine mem_image.mpr ⟨y, ?_, rfl⟩
    simp only [mem_insert, mem_singleton]
    by_contra! hne
    have nof : f y ≠ x :=
      fun e => hne.2.1 (by rw [← e, Perm.inv_def, Equiv.symm_apply_apply])
    have nog : g y ≠ x :=
      fun e => hne.2.2 (by rw [← e, Perm.inv_def, Equiv.symm_apply_apply])
    by_cases hgy : g y = y
    · exact hz (dis hall y hgy nof)
    have hfy : f y = y := by
      by_contra hy'
      exact hne.1 (hall y (mem_support.mpr hy') (mem_support.mpr hgy))
    exact hz (dis (fun a ha hb => hall a hb ha) y hfy nog).symm
  have hc : f * g = g * f := mul_inv_eq_one.mp (eq_one_of_small_support hp h
    (P.mul_mem (P.mul_mem hf hg) (P.inv_mem (P.mul_mem hg hf)))
    ((card_le_card hs).trans (card_image_le.trans (by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) _)))))
  have hf' : g (f x) = f x := by
    by_contra h'
    exact mem_support.mp hx (hall _ (apply_mem_support.mpr hx) (mem_support.mpr h'))
  have eq : f (g x) = g (f x) := DFunLike.congr_fun hc x
  exact mem_support.mp hy (f.injective (eq.trans hf'))

/-- In a doubly transitive permutation group on a finite set of size `n` that does not
contain the alternating group, every nonidentity element with support of size `h`
satisfies `n - 1 ≤ (h - 1) ^ 2`. -/
public theorem support_bound (h₂ : IsMultiplyPretransitive P Y 2)
    (h : ¬alternatingGroup Y ≤ P) {f : Perm Y} (hf : f ∈ P) (hne : f ≠ 1) :
    Fintype.card Y - 1 ≤ (#f.support - 1) ^ 2 := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (two_le_card_support_of_ne_one hne))
  let H := stabilizer P x
  let U := (univ : Finset Y).erase x
  let A := f.support.erase x
  have ht (u) (hu : u ∈ U) (v) (hv : v ∈ U) : ∃ g : H, g • u = v := by
    obtain ⟨g, hg, he⟩ := is_two_pretransitive_iff.mp h₂ (mem_erase.mp hu).1 (mem_erase.mp hv).1
    exact ⟨⟨g, he⟩, hg⟩
  have sub : A ⊆ U := fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩
  let : Fintype H := Fintype.ofFinite _
  have low (g : H) : 1 ≤ #{z ∈ A | g • z ∈ A} := by
    have hg : g.val.val x = x := g.property
    have hx' : x ∈ (g.val.val * f * g.val.val⁻¹).support := by
      rw [support_conj]
      exact mem_map.mpr ⟨x, hx, hg⟩
    obtain ⟨y, hy, hy', hyx⟩ := overlap (isPreprimitive_of_is_two_pretransitive h₂) h
      hf (P.mul_mem (P.mul_mem g.val.property hf) (P.inv_mem g.val.property)) hx hx'
    rw [support_conj] at hy'
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy'
    have hzx : z ≠ x := fun e => hyx (e ▸ hg)
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzx, hz⟩, mem_erase.mpr ⟨hyx, hy⟩⟩⟩
  have hit : Fintype.card H ≤ ∑ g : H, #{z ∈ A | g • z ∈ A} := by
    simpa using sum_le_sum (s := univ) (fun g _ => low g)
  have b := (Nat.mul_le_mul_right #U hit).trans (translate_sum_le H U A A ht sub)
  rw [mul_assoc] at b
  have bd := Nat.le_of_mul_le_mul_left b Fintype.card_pos
  simpa only [U, A, card_erase_of_mem hx, card_erase_of_mem (mem_univ x), card_univ, sq] using bd

end DistinguishingSet
