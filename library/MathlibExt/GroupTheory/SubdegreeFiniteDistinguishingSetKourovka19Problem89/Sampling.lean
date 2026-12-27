/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finding a small base by sampling pairs

For a faithful action on a finite set, suppose that each potential move has a list
of pairs that cannot be fixed pointwise during that move. Entries in each column are
distinct. We color the two columns independently. If the lists are long enough,
we can make each color appear on both entries of some pair in every list.
A least frequent color then gives a small base.
-/

namespace DistinguishingSet

open Finset

-- The first two terms of the binomial expansion suffice.
private theorem half_power (q k : ℕ) (hq : 1 < q) :
    2 ^ k * (q - 1) ^ (q * k) ≤ q ^ (q * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hd : 0 < d := by omega
  have step (n : ℕ) : (d + n) * d ^ n ≤ d * (d + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ (d + n) * d ^ n * (d + 1) := by
          rw [show d + n.succ = d + n + 1 by omega]
          exact (Nat.le_add_right _ (n * d ^ n)).trans_eq (by ring)
        _ ≤ _ := by rw [← mul_assoc d]; exact Nat.mul_le_mul_right _ ih
  rw [pow_mul, pow_mul, ← mul_pow, Nat.succ_sub_one]
  apply Nat.pow_le_pow_left
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : d * 2 ≤ d + d.succ)).trans (step d.succ)

variable {Y : Type*} [Fintype Y] {s k : ℕ}

private theorem miss_pairs [DecidableEq Y] [NeZero s] (hs : 1 < s)
    (u v : Fin (s ^ 2 * k) ↪ Y) (j : ZMod s) :
    2 ^ k * #{t : Y → ZMod s × ZMod s |
      ∀ i, ((t (u i)).1, (t (v i)).2) ≠ (j, j)} ≤ Fintype.card (Y → ZMod s × ZMod s) := by
  classical
  let A := ZMod s × ZMod s
  let m := s ^ 2 * k
  let e : (Y → A) →+ (Fin m → A) :=
    { toFun := fun t i => ((t (u i)).1, (t (v i)).2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Function.Surjective e := by
    intro a
    refine ⟨fun y => (Function.extend u (fun i => (a i).1) 0 y,
      Function.extend v (fun i => (a i).2) 0 y), ?_⟩
    ext i <;> simp [e, u.injective.extend_apply, v.injective.extend_apply]
  let D (a : Fin m → A) := ∀ i, a i ≠ (j, j)
  have hc : Fintype.card A = s ^ 2 := by simp [A, Fintype.card_prod, ZMod.card, sq]
  have limit : #{a : Fin m → A | D a} ≤ (s ^ 2 - 1) ^ m := by
    let f (a : {a // D a}) (i : Fin m) : {z : A // z ≠ (j, j)} := ⟨a.val i, a.property i⟩
    have hi : Function.Injective f := fun _ _ h =>
      Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, hc] at h
    simpa [Fintype.card_subtype] using h
  let c := #{t | e t = 0}
  have count (S : Finset (Fin m → A)) : #{t | e t ∈ S} = #S * c := by
    rw [← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a _ => AddMonoidHom.card_fiber_eq_of_mem_range e (he a) (he 0)
  have all : Fintype.card (Y → A) = (s ^ 2) ^ m * c := by
    simpa only [mem_univ, filter_true, card_univ, Fintype.card_fun (α := Fin m),
      Fintype.card_fin, hc] using count univ
  have bad : #{t | D (e t)} = #{a | D a} * c := by
    simpa only [mem_filter, mem_univ, true_and] using count (univ.filter D)
  change 2 ^ k * #{t | D (e t)} ≤ Fintype.card (Y → A)
  rw [all, bad, ← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ limit).trans
    (half_power _ k (one_lt_pow₀ hs (by decide))))

private theorem common_color {ι : Type*} [Fintype ι] (hs : 1 < s)
    (hι : Fintype.card ι * s < 2 ^ k) (u v : ι → Fin (s ^ 2 * k) ↪ Y) :
    ∃ B : Finset Y, s * #B ≤ 2 * Fintype.card Y ∧
      ∀ a, ∃ i, u a i ∈ B ∧ v a i ∈ B := by
  classical
  have : NeZero s := ⟨by omega⟩
  let T := Y → ZMod s × ZMod s
  let bad (a : ι × ZMod s) : Finset T :=
    univ.filter fun t => ∀ i, ((t (u a.1 i)).1, (t (v a.1 i)).2) ≠ (a.2, a.2)
  have small : #(univ.biUnion bad) < Fintype.card T := by
    refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le (2 ^ k))
    calc
      _ ≤ ∑ a, 2 ^ k * #(bad a) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _a : ι × ZMod s, Fintype.card T :=
        sum_le_sum fun a _ => miss_pairs hs (u a.1) (v a.1) a.2
      _ < _ := by
        rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
        exact Nat.mul_lt_mul_of_pos_right hι Fintype.card_pos
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.biUnion bad) < #(univ : Finset T)
      by simpa using small)
  let B (j : ZMod s) := (univ.filter fun y => (t y).1 = j) ∪ (univ.filter fun y => (t y).2 = j)
  have cost : ∑ j, s * #(B j) ≤ ∑ _j : ZMod s, 2 * Fintype.card Y := by
    rw [← mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul, two_mul]
    apply Nat.mul_le_mul_left
    refine (sum_le_sum fun j _ => card_union_le (univ.filter fun y => (t y).1 = j)
      (univ.filter fun y => (t y).2 = j)).trans ?_
    rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le univ_nonempty cost
  refine ⟨B j, hj, fun a => ?_⟩
  have h : t ∉ bad (a, j) := fun h => ht (mem_biUnion.mpr ⟨(a, j), mem_univ _, h⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_forall, not_not, Prod.mk.injEq] at h
  obtain ⟨i, h₁, h₂⟩ := h
  exact ⟨i, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h₁⟩),
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h₂⟩)⟩

/-- Let a group act faithfully on a finite set of size `n`. Suppose `1 < s` and
`n ^ 2 * s < 2 ^ k`. For every two distinct points `x, y`, suppose there are
`s ^ 2 * k` ordered pairs, with no repeats in either column, such that no element
taking `x` to `y` fixes both entries of any pair. Then there is a base `B` with
`s * B.card ≤ 2 * n`. -/
public theorem base_of_pairs (G : Type*) [Group G] [MulAction G Y] [FaithfulSMul G Y]
    (hs : 1 < s) (hsize : Fintype.card Y ^ 2 * s < 2 ^ k)
    (hpairs : ∀ x y : Y, x ≠ y → ∃ u v : Fin (s ^ 2 * k) ↪ Y,
      ∀ i (g : G), g • x = y → g • u i = u i → g • v i ≠ v i) :
    ∃ B : Finset Y, s * #B ≤ 2 * Fintype.card Y ∧ fixingSubgroup G (B : Set Y) = ⊥ := by
  classical
  let D := {p : Y × Y // p.1 ≠ p.2}
  have hd : Fintype.card D * s < 2 ^ k := by
    have h := Fintype.card_subtype_le (fun p : Y × Y => p.1 ≠ p.2)
    rw [Fintype.card_prod, ← sq] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_right s h) hsize
  choose u v hv using fun p : D => hpairs p.val.1 p.val.2 p.property
  obtain ⟨B, hb, hu⟩ := common_color hs hd u v
  refine ⟨B, hb, eq_bot_iff.mpr fun g hg => ?_⟩
  have hfix := (mem_fixingSubgroup_iff G).mp hg
  apply Subgroup.mem_bot.mpr
  refine FaithfulSMul.eq_of_smul_eq_smul (α := Y) ?_
  intro x
  rw [one_smul]
  by_contra h
  let p : D := ⟨(x, g • x), Ne.symm h⟩
  obtain ⟨i, hi, hj⟩ := hu p
  exact hv p i g rfl (hfix _ hi) (hfix _ hj)

end DistinguishingSet
