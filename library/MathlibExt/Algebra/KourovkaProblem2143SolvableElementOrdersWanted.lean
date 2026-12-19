/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace MathlibExt.Algebra.KourovkaProblem2143SolvableElementOrdersWanted

universe u

/-!
# Kourovka Notebook Problem 21.43

Clause list for the conjecture (hypotheses, side conditions, quantifier domains):
1. `G` is a finite group — quantifier domain `Type*` with `[Group G]` and `[Finite G]`.
2. `k` is a fixed positive integer — quantifier domain `ℕ` with side condition `0 < k`.
3. At least half of the elements of `G` have order exactly `k` —
   `2 * Nat.card { g : G // orderOf g = k } ≥ Nat.card G`.
4. Conclusion: `G` is solvable — `Group.IsSolvable G`.

The `Prop` below is the universal implication (1)–(3) ⇒ (4) over `G` and `k`.
UnsolvedMath record `KOU-21.43`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

/-- Kourovka Notebook Problem 21.43 [KOU-21.43] (New Problems, 21st issue, 2026):
For a fixed positive integer `k`, if at least half of the elements of a finite
group `G` have order `k`, then `G` is solvable. -/
def conjecture : Prop :=
  ∀ (G : Type*) [Group G] [Finite G] (k : ℕ), 0 < k →
    2 * Nat.card { g : G // orderOf g = k } ≥ Nat.card G → Group.IsSolvable G

/-- The alternating group `A₅`, as the even permutations of `Fin 5`. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

/-- `A₅` has `60` elements. -/
private theorem card_A5 : Fintype.card A5 = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- Every element of `A₅` satisfies `a ^ 30 = 1`. -/
theorem pow30 : ∀ a : A5, a ^ 30 = 1 := by decide +kernel

/-- `A₅` has `45` elements with `a ^ 15 = 1`. -/
theorem cnt15 : Fintype.card {a : A5 // a ^ 15 = 1} = 45 := by decide +kernel

/-- `A₅` has `40` elements with `a ^ 10 = 1`. -/
theorem cnt10 : Fintype.card {a : A5 // a ^ 10 = 1} = 40 := by decide +kernel

/-- `A₅` has `36` elements with `a ^ 6 = 1`. -/
theorem cnt6 : Fintype.card {a : A5 // a ^ 6 = 1} = 36 := by decide +kernel

/-- `A₅` is not solvable: it is perfect (`commutator_alternatingGroup_eq_top`) and nontrivial. -/
private theorem A5_not_solvable : ¬ Group.IsSolvable A5 := by
  have : Nontrivial A5 := Fintype.one_lt_card_iff_nontrivial.1 (by rw [card_A5]; norm_num)
  have : Group.IsPerfect A5 := ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  exact Group.IsPerfect.not_isSolvable A5

open Classical in
/-- Counting in a power of a group `A` of order `60` all of whose elements satisfy `a ^ 30 = 1`,
with `45`, `40` and `36` elements satisfying `a ^ 15 = 1`, `a ^ 10 = 1` and `a ^ 6 = 1`: at
least half of the `60 ^ 5` elements of `A ^ 5` have order exactly `30`. A tuple has order `30`
unless all its coordinates satisfy `a ^ 15 = 1`, or all `a ^ 10 = 1`, or all `a ^ 6 = 1`, and
their union has at most `45 ^ 5 + 40 ^ 5 + 36 ^ 5` elements (the identity tuple lies in all three),
fewer than half of `60 ^ 5`. -/
theorem count_lemma {A : Type} [Group A] [Fintype A]
    (hcard : Fintype.card A = 60) (h30 : ∀ a : A, a ^ 30 = 1)
    (c15 : Fintype.card {a : A // a ^ 15 = 1} = 45)
    (c10 : Fintype.card {a : A // a ^ 10 = 1} = 40)
    (c6 : Fintype.card {a : A // a ^ 6 = 1} = 36) :
    60 ^ 5 ≤ 2 * Nat.card { g : Fin 5 → A // orderOf g = 30 } := by
  have pi_card : ∀ P : A → Prop,
      (Finset.univ.filter (fun g : Fin 5 → A => ∀ i, P (g i))).card =
        (Fintype.card {a : A // P a}) ^ 5 := by
    intro P
    rw [← Fintype.card_subtype, Fintype.card_congr Equiv.subtypePiEquivPi, Fintype.card_pi]
    simp
  have hB15 := pi_card (fun a => a ^ 15 = 1)
  have hB10 := pi_card (fun a => a ^ 10 = 1)
  have hB6 := pi_card (fun a => a ^ 6 = 1)
  rw [c15] at hB15
  rw [c10] at hB10
  rw [c6] at hB6
  have hcov : (Finset.univ : Finset (Fin 5 → A)) ⊆
      Finset.univ.filter (fun g : Fin 5 → A => orderOf g = 30) ∪
        Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 15 = 1) ∪
        Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 10 = 1) ∪
        Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 6 = 1) := by
    intro g _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h15 : ∀ i, g i ^ 15 = 1
    · exact Or.inl (Or.inl (Or.inr h15))
    by_cases h10 : ∀ i, g i ^ 10 = 1
    · exact Or.inl (Or.inr h10)
    by_cases h6 : ∀ i, g i ^ 6 = 1
    · exact Or.inr h6
    push Not at h15 h10 h6
    obtain ⟨i15, hi15⟩ := h15
    obtain ⟨i10, hi10⟩ := h10
    obtain ⟨i6, hi6⟩ := h6
    refine Or.inl (Or.inl (Or.inl ?_))
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
    · funext i
      simp [h30]
    · intro p hp hpd
      have hmem : p ∈ Nat.divisors 30 := by simp [hpd]
      have hdiv : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
      rw [hdiv] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hp Nat.not_prime_one
      · intro h
        exact hi15 (by simpa using congrFun h i15)
      · intro h
        exact hi10 (by simpa using congrFun h i10)
      · intro h
        exact hi6 (by simpa using congrFun h i6)
      all_goals exact absurd hp (by norm_num)
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le
    (Finset.univ.filter (fun g : Fin 5 → A => orderOf g = 30) ∪
        Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 15 = 1) ∪
        Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 10 = 1))
    (Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 6 = 1))
  have h3 := Finset.card_union_le
    (Finset.univ.filter (fun g : Fin 5 → A => orderOf g = 30) ∪
        Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 15 = 1))
    (Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 10 = 1))
  have h4 := Finset.card_union_le
    (Finset.univ.filter (fun g : Fin 5 → A => orderOf g = 30))
    (Finset.univ.filter (fun g : Fin 5 → A => ∀ i, g i ^ 15 = 1))
  have hu : (Finset.univ : Finset (Fin 5 → A)).card = 60 ^ 5 := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp [hcard]
  rw [hu] at h1
  have key : 60 ^ 5 ≤ 2 * (Finset.univ.filter (fun g : Fin 5 → A => orderOf g = 30)).card := by
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact key

/-- The group `A₅ ^ 5` (as functions `Fin 5 → A₅`) is not solvable: it maps onto `A₅`. -/
theorem power_not_solvable : ¬ Group.IsSolvable (Fin 5 → A5) := by
  intro h
  exact A5_not_solvable
    (Group.isSolvable_of_surjective (f := Pi.evalMonoidHom (fun _ : Fin 5 => A5) 0)
      (fun a => ⟨fun _ => a, rfl⟩))

/-- At least half of the elements of `A₅ ^ 5` have order exactly `30`. -/
theorem power_many_order_30 :
    Nat.card (Fin 5 → A5) ≤ 2 * Nat.card { g : Fin 5 → A5 // orderOf g = 30 } := by
  have hc := count_lemma (A := A5) card_A5 pow30 (by convert cnt15) (by convert cnt10)
    (by convert cnt6)
  have h2 : Nat.card (Fin 5 → A5) = 60 ^ 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp [card_A5]
  rw [h2]
  exact hc

/-- Lifting `A₅ ^ 5` to any universe keeps at least half of the elements of order `30`. -/
theorem ulift_many_order_30 :
    Nat.card (ULift.{u} (Fin 5 → A5)) ≤
      2 * Nat.card { g : ULift.{u} (Fin 5 → A5) // orderOf g = 30 } := by
  have hsub : Nat.card { g : ULift.{u} (Fin 5 → A5) // orderOf g = 30 } =
      Nat.card { g : Fin 5 → A5 // orderOf g = 30 } := by
    refine Nat.card_congr (Equiv.subtypeEquiv Equiv.ulift ?_)
    intro g
    rw [← MulEquiv.orderOf_eq (MulEquiv.ulift (α := Fin 5 → A5)) g]
    rfl
  rw [Nat.card_ulift, hsub]
  exact power_many_order_30

/-- Lifting `A₅ ^ 5` to any universe keeps it non-solvable. -/
theorem ulift_not_solvable : ¬ Group.IsSolvable (ULift.{u} (Fin 5 → A5)) := by
  intro h
  exact power_not_solvable
    (Group.isSolvable_of_surjective (f := (MulEquiv.ulift (α := Fin 5 → A5)).toMonoidHom)
      (MulEquiv.ulift (α := Fin 5 → A5)).surjective)

/--
Resolved false: for `k = 30`, at least half of the elements of `A₅ ^ 5` have order `30`, but the
group is not solvable, so `conjecture` fails. This is the `N = 5` case of the source's stronger
result, which gives the exact number of elements of order 30 in `A₅^N` as
`60^N − 45^N − 40^N − 36^N + 25^N + 21^N + 16^N − 1`, more than half of `60^N` for `N ≥ 5`
(L. Tae Young, letter of 9 January 2026, recorded in the Kourovka Notebook, arXiv:1401.0300v49,
which marks Problem 21.43 solved). That formula is not proved here; only the lower bound for
`N = 5` is. R. McCulloch and L. Tae Young (arXiv:2602.19340, 2026) study for which k the
conjecture holds. Source: R. McCulloch and L. Tae Young, Finite groups with many
elements of the same order, arXiv:2602.19340 (2026), https://arxiv.org/abs/2602.19340; E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (20 October 2026), Problem 21.43, https://arxiv.org/abs/1401.0300v49.
Moved from `OpenConjectures/Algebra/KourovkaProblem2143SolvableElementOrders`.

Proof: take `k = 30` and `G = A₅ ^ 5` (functions `Fin 5 → A₅`, lifted to the universe of `G` by
`ULift` through `MulEquiv.ulift`). `A₅` has `60` elements, all with `a ^ 30 = 1`, and `45`, `40`,
`36` elements with `a ^ 15 = 1`, `a ^ 10 = 1`, `a ^ 6 = 1` (checked by `decide +kernel`). A
tuple whose order is not `30` has all coordinates in one of these three sets, so at most
`45 ^ 5 + 40 ^ 5 + 36 ^ 5 < 60 ^ 5 / 2` tuples miss order `30`, and `2 * #{order 30} ≥ 60 ^ 5`
(`power_many_order_30`). `A₅ ^ 5` maps onto `A₅`, which is simple and not commutative, hence not
solvable (`power_not_solvable`). The two facts contradict `conjecture`.
-/
theorem conjecture_refuted : ¬ conjecture := fun h =>
  ulift_not_solvable (h (ULift (Fin 5 → A5)) 30 (by norm_num) ulift_many_order_30)

end MathlibExt.Algebra.KourovkaProblem2143SolvableElementOrdersWanted
