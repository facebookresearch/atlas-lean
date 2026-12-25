/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic.IntervalCases
import MathlibExt.GroupTheory.FiniteAbelian.SubgroupCount

/-!
# Sharp lower bound on maximal distinct sum-free sets

Let $G$ be the product of an odd-order finite abelian group, $r_1$ cyclic factors of orders
$2^{\alpha_i}$ with $\alpha_i \ge 2$, and $r_2$ factors of order two, with $r = r_1 + r_2 \ge 1$.
Every index-two subgroup $H$ and $s \in H[2]$ gives a family of block choices on $G \setminus H$
extending to distinct maximal distinct sum-free sets, with pairwise overlaps across $(H, s)$
bounded by an exponentially small fraction once $n = |G|$ and $n / 2^r$ are sufficiently large.
-/

namespace MetaMathlibExt

open Finset
open scoped AddSubgroup

section Helpers

variable {G : Type*} [AddCommGroup G]

private theorem dsf_mono {S T : Set G} (h : IsDistinctSumFreeSet T) (hST : S ⊆ T) :
    IsDistinctSumFreeSet S :=
  fun x hx y hy hxy h1 h2 hz => h x (hST hx) y (hST hy) hxy h1 h2 (hST hz)

private theorem card_le_maxDistinctSumFreeCount [Finite G] {ι : Type*} [Fintype ι]
    (S : ι → Set G) (hS : ∀ i, IsDistinctSumFreeSet (S i))
    (hinc : ∀ i j, i ≠ j → ¬ IsDistinctSumFreeSet (S i ∪ S j)) :
    Fintype.card ι ≤ maxDistinctSumFreeCount G := by
  classical
  let := Fintype.ofFinite G
  choose M hsub hmax using fun i => Finite.exists_le_maximal (hS i)
  let extend (i : ι) : {T : Set G | Maximal IsDistinctSumFreeSet T} := ⟨M i, hmax i⟩
  have inj : Function.Injective extend := by
    intro i j h
    by_contra hne
    have hM : M i = M j := congrArg Subtype.val h
    exact hinc i j hne (dsf_mono (hmax j).prop (Set.union_subset (hM ▸ hsub i) (hsub j)))
  have := Fintype.card_le_of_injective extend inj
  rw [maxDistinctSumFreeCount, ← Set.fintypeCard_eq_ncard]
  simpa using this

private abbrev Odd' (ψ : G →+ ZMod 2) := {x : G // ψ x = 1}

private def blockRel (s x y : G) : Prop :=
  (y - x = 0 ∨ y - x = s) ∨ (y + x = 0 ∨ y + x = s)

private theorem blockRel_equivalence {s : G} (hs : s + s = 0) :
    Equivalence (blockRel s : G → G → Prop) where
  refl _ := Or.inl (Or.inl (sub_self _))
  symm {x y} h := by
    have hs' : -s = s := neg_eq_of_add_eq_zero_left hs
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inl (by rw [← neg_sub, h, neg_zero]))
    · exact Or.inl (Or.inr (by rw [← neg_sub, h, hs']))
    · exact Or.inr (Or.inl (by rw [add_comm, h]))
    · exact Or.inr (Or.inr (by rw [add_comm, h]))
  trans {x _y w} h₁ h₂ := by
    have hs' : -s = s := neg_eq_of_add_eq_zero_left hs
    have e1 : w - x = (w - _y) + (_y - x) := by abel
    have e2 : w + x = (w + _y) - (_y - x) := by abel
    have e3 : w + x = (w - _y) + (_y + x) := by abel
    have e4 : w - x = (w + _y) - (_y + x) := by abel
    rcases h₁ with (h₁ | h₁) | (h₁ | h₁) <;>
      rcases h₂ with (h₂ | h₂) | (h₂ | h₂)
    · exact Or.inl (Or.inl (by rw [e1, h₁, h₂, add_zero]))
    · exact Or.inl (Or.inr (by rw [e1, h₁, h₂, add_zero]))
    · exact Or.inr (Or.inl (by rw [e2, h₁, h₂, sub_zero]))
    · exact Or.inr (Or.inr (by rw [e2, h₁, h₂, sub_zero]))
    · exact Or.inl (Or.inr (by rw [e1, h₁, h₂, zero_add]))
    · exact Or.inl (Or.inl (by rw [e1, h₁, h₂, hs]))
    · exact Or.inr (Or.inr (by rw [e2, h₁, h₂, zero_sub, hs']))
    · exact Or.inr (Or.inl (by rw [e2, h₁, h₂, sub_self]))
    · exact Or.inr (Or.inl (by rw [e3, h₁, h₂, add_zero]))
    · exact Or.inr (Or.inr (by rw [e3, h₁, h₂, add_zero]))
    · exact Or.inl (Or.inl (by rw [e4, h₁, h₂, sub_zero]))
    · exact Or.inl (Or.inr (by rw [e4, h₁, h₂, sub_zero]))
    · exact Or.inr (Or.inr (by rw [e3, h₁, h₂, zero_add]))
    · exact Or.inr (Or.inl (by rw [e3, h₁, h₂, hs]))
    · exact Or.inl (Or.inr (by rw [e4, h₁, h₂, zero_sub, hs']))
    · exact Or.inl (Or.inl (by rw [e4, h₁, h₂, sub_self]))

private def blockSetoid (ψ : G →+ ZMod 2) {s : G} (hs : s + s = 0) : Setoid (Odd' ψ) where
  r x y := blockRel s (x : G) y
  iseqv := ⟨fun _ => (blockRel_equivalence hs).refl _,
    fun h => (blockRel_equivalence hs).symm h,
    fun h₁ h₂ => (blockRel_equivalence hs).trans h₁ h₂⟩

private theorem psi_neg_one (ψ : G →+ ZMod 2) (x : G) (hx : ψ x = 1) : ψ (-x) = 1 := by
  rw [map_neg, hx]; decide

open Classical in
private noncomputable def blockFinset (s x : G) : Finset G := {x, x + s, -x, -x + s}

open Classical in
private theorem blockRel_iff_mem {s : G} (x y : G) :
    blockRel s x y ↔ y ∈ blockFinset s x := by
  simp only [blockRel, blockFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (by rw [← h]; abel))
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (sub_self _))
    · exact Or.inl (Or.inr (by abel))
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (by abel))

open Classical in
private theorem mem_blockFinset_psi (ψ : G →+ ZMod 2) {s : G} (hψs : ψ s = 0)
    {x y : G} (hx : ψ x = 1) (hy : y ∈ blockFinset s x) : ψ y = 1 := by
  simp only [blockFinset, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact hx
  · rw [map_add, hx, hψs, add_zero]
  · exact psi_neg_one ψ x hx
  · rw [map_add, psi_neg_one ψ x hx, hψs, add_zero]

open Classical in
private theorem card_blockFinset_zero_eq_one {x : G} (hx : x + x = 0) :
    (blockFinset 0 x).card = 1 := by
  have hnx : -x = x := (eq_neg_of_add_eq_zero_left hx).symm
  have hb : blockFinset 0 x = {x} := by
    ext y; simp only [blockFinset, add_zero, mem_insert, mem_singleton, hnx]; tauto
  rw [hb, Finset.card_singleton]

open Classical in
private theorem card_blockFinset_zero_eq_two {x : G} (hx : x + x ≠ 0) :
    (blockFinset 0 x).card = 2 := by
  have hnx : x ≠ -x := fun h => hx (by calc x + x = x + -x := by rw [← h]
    _ = 0 := add_neg_cancel x)
  have hb : blockFinset 0 x = {x, -x} := by
    ext y; simp only [blockFinset, add_zero, mem_insert, mem_singleton]; tauto
  rw [hb, Finset.card_pair hnx]

open Classical in
private theorem card_blockFinset_ne_zero_eq_two {s x : G} (hs : s + s = 0)
    (hs0 : s ≠ 0) (hx : x + x = 0 ∨ x + x = s) : (blockFinset s x).card = 2 := by
  have hxs : x ≠ x + s := fun h => hs0 (by simpa using h.symm)
  have hm : -x = x ∨ -x = x + s := by
    rcases hx with hx | hx
    · exact Or.inl (eq_neg_of_add_eq_zero_left hx).symm
    · exact Or.inr (eq_neg_of_add_eq_zero_left (by rw [add_right_comm, hx, hs])).symm
  have hb : blockFinset s x = {x, x + s} := by
    ext y
    simp only [blockFinset, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact hm
      · rcases hm with h | h
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, add_assoc, hs, add_zero])
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  rw [hb, Finset.card_pair hxs]

open Classical in
private theorem card_blockFinset_ne_zero_eq_four {s x : G} (hs : s + s = 0)
    (hs0 : s ≠ 0) (hx0 : x + x ≠ 0) (hxs' : x + x ≠ s) : (blockFinset s x).card = 4 := by
  have hxs : x ≠ x + s := fun h => hs0 (by simpa using h.symm)
  have hnxs : -x ≠ -x + s := fun h => hs0 (by simpa using h.symm)
  have hm1 : -x ≠ x := fun h => hx0 (calc x + x = -x + x := by rw [h]
    _ = 0 := neg_add_cancel x)
  have hm2 : -x ≠ x + s := fun h => hxs' (calc
    x + x = x + x + (s + s) := by rw [hs, add_zero]
    _ = x + (x + s) + s := by abel
    _ = 0 + s := by rw [← h, add_neg_cancel]
    _ = s := zero_add s)
  have h1 : -x + s ≠ x := fun h => hm2 (by
    have := congrArg (· + s) h
    rw [add_assoc, hs, add_zero] at this
    exact this)
  have h2 : -x + s ≠ x + s := fun h => hm1 (by simpa using h)
  have n1 : x ∉ ({x + s, -x, -x + s} : Finset G) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hxs, hm1.symm, h1.symm⟩
  have n2 : x + s ∉ ({-x, -x + s} : Finset G) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hm2.symm, h2.symm⟩
  rw [blockFinset, Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
    Finset.card_pair hnxs]

open Classical in
private theorem card_blockFinset {s : G} (hs : s + s = 0) (x : G) :
    (blockFinset s x).card = 1 ∨ (blockFinset s x).card = 2 ∨ (blockFinset s x).card = 4 := by
  by_cases hs0 : s = 0
  · subst hs0
    by_cases hx : x + x = 0
    · exact Or.inl (card_blockFinset_zero_eq_one hx)
    · exact Or.inr (Or.inl (card_blockFinset_zero_eq_two hx))
  · by_cases hx : x + x = 0 ∨ x + x = s
    · exact Or.inr (Or.inl (card_blockFinset_ne_zero_eq_two hs hs0 hx))
    · push Not at hx
      exact Or.inr (Or.inr (card_blockFinset_ne_zero_eq_four hs hs0 hx.1 hx.2))

open Classical in
private theorem card_blockFinset_le_four {s : G} (hs : s + s = 0) (x : G) :
    (blockFinset s x).card ≤ 4 := by
  rcases card_blockFinset hs x with h | h | h <;> omega

private theorem card_odd_mul_two [Fintype G] (ψ : G →+ ZMod 2)
    (hψ : Function.Surjective ψ) :
    Fintype.card (Odd' ψ) * 2 = Fintype.card G := by
  classical
  obtain ⟨g, hg⟩ := hψ 1
  have h1 : Fintype.card {x : G // ψ x = 1} = Fintype.card {x : G // ψ x = 0} := by
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1 - g, by rw [map_sub, x.2, hg, sub_self]⟩
        invFun := fun x => ⟨x.1 + g, by rw [map_add, x.2, hg, zero_add]⟩
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  have hcompl : Fintype.card {x : G // ¬ ψ x = 1} = Fintype.card {x : G // ψ x = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · intro h
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ x) with h' | h'
      · exact h'
      · exact absurd h' h
    · intro h; rw [h]; decide
  have := Fintype.card_subtype_compl (fun x : G => ψ x = 1)
  change Fintype.card {x : G // ψ x = 1} * 2 = _
  omega

private abbrev Fiber (ψ : G →+ ZMod 2) {s : G} (hs : s + s = 0)
    (q : Quotient (blockSetoid ψ hs)) :=
  {x : Odd' ψ // Quotient.mk (blockSetoid ψ hs) x = q}

private abbrev BlockChoice (ψ : G →+ ZMod 2) {s : G} (hs : s + s = 0) :=
  ∀ q : Quotient (blockSetoid ψ hs), Fiber ψ hs q

private def seed (ψ : G →+ ZMod 2) {s : G} (hs : s + s = 0)
    (c : BlockChoice ψ hs) : Set G :=
  {0, s} ∪ Set.range fun q => ((c q).1 : G)

open Classical in
private theorem card_fiber_eq [Fintype G] (ψ : G →+ ZMod 2) {s : G}
    (hψs : ψ s = 0) (hs : s + s = 0) (x : Odd' ψ) :
    Fintype.card (Fiber ψ hs (Quotient.mk (blockSetoid ψ hs) x)) =
      (blockFinset s (x : G)).card := by
  let r := blockSetoid ψ hs
  have hr : ∀ a b : Odd' ψ, Quotient.mk r a = Quotient.mk r b ↔
      (b : G) ∈ blockFinset s (a : G) := fun a b => by
    rw [Quotient.eq]; exact blockRel_iff_mem _ _
  rw [← Fintype.card_coe (blockFinset s (x : G))]
  refine Fintype.card_congr
    { toFun := fun y => ⟨(y.1 : G), (hr x y.1).mp y.2.symm⟩
      invFun := fun g => ⟨⟨g.1, mem_blockFinset_psi ψ hψs x.2 g.2⟩,
        ((hr x ⟨g.1, mem_blockFinset_psi ψ hψs x.2 g.2⟩).mpr g.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
private theorem card_fiber_eq_out [Fintype G] (ψ : G →+ ZMod 2) {s : G}
    (hψs : ψ s = 0) (hs : s + s = 0) (q : Quotient (blockSetoid ψ hs)) :
    Fintype.card (Fiber ψ hs q) = (blockFinset s (q.out : G)).card := by
  conv_lhs => rw [← Quotient.out_eq q]
  exact card_fiber_eq ψ hψs hs q.out

open Classical in
private theorem card_fiber_pos [Fintype G] (ψ : G →+ ZMod 2) {s : G}
    (hψs : ψ s = 0) (hs : s + s = 0) (q : Quotient (blockSetoid ψ hs)) :
    0 < Fintype.card (Fiber ψ hs q) := by
  rw [card_fiber_eq_out ψ hψs hs q]
  exact Finset.card_pos.mpr ⟨(q.out : G), by simp [blockFinset]⟩

open Classical in
private theorem card_fiber_le_four [Fintype G] (ψ : G →+ ZMod 2) {s : G}
    (hψs : ψ s = 0) (hs : s + s = 0) (q : Quotient (blockSetoid ψ hs)) :
    Fintype.card (Fiber ψ hs q) ≤ 4 := by
  rw [card_fiber_eq_out ψ hψs hs q]
  exact card_blockFinset_le_four hs _

private theorem seed_isDistinctSumFree (ψ : G →+ ZMod 2) {s : G}
    (hψs : ψ s = 0) (hs : s + s = 0) (c : BlockChoice ψ hs) :
    IsDistinctSumFreeSet (seed ψ hs c) := by
  let r := blockSetoid ψ hs
  have hr : ∀ x y : Odd' ψ, Quotient.mk r x = Quotient.mk r y ↔ (y : G) ∈ blockFinset s x :=
    fun x y => by rw [Quotient.eq]; exact blockRel_iff_mem _ _
  have hval : ∀ q, ψ (((c q).1 : Odd' ψ) : G) = 1 := fun q => (c q).1.2
  have one (q q' : Quotient r) (h : (((c q').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1)) :
      (((c q').1 : Odd' ψ) : G) = ((c q).1 : G) := by
    have hq : q = q' := by rw [← (c q).2, ← (c q').2]; exact (hr _ _).mpr h
    subst hq; rfl
  have hψ0 : ψ (0 : G) = 0 := map_zero ψ
  intro x hx y hy hxy h1 h2 hz
  simp only [seed, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hx hy hz
  rcases hx with (hx0 | hxs) | ⟨q, rfl⟩
  · exact h2 (by rw [hx0, zero_add])
  · rcases hy with (hy0 | hys) | ⟨q', rfl⟩
    · exact h1 (by rw [hy0, add_zero])
    · exact hxy (hxs.trans hys.symm)
    · rw [hxs] at h1 h2 hz hxy
      rcases hz with (hz | hz) | ⟨q'', hz⟩
      · have := congrArg ψ hz; simp only [map_add, hψs, hval, hψ0] at this
        exact absurd this (by decide)
      · have := congrArg ψ hz; simp only [map_add, hψs, hval] at this
        exact absurd this (by decide)
      · have hm : (((c q'').1 : Odd' ψ) : G) ∈ blockFinset s ((c q').1) := by
          rw [hz]; simp [blockFinset, add_comm]
        exact h2 ((one q' q'' hm).symm.trans hz |>.symm)
  · rcases hy with (hy0 | hys) | ⟨q', rfl⟩
    · exact h1 (by rw [hy0, add_zero])
    · rw [hys] at h1 h2 hz hxy
      rcases hz with (hz | hz) | ⟨q'', hz⟩
      · have := congrArg ψ hz; simp only [map_add, hψs, hval, hψ0] at this
        exact absurd this (by decide)
      · have := congrArg ψ hz; simp only [map_add, hψs, hval] at this
        exact absurd this (by decide)
      · have hm : (((c q'').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1) := by
          rw [hz]; simp [blockFinset]
        exact h1 ((one q q'' hm).symm.trans hz |>.symm)
    · rcases hz with (hz | hz) | ⟨q'', hz⟩
      · have hm : (((c q').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1) := by
          simp only [blockFinset, mem_insert, mem_singleton]
          right; right; left; exact eq_neg_of_add_eq_zero_right hz
        exact hxy (one q q' hm).symm
      · have hm : (((c q').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1) := by
          simp only [blockFinset, mem_insert, mem_singleton]
          right; right; right
          exact calc ((c q').1 : G)
              = -((c q).1 : G) + (((c q).1 : G) + ((c q').1 : G)) := by abel
            _ = -((c q).1 : G) + s := congrArg (-((c q).1 : G) + ·) hz
        exact hxy (one q q' hm).symm
      · have hsum := congrArg ψ hz
        rw [map_add, hval q, hval q', hval q''] at hsum
        exact absurd hsum (by decide)

private theorem seed_incompat_same (ψ : G →+ ZMod 2) {s : G}
    (hψs : ψ s = 0) (hs : s + s = 0) {c c' : BlockChoice ψ hs} (hne : c ≠ c') :
    ¬ IsDistinctSumFreeSet (seed ψ hs c ∪ seed ψ hs c') := by
  let r := blockSetoid ψ hs
  have hr : ∀ x y : Odd' ψ,
      Quotient.mk r x = Quotient.mk r y ↔
        (y : G) ∈ blockFinset s x :=
    fun x y => by rw [Quotient.eq]; exact blockRel_iff_mem _ _
  have hval : ∀ (d : BlockChoice ψ hs) q, ψ (((d q).1 : Odd' ψ) : G) = 1 :=
    fun d q => (d q).1.2
  have hψ0 : ψ (0 : G) = 0 := map_zero ψ
  intro hfree
  obtain ⟨q, hq⟩ : ∃ q, c q ≠ c' q := by
    by_contra h; push Not at h; exact hne (funext h)
  set u : G := (((c q).1 : Odd' ψ) : G)
  set u' : G := (((c' q).1 : Odd' ψ) : G)
  have huu : u ≠ u' := fun h => hq (Subtype.ext (Subtype.ext h))
  have hblock : u' ∈ blockFinset s u :=
    (hr _ _).mp ((c q).2.trans (c' q).2.symm)
  have hus : ψ u = 1 := hval c q
  have hus' : ψ u' = 1 := hval c' q
  have mu : u ∈ seed ψ hs c ∪ seed ψ hs c' := Or.inl (Or.inr ⟨q, rfl⟩)
  have mu' : u' ∈ seed ψ hs c ∪ seed ψ hs c' := Or.inr (Or.inr ⟨q, rfl⟩)
  have m0 : (0 : G) ∈ seed ψ hs c ∪ seed ψ hs c' := Or.inl (Or.inl (Or.inl rfl))
  have ms : s ∈ seed ψ hs c ∪ seed ψ hs c' := Or.inl (Or.inl (Or.inr rfl))
  have hne0 : ∀ g : G, ψ g = 1 → g ≠ 0 := fun g hg h => by
    rw [h, hψ0] at hg; exact absurd hg (by decide)
  have hnes : ∀ g : G, ψ g = 1 → g ≠ s := fun g hg h => by
    rw [h, hψs] at hg; exact absurd hg (by decide)
  simp only [blockFinset, mem_insert, mem_singleton] at hblock
  rcases hblock with h | h | h | h
  · exact huu h.symm
  · refine hfree u mu s ms (hnes u hus) (fun e => huu (by rw [h, e])) ?_ (h ▸ mu')
    intro e; have := congrArg ψ e; rw [map_add, hus, hψs] at this
    exact absurd this (by decide)
  · refine hfree u mu u' mu' huu (fun e => hne0 u hus ?_) (fun e => hne0 u' hus' ?_) ?_
    · rw [h] at e; rw [← e]; abel
    · rw [h] at e ⊢; rw [← e]; abel
    · rw [h, add_neg_cancel]; exact m0
  · refine hfree u mu u' mu' huu (fun e => hnes u hus ?_) (fun e => hnes u' hus' ?_) ?_
    · rw [h] at e; rw [← e]; abel
    · rw [h] at e ⊢; rw [← e]; abel
    · rw [h]; abel_nf; exact ms

open Classical in
private theorem card_blockChoice_ne_zero [Fintype G] (ψ : G →+ ZMod 2)
    (hψ : Function.Surjective ψ) {s : G} (hψs : ψ s = 0) (hs : s + s = 0) (hs0 : s ≠ 0) :
    (Fintype.card (BlockChoice ψ hs) : ℝ) = (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
  let r := blockSetoid ψ hs
  have hsum : Fintype.card (Odd' ψ) = ∑ q : Quotient r, Fintype.card (Fiber ψ hs q) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
  have hcq : ∀ q : Quotient r,
      Fintype.card (Fiber ψ hs q) = 2 ∨ Fintype.card (Fiber ψ hs q) = 4 := by
    intro q
    rw [card_fiber_eq_out ψ hψs hs q]
    rcases card_blockFinset hs (q.out : G) with h | h | h
    · exfalso
      have hne : (q.out : G) ≠ (q.out : G) + s := fun e => hs0 (by simpa using e.symm)
      have heq := Finset.card_le_one.mp h.le (q.out : G) (by simp [blockFinset])
        ((q.out : G) + s) (by simp [blockFinset])
      exact hne heq
    · exact Or.inl h
    · exact Or.inr h
  let d : Quotient r → ℕ := fun q => if Fintype.card (Fiber ψ hs q) = 2 then 1 else 2
  have hd_val : ∀ q, Fintype.card (Fiber ψ hs q) = 2 ^ d q := fun q => by
    rcases hcq q with h | h <;> simp [d, h]
  have hC : Fintype.card (BlockChoice ψ hs) = 2 ^ ∑ q : Quotient r, d q := by
    rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => hd_val q
  have hodd : Fintype.card (Odd' ψ) = 2 * ∑ q : Quotient r, d q := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases hcq q with h | h <;> simp [d, h]
  have hG : (Fintype.card G : ℝ) / 4 = ((∑ q : Quotient r, d q : ℕ) : ℝ) := by
    have hmul := card_odd_mul_two ψ hψ
    rw [hodd] at hmul
    have hmulR : (Fintype.card G : ℝ) = 4 * ((∑ q : Quotient r, d q : ℕ) : ℝ) := by
      exact_mod_cast (by linarith : Fintype.card G = 4 * ∑ q : Quotient r, d q)
    linarith
  rw [hC, hG, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

open Classical in
private theorem card_blockChoice_zero [Fintype G] (ψ : G →+ ZMod 2)
    (hψ : Function.Surjective ψ) :
    let hs : (0 : G) + 0 = 0 := add_zero 0
    (Fintype.card (BlockChoice ψ hs) : ℝ) =
      (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 -
        (Nat.card {x : G // x + x = 0 ∧ ψ x = 1} : ℝ) / 2) := by
  intro hs
  let r := blockSetoid ψ hs
  have hsum : Fintype.card (Odd' ψ) = ∑ q : Quotient r, Fintype.card (Fiber ψ hs q) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
  have hcq : ∀ q : Quotient r,
      Fintype.card (Fiber ψ hs q) = 1 ∨ Fintype.card (Fiber ψ hs q) = 2 := by
    intro q
    rw [card_fiber_eq_out ψ (map_zero ψ) hs q]
    by_cases hx : (q.out : G) + (q.out : G) = 0
    · exact Or.inl (card_blockFinset_zero_eq_one hx)
    · exact Or.inr (card_blockFinset_zero_eq_two hx)
  let Q₁ := univ.filter fun q : Quotient r => Fintype.card (Fiber ψ hs q) = 1
  let Q₂ := univ.filter fun q : Quotient r => Fintype.card (Fiber ψ hs q) = 2
  have hQ_part : univ = Q₁ ∪ Q₂ := by
    ext q
    simp only [mem_univ, Q₁, Q₂, mem_union, mem_filter, true_and, true_iff]
    exact hcq q
  have hQ_disj : Disjoint Q₁ Q₂ := by
    refine disjoint_left.mpr fun q h1 h2 => ?_
    simp only [Q₁, Q₂, mem_filter] at h1 h2; omega
  have hQ₁ : Q₁.card = (univ.filter fun x : G => x + x = 0 ∧ ψ x = 1).card := by
    refine Finset.card_bij
      (fun q _ => ((q.out : Odd' ψ) : G))
      (fun q hq => by
        have h1 : Fintype.card (Fiber ψ hs q) = 1 := (mem_filter.mp hq).2
        rw [card_fiber_eq_out ψ (map_zero ψ) hs q] at h1
        have hnx : -(q.out : G) = (q.out : G) :=
          Finset.card_le_one.mp h1.le (-(q.out : G)) (by simp [blockFinset])
            (q.out : G) (by simp [blockFinset])
        refine mem_filter.mpr ⟨mem_univ _, ?_, q.out.2⟩
        calc (q.out : G) + (q.out : G) = -(q.out : G) + (q.out : G) := by rw [hnx]
          _ = 0 := neg_add_cancel _)
      (fun a _ b _ heq => by
        have heq' : a.out = b.out := Subtype.ext heq
        rw [← Quotient.out_eq a, ← Quotient.out_eq b, heq'])
      (fun x hx => by
        obtain ⟨hx0, hx1⟩ := (mem_filter.mp hx).2
        let x' : Odd' ψ := ⟨x, hx1⟩
        refine ⟨Quotient.mk r x', mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [card_fiber_eq ψ (map_zero ψ) hs x']
          exact card_blockFinset_zero_eq_one hx0
        · have hmem : ((Quotient.mk r x').out : G) ∈ blockFinset 0 x := by
            have := Quotient.eq.mp (Quotient.out_eq (Quotient.mk r x')).symm
            exact (blockRel_iff_mem _ _).mp this
          have hnx : -x = x := (eq_neg_of_add_eq_zero_left hx0).symm
          simp only [blockFinset, add_zero, hnx, mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h | h <;> exact h)
  have hC : Fintype.card (BlockChoice ψ hs) = 2 ^ Q₂.card := by
    rw [Fintype.card_pi, ← prod_filter_mul_prod_filter_not (s := univ)
      (p := fun q : Quotient r => Fintype.card (Fiber ψ hs q) = 1)]
    have hp1 : ∏ q ∈ Q₁, Fintype.card (Fiber ψ hs q) = 1 :=
      prod_eq_one fun q hq => (mem_filter.mp hq).2
    have hnot : (univ.filter fun q : Quotient r => ¬ Fintype.card (Fiber ψ hs q) = 1) = Q₂ := by
      ext q; simp only [mem_filter, mem_univ, true_and, Q₂]
      rcases hcq q with h | h <;> simp [h]
    rw [show univ.filter (fun q => Fintype.card (Fiber ψ hs q) = 1) = Q₁ from rfl, hp1, one_mul,
      hnot]
    calc ∏ q ∈ Q₂, Fintype.card (Fiber ψ hs q) = ∏ _q ∈ Q₂, 2 :=
          prod_congr rfl fun q hq => (mem_filter.mp hq).2
      _ = 2 ^ Q₂.card := prod_const 2
  have hodd : Fintype.card (Odd' ψ) = Q₁.card + 2 * Q₂.card := by
    rw [hsum]
    conv_lhs => rw [hQ_part]
    rw [sum_union hQ_disj]
    have s1 : ∑ q ∈ Q₁, Fintype.card (Fiber ψ hs q) = Q₁.card := by
      calc ∑ q ∈ Q₁, Fintype.card (Fiber ψ hs q) = ∑ _q ∈ Q₁, 1 :=
            sum_congr rfl fun q hq => (mem_filter.mp hq).2
        _ = Q₁.card := by simp
    have s2 : ∑ q ∈ Q₂, Fintype.card (Fiber ψ hs q) = 2 * Q₂.card := by
      calc ∑ q ∈ Q₂, Fintype.card (Fiber ψ hs q) = ∑ _q ∈ Q₂, 2 :=
            sum_congr rfl fun q hq => (mem_filter.mp hq).2
        _ = 2 * Q₂.card := by simp [mul_comm]
    rw [s1, s2]
  have hexp : (Fintype.card G : ℝ) / 4 -
      (Nat.card {x : G // x + x = 0 ∧ ψ x = 1} : ℝ) / 2 = (Q₂.card : ℝ) := by
    have hmul : Fintype.card (Odd' ψ) * 2 = Fintype.card G := card_odd_mul_two ψ hψ
    rw [hodd, hQ₁] at hmul
    have hcard_eq : (univ.filter fun x : G => x + x = 0 ∧ ψ x = 1).card =
        Nat.card {x : G // x + x = 0 ∧ ψ x = 1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hmR : (Nat.card {x : G // x + x = 0 ∧ ψ x = 1} : ℝ) * 2 +
        (Q₂.card : ℝ) * 4 = Fintype.card G := by
      rw [← hcard_eq]
      exact_mod_cast (by linarith :
        (univ.filter fun x : G => x + x = 0 ∧ ψ x = 1).card * 2 + Q₂.card * 4 =
          Fintype.card G)
    linarith
  rw [hC, hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

open Classical in
private theorem two_sum_card_le [Fintype G] (a : G) :
    (univ.filter fun x : G => x + x = a).card ≤ (univ.filter fun x : G => x + x = 0).card := by
  by_cases hne : (univ.filter fun x : G => x + x = a).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : x₀ + x₀ = a := (mem_filter.mp hx₀).2
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) (fun x hx => ?_) ?_
    · rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      calc (x - x₀) + (x - x₀) = (x + x) - (x₀ + x₀) := by abel
        _ = 0 := by rw [hx.2, hx₀', sub_self]
    · intro x _ y _ h; exact sub_left_injective h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

open Classical in
private theorem parity_quad_card [Fintype G] (ψ₁ ψ₂ : G →+ ZMod 2)
    (h1 : Function.Surjective ψ₁) (h2 : Function.Surjective ψ₂) (hne : ψ₁ ≠ ψ₂) :
    (univ.filter fun x : G => ψ₁ x = 0 ∧ ψ₂ x = 1).card * 4 = Fintype.card G := by
  have ker_ne : ψ₁.ker ≠ ψ₂.ker := by
    intro hk
    apply hne
    ext x
    have iff0 : ψ₁ x = 0 ↔ ψ₂ x = 0 := by
      change x ∈ ψ₁.ker ↔ x ∈ ψ₂.ker; rw [hk]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ₁ x) with h | h <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ₂ x) with h' | h'
    · rw [h, h']
    · exact absurd (iff0.mp h) (by rw [h']; decide)
    · exact absurd (iff0.mpr h') (by rw [h]; decide)
    · rw [h, h']
  have card_ker (ψ : G →+ ZMod 2) (hs : Function.Surjective ψ) :
      (univ.filter fun x : G => ψ x = 0).card * 2 = Fintype.card G := by
    have := card_odd_mul_two ψ hs
    have hsum : (univ.filter fun x : G => ψ x = 0).card +
        (univ.filter fun x : G => ψ x = 1).card = Fintype.card G := by
      have hp : (univ.filter fun x : G => ψ x = 1) =
          univ.filter fun x : G => ¬ (ψ x = 0) := by
        ext x
        simp only [mem_filter, mem_univ, true_and]
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ x) with h | h <;> simp [h]
      rw [hp]
      exact Finset.card_filter_add_card_filter_not _
    change Fintype.card {x : G // ψ x = 1} * 2 = Fintype.card G at this
    rw [Fintype.card_subtype] at this
    omega
  have exists_diff (φ₁ φ₂ : G →+ ZMod 2) (hs1 : Function.Surjective φ₁)
      (hs2 : Function.Surjective φ₂) (hk : φ₁.ker ≠ φ₂.ker) :
      ∃ g : G, φ₁ g = 0 ∧ φ₂ g = 1 := by
    by_contra h
    push Not at h
    have sub : φ₁.ker ≤ φ₂.ker := fun x hx => by
      change φ₁ x = 0 at hx
      change φ₂ x = 0
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (φ₂ x) with h0 | h1'
      · exact h0
      · exact absurd h1' (h x hx)
    have hcard_le : (univ.filter fun x : G => φ₁ x = 0).card =
        (univ.filter fun x : G => φ₂ x = 0).card := by
      have c1 := card_ker φ₁ hs1
      have c2 := card_ker φ₂ hs2
      omega
    have heq_set : (univ.filter fun x : G => φ₁ x = 0) =
        univ.filter fun x : G => φ₂ x = 0 :=
      Finset.eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
        ⟨mem_univ _, sub ((mem_filter.mp hx).2)⟩) hcard_le.ge
    apply hk
    ext x
    change φ₁ x = 0 ↔ φ₂ x = 0
    have hmem := Finset.ext_iff.mp heq_set x
    simpa only [mem_filter, mem_univ, true_and] using hmem
  obtain ⟨g₀₁, hg₀₁_0, hg₀₁_1⟩ := exists_diff ψ₁ ψ₂ h1 h2 ker_ne
  obtain ⟨g₁₀, hg₁₀_0, hg₁₀_1⟩ := exists_diff ψ₂ ψ₁ h2 h1 ker_ne.symm
  let A (a b : ZMod 2) := univ.filter fun x : G => ψ₁ x = a ∧ ψ₂ x = b
  have bij00 : (A 0 0).card = (A 0 1).card := Finset.card_bij
    (fun x _ => x + g₀₁)
    (fun x hx => by
      have h := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, by simp [map_add, h.1, hg₀₁_0],
        by simp [map_add, h.2, hg₀₁_1]⟩)
    (fun x _ y _ h => add_right_cancel h)
    (fun y hy => by
      have h := (mem_filter.mp hy).2
      refine ⟨y - g₀₁, mem_filter.mpr ⟨mem_univ _, by simp [map_sub, h.1, hg₀₁_0],
        by rw [map_sub, h.2, hg₀₁_1, sub_self]⟩, sub_add_cancel _ _⟩)
  have bij10 : (A 1 0).card = (A 0 1).card := Finset.card_bij
    (fun x _ => x + g₁₀ + g₀₁)
    (fun x hx => by
      have h := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [map_add, map_add, h.1, hg₁₀_1, hg₀₁_0]; decide
      · rw [map_add, map_add, h.2, hg₁₀_0, hg₀₁_1]; decide)
    (fun x _ y _ h => add_right_cancel (add_right_cancel h))
    (fun y hy => by
      have h := (mem_filter.mp hy).2
      refine ⟨y - g₀₁ - g₁₀, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by abel⟩
      · rw [map_sub, map_sub, h.1, hg₀₁_0, hg₁₀_1]; decide
      · rw [map_sub, map_sub, h.2, hg₀₁_1, hg₁₀_0]; decide)
  have bij11 : (A 1 1).card = (A 0 1).card := Finset.card_bij
    (fun x _ => x + g₁₀)
    (fun x hx => by
      have h := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [map_add, h.1, hg₁₀_1]; decide
      · rw [map_add, h.2, hg₁₀_0, add_zero])
    (fun x _ y _ h => add_right_cancel h)
    (fun y hy => by
      have h := (mem_filter.mp hy).2
      refine ⟨y - g₁₀, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, sub_add_cancel _ _⟩
      · rw [map_sub, h.1, hg₁₀_1]; decide
      · rw [map_sub, h.2, hg₁₀_0, sub_zero])
  have hpart : (A 0 0).card + (A 0 1).card + (A 1 0).card + (A 1 1).card = Fintype.card G := by
    have h0 : (univ.filter fun x : G => ψ₁ x = 0).card = (A 0 0).card + (A 0 1).card := by
      have hs : (univ.filter fun x : G => ψ₁ x = 0) = A 0 0 ∪ A 0 1 := by
        ext x; simp only [A, mem_filter, mem_univ, mem_union, true_and]
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ₂ x) with h | h <;> simp [h]
      rw [hs, Finset.card_union_of_disjoint]
      refine disjoint_left.mpr fun x h1' h2' => by
        have := ((mem_filter.mp h1').2.2).symm.trans (mem_filter.mp h2').2.2
        exact absurd this (by decide)
    have h1' : (univ.filter fun x : G => ψ₁ x = 1).card = (A 1 0).card + (A 1 1).card := by
      have hs : (univ.filter fun x : G => ψ₁ x = 1) = A 1 0 ∪ A 1 1 := by
        ext x; simp only [A, mem_filter, mem_univ, mem_union, true_and]
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ₂ x) with h | h <;> simp [h]
      rw [hs, Finset.card_union_of_disjoint]
      refine disjoint_left.mpr fun x h1' h2' => by
        have := ((mem_filter.mp h1').2.2).symm.trans (mem_filter.mp h2').2.2
        exact absurd this (by decide)
    have := card_odd_mul_two ψ₁ h1
    change Fintype.card {x : G // ψ₁ x = 1} * 2 = Fintype.card G at this
    rw [Fintype.card_subtype] at this
    omega
  change (A 0 1).card * 4 = Fintype.card G
  omega

private theorem card_bad_a [Fintype G] (ψ ψ' : G →+ ZMod 2)
    (hψ : Function.Surjective ψ) (hψ' : Function.Surjective ψ') (hne : ψ ≠ ψ')
    {s : G} (hψs : ψ s = 0) (hs : s + s = 0) (hs0 : s ≠ 0) (hn : 32 ≤ Fintype.card G) :
    (Nat.card {c : BlockChoice ψ hs //
      ((Set.range fun q => ((c q).1 : G)) ∩
        {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard ≤ 1} : ℝ) ≤
      ((1 + Nat.card (Quotient (blockSetoid ψ hs)) : ℕ) : ℝ) *
        (2 : ℝ) ^ ((Fintype.card G : ℝ) / 8) := by
  classical
  let r := blockSetoid ψ hs
  by_cases hψ's : ψ' s = 0
  · have hstay : ∀ x : Odd' ψ, ψ' (x : G) = 0 →
        ∀ y ∈ blockFinset s (x : G), ψ' y = 0 := by
      intro x hx y hy
      simp only [blockFinset, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx
      · rw [map_add, hx, hψ's, add_zero]
      · rw [map_neg, hx, neg_zero]
      · rw [map_add, map_neg, hx, hψ's, neg_zero, add_zero]
    let Q0 := univ.filter fun q : Quotient r => ψ' (q.out : G) = 0
    have hq_all : ∀ q ∈ Q0, ∀ x : Fiber ψ hs q, ψ' (x.1 : G) = 0 := by
      intro q hq x
      have hmem : (x.1 : G) ∈ blockFinset s (q.out : G) :=
        (blockRel_iff_mem _ _).mp
          (Quotient.eq.mp ((Quotient.out_eq q).trans x.2.symm))
      exact hstay q.out (mem_filter.mp hq).2 (x.1 : G) hmem
    have hcov : (univ.filter fun x : G => ψ' x = 0 ∧ ψ x = 1) ⊆
        Q0.biUnion fun q => (univ : Finset (Fiber ψ hs q)).image fun x => (x.1 : G) := by
      intro x hx
      obtain ⟨hx0, hx1⟩ := (mem_filter.mp hx).2
      let x' : Odd' ψ := ⟨x, hx1⟩
      let q := Quotient.mk r x'
      have hmem : (q.out : G) ∈ blockFinset s x :=
        (blockRel_iff_mem _ _).mp (Quotient.eq.mp (Quotient.out_eq q).symm)
      have hq0 : q ∈ Q0 := mem_filter.mpr ⟨mem_univ _, hstay x' hx0 (q.out : G) hmem⟩
      refine mem_biUnion.mpr ⟨q, hq0, mem_image.mpr ⟨⟨x', rfl⟩, mem_univ _, rfl⟩⟩
    have hQ0_ge : Fintype.card G ≤ 16 * Q0.card := by
      have hsum_le : (univ.filter fun x : G => ψ' x = 0 ∧ ψ x = 1).card ≤ 4 * Q0.card := by
        calc (univ.filter fun x : G => ψ' x = 0 ∧ ψ x = 1).card
            ≤ (Q0.biUnion fun q => (univ : Finset (Fiber ψ hs q)).image fun x =>
                (x.1 : G)).card := Finset.card_le_card hcov
          _ ≤ ∑ q ∈ Q0, ((univ : Finset (Fiber ψ hs q)).image fun x => (x.1 : G)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ q ∈ Q0, Fintype.card (Fiber ψ hs q) :=
              Finset.sum_le_sum fun q _ => Finset.card_image_le
          _ ≤ ∑ _q ∈ Q0, 4 :=
              Finset.sum_le_sum fun q _ => card_fiber_le_four ψ hψs hs q
          _ = 4 * Q0.card := by simp [mul_comm]
      have hq4 := parity_quad_card ψ' ψ hψ' hψ hne.symm
      omega
    have hempty : ((univ : Finset (BlockChoice ψ hs)).filter fun c =>
        ((Set.range fun q => ((c q).1 : G)) ∩
          {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard ≤ 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _
      push Not
      have hsub : (↑(Q0.image fun q => ((c q).1 : G)) : Set G) ⊆
          (Set.range fun q => ((c q).1 : G)) ∩ {x : G | ψ' x = 0 ∧ ψ x = 1} := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact ⟨⟨q, rfl⟩, hq_all q hq (c q), (c q).1.2⟩
      have hinj : Set.InjOn (fun q : Quotient r => ((c q).1 : G)) (Q0 : Set (Quotient r)) := by
        intro q₁ _ q₂ _ heq
        have heq' : (c q₁).1 = (c q₂).1 := Subtype.ext heq
        rw [← (c q₁).2, ← (c q₂).2, heq']
      have hge : 2 ≤ (Q0.image fun q => ((c q).1 : G)).card := by
        rw [Finset.card_image_of_injOn hinj]
        omega
      calc 1 < (Q0.image fun q => ((c q).1 : G)).card := by omega
        _ = (↑(Q0.image fun q => ((c q).1 : G)) : Set G).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ((Set.range fun q => ((c q).1 : G)) ∩ {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcard_zero : Nat.card {c : BlockChoice ψ hs //
        ((Set.range fun q => ((c q).1 : G)) ∩
          {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard ≤ 1} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hempty, Finset.card_empty]
    rw [hcard_zero, Nat.cast_zero]
    positivity
  · have hψ's1 : ψ' s = 1 :=
      ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ' s)).resolve_left hψ's
    let F₀ (q : Quotient r) := {x : Fiber ψ hs q // ψ' (x.1 : G) = 0}
    let F₁ (q : Quotient r) := {x : Fiber ψ hs q // ψ' (x.1 : G) = 1}
    have hF_eq : ∀ q : Quotient r, Fintype.card (F₀ q) = Fintype.card (F₁ q) := fun q =>
      Fintype.card_congr
        { toFun := fun x =>
            ⟨⟨⟨(x.1.1 : G) + s, by rw [map_add, x.1.1.2, hψs, add_zero]⟩,
              Eq.trans (Quotient.eq.mpr ((blockRel_iff_mem _ _).mpr
                (by simp [blockFinset]))).symm x.1.2⟩,
              by change ψ' ((x.1.1 : G) + s) = 1; rw [map_add, x.2, hψ's1, zero_add]⟩
          invFun := fun y =>
            ⟨⟨⟨(y.1.1 : G) + s, by rw [map_add, y.1.1.2, hψs, add_zero]⟩,
              Eq.trans (Quotient.eq.mpr ((blockRel_iff_mem _ _).mpr
                (by simp [blockFinset]))).symm y.1.2⟩,
              by change ψ' ((y.1.1 : G) + s) = 0; rw [map_add, y.2, hψ's1]; decide⟩
          left_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            change ((x.1.1 : G) + s) + s = (x.1.1 : G)
            rw [add_assoc, hs, add_zero]
          right_inv := fun y => by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            change ((y.1.1 : G) + s) + s = (y.1.1 : G)
            rw [add_assoc, hs, add_zero] }
    have hF_sum : ∀ q : Quotient r, Fintype.card (Fiber ψ hs q) = 2 * Fintype.card (F₁ q) := by
      intro q
      have hsub := Fintype.card_subtype_compl (fun x : Fiber ψ hs q => ψ' (x.1 : G) = 0)
      have hle := Fintype.card_subtype_le (fun x : Fiber ψ hs q => ψ' (x.1 : G) = 0)
      have hc1 :
          Fintype.card {x : Fiber ψ hs q // ¬ ψ' (x.1 : G) = 0} = Fintype.card (F₁ q) :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ' (x.1 : G)) with h | h <;>
            simp [h])
      change Fintype.card (F₀ q) ≤ Fintype.card (Fiber ψ hs q) at hle
      change Fintype.card {x : Fiber ψ hs q // ¬ ψ' (x.1 : G) = 0} =
        Fintype.card (Fiber ψ hs q) - Fintype.card (F₀ q) at hsub
      rw [hc1, hF_eq q] at hsub
      rw [hF_eq q] at hle
      omega
    have hprod_eq :
        (∏ q : Quotient r, Fintype.card (F₁ q)) * 2 ^ Fintype.card (Quotient r) =
        Fintype.card (BlockChoice ψ hs) := by
      calc (∏ q : Quotient r, Fintype.card (F₁ q)) * 2 ^ Fintype.card (Quotient r)
          = (∏ q : Quotient r, Fintype.card (F₁ q)) * (∏ _q : Quotient r, 2) := by
              rw [Finset.prod_const, Finset.card_univ]
        _ = ∏ q : Quotient r, (Fintype.card (F₁ q) * 2) := by
              rw [← Finset.prod_mul_distrib]
        _ = ∏ q : Quotient r, Fintype.card (Fiber ψ hs q) :=
              Finset.prod_congr rfl fun q _ => (mul_comm _ _).trans (hF_sum q).symm
        _ = Fintype.card (BlockChoice ψ hs) := Fintype.card_pi.symm
    have hQ_ge : Fintype.card G ≤ 8 * Fintype.card (Quotient r) := by
      have hsum : Fintype.card (Odd' ψ) = ∑ q : Quotient r, Fintype.card (Fiber ψ hs q) := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
      have hle4 : ∑ q : Quotient r, Fintype.card (Fiber ψ hs q) ≤
          4 * Fintype.card (Quotient r) := by
        calc ∑ q : Quotient r, Fintype.card (Fiber ψ hs q)
            ≤ ∑ _q : Quotient r, 4 :=
                Finset.sum_le_sum fun q _ => card_fiber_le_four ψ hψs hs q
          _ = 4 * Fintype.card (Quotient r) := by simp [mul_comm]
      have hmul := card_odd_mul_two ψ hψ
      omega
    let Bad := (univ : Finset (BlockChoice ψ hs)).filter fun c =>
      ((Set.range fun q => ((c q).1 : G)) ∩ {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard ≤ 1
    let zeroSet (c : BlockChoice ψ hs) : Finset (Quotient r) :=
      univ.filter fun q => ψ' ((c q).1 : G) = 0
    have hzeroSet_card : ∀ c, ((Set.range fun q => ((c q).1 : G)) ∩
        {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard = (zeroSet c).card := by
      intro c
      have heq : (Set.range fun q => ((c q).1 : G)) ∩ {x : G | ψ' x = 0 ∧ ψ x = 1} =
          ((zeroSet c).image fun q => ((c q).1 : G) : Set G) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Finset.coe_image,
          Set.mem_image, Finset.mem_coe, zeroSet, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨q, rfl⟩, hx0, _⟩; exact ⟨q, hx0, rfl⟩
        · rintro ⟨q, hq0, rfl⟩; exact ⟨⟨q, rfl⟩, hq0, (c q).1.2⟩
      rw [heq, Set.ncard_coe_finset]
      refine Finset.card_image_of_injOn fun q₁ _ q₂ _ h => ?_
      have h1' : (c q₁).1 = (c q₂).1 := Subtype.ext h
      rw [← (c q₁).2, ← (c q₂).2, h1']
    let Pick (S : Finset (Quotient r)) :=
      ∀ q : Quotient r, {x : Fiber ψ hs q // ψ' (x.1 : G) = if q ∈ S then 0 else 1}
    let ofPick (S : Finset (Quotient r)) (p : Pick S) : BlockChoice ψ hs := fun q => (p q).1
    have hcard_pick : ∀ S : Finset (Quotient r),
        Fintype.card (Pick S) = ∏ q : Quotient r, Fintype.card (F₁ q) := fun S => by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun q _ => ?_
      by_cases hq : q ∈ S
      · rw [← hF_eq q]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp [hq])
      · exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp [hq])
    let fam := (univ.image (fun q₀ : Quotient r => ({q₀} : Finset (Quotient r))) ∪ {∅})
    have hcov_bad : Bad ⊆ fam.biUnion fun S => (univ : Finset (Pick S)).image (ofPick S) := by
      intro c hc
      have hle1 : (zeroSet c).card ≤ 1 := by
        rw [← hzeroSet_card c]; exact (mem_filter.mp hc).2
      have hmem_fam : zeroSet c ∈ fam := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
        · rw [Finset.card_eq_zero.mp h0]; simp [fam]
        · obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp h1'
          rw [hq₀]; simp [fam]
      refine mem_biUnion.mpr ⟨zeroSet c, hmem_fam, mem_image.mpr ⟨fun q => ⟨c q, by
        by_cases hq : q ∈ zeroSet c
        · simp only [hq, ↓reduceIte]
          exact (mem_filter.mp hq).2
        · simp only [hq, ↓reduceIte]
          exact ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_left fun h0 =>
            hq (mem_filter.mpr ⟨mem_univ _, h0⟩)⟩, mem_univ _, rfl⟩⟩
    have hBad_card : Bad.card ≤ (1 + Fintype.card (Quotient r)) *
        ∏ q : Quotient r, Fintype.card (F₁ q) := by
      calc Bad.card ≤ (fam.biUnion fun S =>
            (univ : Finset (Pick S)).image (ofPick S)).card := Finset.card_le_card hcov_bad
        _ ≤ ∑ S ∈ fam, ((univ : Finset (Pick S)).image (ofPick S)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ S ∈ fam, Fintype.card (Pick S) :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ _S ∈ fam, ∏ q : Quotient r, Fintype.card (F₁ q) :=
            Finset.sum_congr rfl fun S _ => hcard_pick S
        _ = fam.card * ∏ q : Quotient r, Fintype.card (F₁ q) := by simp
        _ ≤ (1 + Fintype.card (Quotient r)) *
              ∏ q : Quotient r, Fintype.card (F₁ q) := by
            refine Nat.mul_le_mul_right _ ?_
            calc fam.card ≤ (univ.image
                    (fun q₀ : Quotient r => ({q₀} : Finset (Quotient r)))).card +
                  ({∅} : Finset (Finset (Quotient r))).card := Finset.card_union_le _ _
              _ ≤ Fintype.card (Quotient r) + 1 := Nat.add_le_add Finset.card_image_le (by simp)
              _ = 1 + Fintype.card (Quotient r) := Nat.add_comm _ _
    have hprod_le : (∏ q : Quotient r, Fintype.card (F₁ q) : ℝ) ≤
        (2 : ℝ) ^ ((Fintype.card G : ℝ) / 8) := by
      have h1' : (∏ q : Quotient r, Fintype.card (F₁ q) : ℝ) *
          (2 : ℝ) ^ (Fintype.card (Quotient r) : ℝ) =
          (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
        rw [Real.rpow_natCast, ← card_blockChoice_ne_zero ψ hψ hψs hs hs0]
        exact_mod_cast hprod_eq
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card (Quotient r) : ℝ) := by positivity
      have hdiv : (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4) /
          (2 : ℝ) ^ (Fintype.card (Quotient r) : ℝ) =
          (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 - (Fintype.card (Quotient r) : ℝ)) := by
        rw [← Real.rpow_sub (by norm_num)]
      have hle_exp : (Fintype.card G : ℝ) / 4 - (Fintype.card (Quotient r) : ℝ) ≤
          (Fintype.card G : ℝ) / 8 := by
        have : (Fintype.card G : ℝ) ≤ 8 * (Fintype.card (Quotient r) : ℝ) := by
          exact_mod_cast hQ_ge
        linarith
      calc (∏ q : Quotient r, Fintype.card (F₁ q) : ℝ)
          = (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 - (Fintype.card (Quotient r) : ℝ)) := by
            rw [← hdiv, ← h1', mul_div_cancel_right₀ _ hpos.ne']
        _ ≤ (2 : ℝ) ^ ((Fintype.card G : ℝ) / 8) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hle_exp
    calc (Nat.card {c : BlockChoice ψ hs //
            ((Set.range fun q => ((c q).1 : G)) ∩
              {x : G | ψ' x = 0 ∧ ψ x = 1}).ncard ≤ 1} : ℝ)
        = (Bad.card : ℝ) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ ((1 + Fintype.card (Quotient r)) : ℕ) *
            (∏ q : Quotient r, Fintype.card (F₁ q) : ℝ) := by exact_mod_cast hBad_card
      _ ≤ ((1 + Fintype.card (Quotient r)) : ℕ) * (2 : ℝ) ^ ((Fintype.card G : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = ((1 + Nat.card (Quotient r) : ℕ) : ℝ) * (2 : ℝ) ^ ((Fintype.card G : ℝ) / 8) := by
          rw [Nat.card_eq_fintype_card]

private theorem exists_matching {α : Type*} (V₀ : Finset α) (E : Finset (α × α))
    (hE : ∀ p ∈ E, p.1 ∈ V₀ ∧ p.2 ∈ V₀ ∧ p.1 ≠ p.2) :
    ∃ M : Finset (α × α), M ⊆ E ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ p ∈ E, ∃ q ∈ M, p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 := by
  classical
  have aux : ∀ k : ℕ, ∀ U : Finset α, U.card ≤ k → U ⊆ V₀ →
      ∃ M : Finset (α × α), M ⊆ E ∧
        (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) ∧
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q →
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
        ∀ p ∈ E, p.1 ∈ U → p.2 ∈ U →
          ∃ q ∈ M, p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 := by
    intro k
    induction k with
    | zero =>
      intro U hk _
      have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      refine ⟨∅, Finset.empty_subset _, by simp [hU], by simp, by simp [hU]⟩
    | succ k ih =>
      intro U hk hUV
      by_cases hex : ∃ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U
      · obtain ⟨p, hpE, hp1, hp2⟩ := hex
        have hpne : p.1 ≠ p.2 := (hE p hpE).2.2
        let U' := (U.erase p.1).erase p.2
        have hsub : U' ⊆ V₀ :=
          (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hUV)
        have hcard : U'.card ≤ k := by
          have hp2' : p.2 ∈ U.erase p.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩
          have h1 : (U.erase p.1).card + 1 = U.card := Finset.card_erase_add_one hp1
          have h2 : U'.card + 1 = (U.erase p.1).card := Finset.card_erase_add_one hp2'
          omega
        obtain ⟨M', hM'E, hM'U, hM'disj, hM'max⟩ := ih U' hcard hsub
        have hp_not_mem :
            ∀ q ∈ M', p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
          intro q hq
          have hqU := hM'U q hq
          have hq1 := hqU.1
          have hq2 := hqU.2.1
          simp only [U', Finset.mem_erase] at hq1 hq2
          refine ⟨fun e => hq1.2.1 e.symm, fun e => hq2.2.1 e.symm,
            fun e => hq1.1 e.symm, fun e => hq2.1 e.symm⟩
        have hp_not_in_M' : p ∉ M' := fun h => (hp_not_mem p h).1 rfl
        refine ⟨insert p M', Finset.insert_subset_iff.mpr ⟨hpE, hM'E⟩, ?_, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqM
          · exact ⟨hp1, hp2, hpne⟩
          · have := hM'U q hqM
            exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp this.1).2).2,
              (Finset.mem_erase.mp (Finset.mem_erase.mp this.2.1).2).2, this.2.2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haM <;>
            rcases Finset.mem_insert.mp hb with rfl | hbM
          · exact absurd rfl hab
          · exact hp_not_mem b hbM
          · have := hp_not_mem a haM
            exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
          · exact hM'disj a haM b hbM hab
        · intro e he he1 he2
          by_cases h1 : e.1 = p.1 ∨ e.1 = p.2 ∨ e.2 = p.1 ∨ e.2 = p.2
          · exact ⟨p, Finset.mem_insert_self _ _, h1⟩
          · push Not at h1
            have he1' : e.1 ∈ U' :=
              Finset.mem_erase.mpr ⟨h1.2.1, Finset.mem_erase.mpr ⟨h1.1, he1⟩⟩
            have he2' : e.2 ∈ U' :=
              Finset.mem_erase.mpr ⟨h1.2.2.2, Finset.mem_erase.mpr ⟨h1.2.2.1, he2⟩⟩
            obtain ⟨q, hqM, hq⟩ := hM'max e he he1' he2'
            exact ⟨q, Finset.mem_insert_of_mem hqM, hq⟩
      · refine ⟨∅, Finset.empty_subset _, by simp, by simp, fun p hpE hp1 hp2 => ?_⟩
        exact absurd ⟨p, hpE, hp1, hp2⟩ hex
  obtain ⟨M, hME, -, hMdisj, hMmax⟩ := aux V₀.card V₀ le_rfl (Subset.refl _)
  exact ⟨M, hME, hMdisj, fun p hpE =>
    hMmax p hpE (hE p hpE).1 (hE p hpE).2.1⟩

private theorem card_bad_b [Fintype G] (ψ : G →+ ZMod 2)
    (hψ : Function.Surjective ψ) {s w : G} (hψs : ψ s = 0) (hs : s + s = 0)
    (hw0 : w ≠ 0) (hws : w ≠ s) (hψw : ψ w = 0) :
    let R := Nat.card {x : G // x + x = 0}
    let Bad := {c : BlockChoice ψ hs //
      ∀ u ∈ Set.range (fun q => ((c q).1 : G)),
        u + w ∉ Set.range (fun q => ((c q).1 : G))}
    ∃ m : ℕ, Fintype.card G ≤ 144 * m + 160 * R ∧
      (Nat.card Bad : ℝ) ≤ (15 / 16 : ℝ) ^ m * (Nat.card (BlockChoice ψ hs) : ℝ) := by
  classical
  intro R_nat BadType
  let R := (univ.filter fun x : G => x + x = 0).card
  let Bad := (univ : Finset (BlockChoice ψ hs)).filter fun c =>
    ∀ u ∈ Set.range (fun q => ((c q).1 : G)),
      u + w ∉ Set.range (fun q => ((c q).1 : G))
  have hR_eq : R = R_nat := by
    dsimp only [R, R_nat]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hBad_eq : Bad.card = Nat.card BadType := by
    dsimp only [Bad, BadType]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let r := blockSetoid ψ hs
  let badVals : Finset G := {0, s, -w, s - w}
  let V₀ := (univ : Finset (Quotient r)).filter fun q =>
    ∀ x : Fiber ψ hs q, (x.1 : G) + (x.1 : G) ∉ badVals
  let pairDisjoint (q₁ q₂ : Quotient r) : Prop :=
    q₁ ≠ q₂ ∧ ∃ u₁ : Fiber ψ hs q₁, ∃ u₂ : Fiber ψ hs q₂,
      (u₁.1 : G) + w = (u₂.1 : G)
  have hadj_card : ∀ q : Quotient r,
      (V₀.filter fun q' => pairDisjoint q q' ∨ pairDisjoint q' q).card ≤ 8 := by
    intro q
    let S := (blockFinset s (q.out : G)).image
      (fun u => if h : ψ u = 1 then Quotient.mk r ⟨u + w, by rw [map_add, h, hψw, add_zero]⟩
        else q) ∪
      (blockFinset s (q.out : G)).image
      (fun u => if h : ψ u = 1 then Quotient.mk r ⟨u - w, by rw [map_sub, h, hψw, sub_zero]⟩
        else q)
    have hsub : (V₀.filter fun q' => pairDisjoint q q' ∨ pairDisjoint q' q) ⊆ S := by
      intro q' hq'
      rcases (mem_filter.mp hq').2 with ⟨_, u₁, u₂, hu⟩ | ⟨_, u₂, u₁, hu⟩
      · have hmem : (u₁.1 : G) ∈ blockFinset s (q.out : G) :=
          (blockRel_iff_mem _ _).mp
            (Quotient.eq.mp ((Quotient.out_eq q).trans u₁.2.symm))
        refine mem_union_left _ (mem_image.mpr ⟨(u₁.1 : G), hmem, ?_⟩)
        split_ifs with hu1
        · have heq :
              (⟨(u₁.1 : G) + w, by rw [map_add, hu1, hψw, add_zero]⟩ : Odd' ψ) =
              u₂.1 := Subtype.ext hu
          rw [heq, u₂.2]
        · exact absurd u₁.1.2 hu1
      · have hmem : (u₁.1 : G) ∈ blockFinset s (q.out : G) :=
          (blockRel_iff_mem _ _).mp
            (Quotient.eq.mp ((Quotient.out_eq q).trans u₁.2.symm))
        refine mem_union_right _ (mem_image.mpr ⟨(u₁.1 : G), hmem, ?_⟩)
        split_ifs with hu1
        · have hu' : (u₁.1 : G) - w = (u₂.1 : G) := sub_eq_of_eq_add hu.symm
          have heq :
              (⟨(u₁.1 : G) - w, by rw [map_sub, hu1, hψw, sub_zero]⟩ : Odd' ψ) =
              u₂.1 := Subtype.ext hu'
          rw [heq, u₂.2]
        · exact absurd u₁.1.2 hu1
    calc _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ (blockFinset s (q.out : G)).card + (blockFinset s (q.out : G)).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
      _ ≤ 4 + 4 := Nat.add_le_add (card_blockFinset_le_four hs _) (card_blockFinset_le_four hs _)
      _ = 8 := by norm_num
  have hnotV₀ : (univ.filter fun q : Quotient r => q ∉ V₀).card ≤ 4 * R := by
    let B := univ.filter fun x : G => x + x ∈ badVals
    have hB : B.card ≤ 4 * R := by
      have hcov :
          B ⊆ badVals.biUnion fun a => univ.filter fun x : G => x + x = a := by
        intro x hx
        exact mem_biUnion.mpr
          ⟨x + x, (mem_filter.mp hx).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      calc B.card ≤ ∑ a ∈ badVals, (univ.filter fun x : G => x + x = a).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ badVals, R := Finset.sum_le_sum fun a _ => two_sum_card_le a
        _ = badVals.card * R := by simp
        _ ≤ 4 * R := Nat.mul_le_mul_right R (by
            have : badVals.card ≤ 4 := by
              dsimp only [badVals]
              have h1 := Finset.card_insert_le (0 : G) {s, -w, s - w}
              have h2 := Finset.card_insert_le s {-w, s - w}
              have h3 := Finset.card_insert_le (-w) {s - w}
              have h4 : ({s - w} : Finset G).card = 1 := Finset.card_singleton _
              omega
            exact this)
    have hmap : (univ.filter fun q : Quotient r => q ∉ V₀).card ≤ B.card := by
      have hsub : ∀ q : Quotient r, ∃ x : G,
          q ∉ V₀ → x ∈ B ∧ ∃ hx : ψ x = 1, Quotient.mk r ⟨x, hx⟩ = q := by
        intro q
        by_cases hq : q ∉ V₀
        · simp only [V₀, mem_filter, mem_univ, true_and, not_forall, not_not] at hq
          obtain ⟨x, hx⟩ := hq
          exact ⟨(x.1 : G), fun _ => ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, x.1.2, x.2⟩⟩
        · exact ⟨0, fun h => absurd h hq⟩
      choose f hf using hsub
      refine Finset.card_le_card_of_injOn f (fun q hq => (hf q (mem_filter.mp hq).2).1) ?_
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨_, h1, hq1⟩ := hf q₁ (mem_filter.mp hq₁).2
      obtain ⟨_, h2, hq2⟩ := hf q₂ (mem_filter.mp hq₂).2
      have he1 : (⟨f q₁, h1⟩ : Odd' ψ) = ⟨f q₂, h2⟩ := Subtype.ext heq
      rw [← hq1, ← hq2, he1]
    exact hmap.trans hB
  let V₁ := V₀.filter fun q => ∃ q' ∈ V₀, pairDisjoint q q'
  have hV₀_diff_V₁ : (V₀ \ V₁).card ≤ 16 * R := by
    have hmap : ∀ q ∈ V₀ \ V₁, ψ ((q.out : G) + w) = 1 ∧
        Quotient.mk r ⟨(q.out : G) + w, by rw [map_add, q.out.2, hψw, add_zero]⟩ ∉ V₀ := by
      intro q hq
      obtain ⟨hq0, hq1⟩ := mem_sdiff.mp hq
      have hmem1 : ψ ((q.out : G) + w) = 1 := by rw [map_add, q.out.2, hψw, add_zero]
      refine ⟨hmem1, fun hmem0 => ?_⟩
      apply hq1
      have hpd : pairDisjoint q (Quotient.mk r ⟨(q.out : G) + w, hmem1⟩) := by
        refine ⟨fun heq => ?_, ⟨q.out, Quotient.out_eq q⟩,
          ⟨⟨(q.out : G) + w, hmem1⟩, rfl⟩, rfl⟩
        have heq' : Quotient.mk r q.out = Quotient.mk r ⟨(q.out : G) + w, hmem1⟩ :=
          (Quotient.out_eq q).trans heq
        have hrel : (q.out : G) + w ∈ blockFinset s (q.out : G) :=
          (blockRel_iff_mem _ _).mp (Quotient.eq.mp heq')
        have hbad := (mem_filter.mp hq0).2 ⟨q.out, Quotient.out_eq q⟩
        simp only [blockFinset, mem_insert, mem_singleton] at hrel
        apply hbad
        simp only [badVals, mem_insert, mem_singleton]
        rcases hrel with h | h | h | h
        · exact absurd (by simpa using h) hw0
        · exact absurd (add_left_cancel h) hws
        · refine Or.inr (Or.inr (Or.inl ?_))
          have h1 : (q.out : G) + (q.out : G) + w = 0 := by
            calc (q.out : G) + (q.out : G) + w = (q.out : G) + ((q.out : G) + w) := by abel
              _ = (q.out : G) + -(q.out : G) := by rw [h]
              _ = 0 := add_neg_cancel _
          exact eq_neg_of_add_eq_zero_left h1
        · refine Or.inr (Or.inr (Or.inr ?_))
          have h1 : (q.out : G) + (q.out : G) + w = s := by
            calc (q.out : G) + (q.out : G) + w = (q.out : G) + ((q.out : G) + w) := by abel
              _ = (q.out : G) + (-(q.out : G) + s) := by rw [h]
              _ = s := by abel
          exact eq_sub_of_add_eq h1
      exact mem_filter.mpr ⟨hq0, Quotient.mk r ⟨(q.out : G) + w, hmem1⟩, hmem0, hpd⟩
    let g : Quotient r → Odd' ψ :=
      fun q => ⟨(q.out : G) + w, by rw [map_add, q.out.2, hψw, add_zero]⟩
    have hinj : Set.InjOn g ((V₀ \ V₁ : Finset (Quotient r)) : Set (Quotient r)) := by
      intro q₁ _ q₂ _ heq
      have h1 : (q₁.out : G) + w = (q₂.out : G) + w := congrArg Subtype.val heq
      have h2 : q₁.out = q₂.out := Subtype.ext (add_right_cancel h1)
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, h2]
    let BadOdd := (univ.filter fun q : Quotient r => q ∉ V₀).biUnion
      (fun q => (univ : Finset (Fiber ψ hs q)).map
        ⟨fun x => x.1, fun _ _ h => Subtype.ext h⟩)
    have hsub_bad : ∀ q ∈ V₀ \ V₁, g q ∈ BadOdd := by
      intro q hq
      have hnv := (hmap q hq).2
      refine mem_biUnion.mpr ⟨Quotient.mk r (g q), mem_filter.mpr ⟨mem_univ _, hnv⟩,
        mem_map.mpr ⟨⟨g q, rfl⟩, mem_univ _, rfl⟩⟩
    have hBadOdd_card : BadOdd.card ≤ 16 * R := by
      calc BadOdd.card ≤ ∑ q ∈ univ.filter (fun q : Quotient r => q ∉ V₀),
            ((univ : Finset (Fiber ψ hs q)).map _).card := Finset.card_biUnion_le
        _ = ∑ q ∈ univ.filter (fun q : Quotient r => q ∉ V₀),
              Fintype.card (Fiber ψ hs q) := by
            refine Finset.sum_congr rfl fun q _ => ?_; simp
        _ ≤ ∑ _q ∈ univ.filter (fun q : Quotient r => q ∉ V₀), 4 :=
            Finset.sum_le_sum fun q _ => card_fiber_le_four ψ hψs hs q
        _ = (univ.filter fun q : Quotient r => q ∉ V₀).card * 4 := by simp
        _ ≤ (4 * R) * 4 := Nat.mul_le_mul_right 4 hnotV₀
        _ = 16 * R := by ring
    exact (Finset.card_le_card_of_injOn g hsub_bad hinj).trans hBadOdd_card
  have hV₁_ge : Fintype.card G ≤ 8 * V₁.card + 160 * R := by
    have hsum : Fintype.card (Odd' ψ) = ∑ q : Quotient r, Fintype.card (Fiber ψ hs q) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
    have hsplit1 : ∑ q : Quotient r, Fintype.card (Fiber ψ hs q) =
        ∑ q ∈ V₀, Fintype.card (Fiber ψ hs q) +
          ∑ q ∈ univ.filter (fun q : Quotient r => q ∉ V₀),
            Fintype.card (Fiber ψ hs q) := by
      rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun q : Quotient r => q ∈ V₀),
        filter_mem_eq_inter, univ_inter]
    have hsplit2 : ∑ q ∈ V₀, Fintype.card (Fiber ψ hs q) =
        ∑ q ∈ V₁, Fintype.card (Fiber ψ hs q) +
          ∑ q ∈ V₀ \ V₁, Fintype.card (Fiber ψ hs q) := by
      have hV10 : V₁ ⊆ V₀ := Finset.filter_subset _ _
      calc ∑ q ∈ V₀, Fintype.card (Fiber ψ hs q)
          = (∑ q ∈ V₀ \ V₁, Fintype.card (Fiber ψ hs q)) +
              ∑ q ∈ V₁, Fintype.card (Fiber ψ hs q) := (Finset.sum_sdiff hV10).symm
        _ = _ := add_comm _ _
    have hs1 : ∑ q ∈ V₁, Fintype.card (Fiber ψ hs q) ≤ 4 * V₁.card := by
      calc ∑ q ∈ V₁, Fintype.card (Fiber ψ hs q) ≤ ∑ _q ∈ V₁, 4 :=
            Finset.sum_le_sum fun q _ => card_fiber_le_four ψ hψs hs q
        _ = 4 * V₁.card := by simp [mul_comm]
    have hs2 : ∑ q ∈ V₀ \ V₁, Fintype.card (Fiber ψ hs q) ≤ 64 * R := by
      calc ∑ q ∈ V₀ \ V₁, Fintype.card (Fiber ψ hs q) ≤ ∑ _q ∈ V₀ \ V₁, 4 :=
            Finset.sum_le_sum fun q _ => card_fiber_le_four ψ hψs hs q
        _ = (V₀ \ V₁).card * 4 := by simp
        _ ≤ (16 * R) * 4 := Nat.mul_le_mul_right 4 hV₀_diff_V₁
        _ = 64 * R := by ring
    have hs3 : ∑ q ∈ univ.filter (fun q : Quotient r => q ∉ V₀),
          Fintype.card (Fiber ψ hs q) ≤ 16 * R := by
      calc _ ≤ ∑ _q ∈ univ.filter (fun q : Quotient r => q ∉ V₀), 4 :=
            Finset.sum_le_sum fun q _ => card_fiber_le_four ψ hψs hs q
        _ = (univ.filter fun q : Quotient r => q ∉ V₀).card * 4 := by simp
        _ ≤ (4 * R) * 4 := Nat.mul_le_mul_right 4 hnotV₀
        _ = 16 * R := by ring
    have hmul := card_odd_mul_two ψ hψ
    omega
  let E : Finset (Quotient r × Quotient r) :=
    (V₀ ×ˢ V₀).filter fun p => pairDisjoint p.1 p.2
  have hE_prop : ∀ p ∈ E, p.1 ∈ V₀ ∧ p.2 ∈ V₀ ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨hp12, hdisj⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp hp12).1, (mem_product.mp hp12).2, hdisj.1⟩
  obtain ⟨M, hME, hMdisj, hMmax⟩ := exists_matching V₀ E hE_prop
  have hM_bound : V₁.card ≤ 18 * M.card := by
    let ends : Finset (Quotient r) := M.biUnion fun p => {p.1, p.2}
    have hends_card : ends.card ≤ 2 * M.card := by
      calc ends.card ≤ ∑ _p ∈ M, 2 :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_le_two)
        _ = 2 * M.card := by simp [mul_comm]
    have hcov : V₁ ⊆ ends ∪ ends.biUnion fun m =>
        V₀.filter fun q => pairDisjoint m q ∨ pairDisjoint q m := by
      intro q hq
      by_cases hqm : q ∈ ends
      · exact mem_union_left _ hqm
      · obtain ⟨q', hq'0, hdisj⟩ := (mem_filter.mp hq).2
        have hq0 : q ∈ V₀ := (Finset.filter_subset _ _) hq
        have hpE : (q, q') ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hq0, hq'0⟩, hdisj⟩
        obtain ⟨m, hmM, hm⟩ := hMmax (q, q') hpE
        dsimp only at hm
        have hq'm : q' = m.1 ∨ q' = m.2 := by
          rcases hm with h | h | h | h
          · exact absurd (mem_biUnion.mpr ⟨m, hmM, mem_insert.mpr (Or.inl h)⟩) hqm
          · exact absurd
              (mem_biUnion.mpr ⟨m, hmM, mem_insert.mpr (Or.inr (mem_singleton.mpr h))⟩) hqm
          · exact Or.inl h
          · exact Or.inr h
        have hq'_end : q' ∈ ends :=
          mem_biUnion.mpr ⟨m, hmM, by rcases hq'm with rfl | rfl <;> simp⟩
        exact mem_union_right _
          (mem_biUnion.mpr ⟨q', hq'_end, mem_filter.mpr ⟨hq0, Or.inr hdisj⟩⟩)
    calc V₁.card ≤ ends.card + (ends.biUnion fun m =>
          V₀.filter fun q => pairDisjoint m q ∨ pairDisjoint q m).card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      _ ≤ ends.card + ∑ m ∈ ends,
            (V₀.filter fun q => pairDisjoint m q ∨ pairDisjoint q m).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ ends.card + ∑ _m ∈ ends, 8 :=
          Nat.add_le_add_left (Finset.sum_le_sum fun m _ => hadj_card m) _
      _ = 9 * ends.card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 9 * (2 * M.card) := Nat.mul_le_mul_left 9 hends_card
      _ = 18 * M.card := by ring
  refine ⟨M.card, by rw [← hR_eq]; omega, ?_⟩
  have hM_wit : ∀ p : M, ∃ u : Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2,
      (u.1.1 : G) + w = (u.2.1 : G) := fun p => by
    obtain ⟨_, u₁, u₂, hu⟩ := (mem_filter.mp (hME p.2)).2
    exact ⟨(u₁, u₂), hu⟩
  choose badPair hbadPair using hM_wit
  let ends : Finset (Quotient r) := M.biUnion fun p => {p.1, p.2}
  let Rest := {q : Quotient r // q ∉ ends}
  have hends_bi : ends = M.image Prod.fst ∪ M.image Prod.snd := by
    ext q; simp only [ends, mem_biUnion, mem_union, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl | rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
  have hM1_inj : Set.InjOn Prod.fst (M : Set (Quotient r × Quotient r)) :=
    fun a ha b hb h => by by_contra hne; exact (hMdisj a ha b hb hne).1 h
  have hM2_inj : Set.InjOn Prod.snd (M : Set (Quotient r × Quotient r)) :=
    fun a ha b hb h => by by_contra hne; exact (hMdisj a ha b hb hne).2.2.2 h
  have hM12_disj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    refine disjoint_left.mpr fun q h1 h2 => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
    obtain ⟨b, hb, he⟩ := mem_image.mp h2
    by_cases hab : a = b
    · subst hab; exact (hE_prop a (hME ha)).2.2 he.symm
    · exact (hMdisj a ha b hb hab).2.1 he.symm
  have hcast : ∀ {q₁ q₂ : Quotient r} (he : q₁ = q₂) (a : Fiber ψ hs q₁),
      (cast (by rw [he]) a : Fiber ψ hs q₂).1 = a.1 := by
    rintro q₁ _ rfl a; rfl
  let prod_split : BlockChoice ψ hs ≃
      ((p : M) → Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) × ((q : Rest) → Fiber ψ hs q.1) :=
    { toFun := fun c => (fun p => (c p.1.1, c p.1.2), fun q => c q.1)
      invFun := fun fg q =>
        if h1 : q ∈ M.image Prod.fst then
          cast (by rw [(Classical.choose_spec (mem_image.mp h1)).2])
            (fg.1 ⟨Classical.choose (mem_image.mp h1),
              (Classical.choose_spec (mem_image.mp h1)).1⟩).1
        else if h2 : q ∈ M.image Prod.snd then
          cast (by rw [(Classical.choose_spec (mem_image.mp h2)).2])
            (fg.1 ⟨Classical.choose (mem_image.mp h2),
              (Classical.choose_spec (mem_image.mp h2)).1⟩).2
        else fg.2 ⟨q, by rw [hends_bi]; simp [h1, h2]⟩
      left_inv := fun c => by
        funext q
        dsimp only
        split_ifs with h1 h2
        · apply Subtype.ext
          rw [hcast (Classical.choose_spec (mem_image.mp h1)).2]
          exact congrArg (fun q' => (c q').1) (Classical.choose_spec (mem_image.mp h1)).2
        · apply Subtype.ext
          rw [hcast (Classical.choose_spec (mem_image.mp h2)).2]
          exact congrArg (fun q' => (c q').1) (Classical.choose_spec (mem_image.mp h2)).2
        · rfl
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · funext ⟨p, hp⟩
          have h1 : p.1 ∈ M.image Prod.fst := mem_image.mpr ⟨p, hp, rfl⟩
          have h2n : p.2 ∉ M.image Prod.fst := fun h =>
            Finset.disjoint_left.mp hM12_disj h (mem_image.mpr ⟨p, hp, rfl⟩)
          have h2 : p.2 ∈ M.image Prod.snd := mem_image.mpr ⟨p, hp, rfl⟩
          apply Prod.ext
          · dsimp only
            split_ifs
            have heqp : Classical.choose (mem_image.mp h1) = p :=
              hM1_inj (Classical.choose_spec (mem_image.mp h1)).1 hp
                (Classical.choose_spec (mem_image.mp h1)).2
            apply Subtype.ext
            rw [hcast (Classical.choose_spec (mem_image.mp h1)).2]
            exact congrArg (fun x : M => (f x).1.1) (Subtype.ext heqp)
          · dsimp only
            split_ifs
            have heqp : Classical.choose (mem_image.mp h2) = p :=
              hM2_inj (Classical.choose_spec (mem_image.mp h2)).1 hp
                (Classical.choose_spec (mem_image.mp h2)).2
            apply Subtype.ext
            rw [hcast (Classical.choose_spec (mem_image.mp h2)).2]
            exact congrArg (fun x : M => (f x).2.1) (Subtype.ext heqp)
        · funext ⟨q, hq⟩
          dsimp only
          rw [hends_bi, mem_union, not_or] at hq
          split_ifs with h1 h2
          · exact absurd h1 hq.1
          · exact absurd h2 hq.2
          · rfl }
  let Allowed (p : M) := {u : Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2 // u ≠ badPair p}
  let GoodSub := ((p : M) → Allowed p) × ((q : Rest) → Fiber ψ hs q.1)
  let toChoice : GoodSub → BlockChoice ψ hs :=
    fun ⟨f, g⟩ => prod_split.symm (fun p => (f p).1, g)
  have hBad_sub : ∀ c ∈ Bad, ∃ x : GoodSub, toChoice x = c := by
    intro c hc
    have hforb := (mem_filter.mp hc).2
    refine ⟨(fun p => ⟨(c p.1.1, c p.1.2), fun he => ?_⟩, fun q => c q.1), ?_⟩
    · have h1 : ((c p.1.1).1 : G) ∈ Set.range fun q => ((c q).1 : G) := ⟨p.1.1, rfl⟩
      have h2 : ((c p.1.2).1 : G) ∈ Set.range fun q => ((c q).1 : G) := ⟨p.1.2, rfl⟩
      have hsum : ((c p.1.1).1 : G) + w = ((c p.1.2).1 : G) := by
        have h1e := congrArg (fun z : Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2 => (z.1.1 : G)) he
        have h2e := congrArg (fun z : Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2 => (z.2.1 : G)) he
        dsimp only at h1e h2e
        rw [h1e, h2e]
        exact hbadPair p
      exact hforb _ h1 (hsum ▸ h2)
    · exact prod_split.symm_apply_apply c
  have hBad_le : Bad.card ≤ Fintype.card GoodSub := by
    let T := (univ : Finset GoodSub).image toChoice
    have hsub : Bad ⊆ T := fun c hc => by
      obtain ⟨x, rfl⟩ := hBad_sub c hc
      exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hAllowed_card : ∀ p : M,
      (Fintype.card (Allowed p) : ℝ) ≤
        (15 / 16 : ℝ) * Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) := by
    intro p
    have hsub :
        Fintype.card (Allowed p) = Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) - 1 := by
      simp [Allowed]
    have hle16 : Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) ≤ 16 := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (card_fiber_le_four ψ hψs hs _) (card_fiber_le_four ψ hψs hs _)
    have hpos : 0 < Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) := by
      rw [Fintype.card_prod]
      exact Nat.mul_pos (card_fiber_pos ψ hψs hs _) (card_fiber_pos ψ hψs hs _)
    rw [hsub, Nat.cast_sub hpos, Nat.cast_one]
    have hleR : (Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) : ℝ) ≤ 16 := by
      exact_mod_cast hle16
    linarith
  have hChoice_split : (Fintype.card (BlockChoice ψ hs) : ℝ) =
      (∏ p : M, (Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2) : ℝ)) *
        (∏ q : Rest, (Fintype.card (Fiber ψ hs q.1) : ℝ)) := by
    have := Fintype.card_congr prod_split
    rw [this, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    push_cast
    rfl
  calc (Nat.card BadType : ℝ) = (Bad.card : ℝ) := by exact_mod_cast hBad_eq.symm
    _ ≤ (Fintype.card GoodSub : ℝ) := by exact_mod_cast hBad_le
    _ = (∏ p : M, (Fintype.card (Allowed p) : ℝ)) *
          (∏ q : Rest, (Fintype.card (Fiber ψ hs q.1) : ℝ)) := by
        rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
        push_cast; rfl
    _ ≤ (∏ p : M, ((15 / 16 : ℝ) *
          Fintype.card (Fiber ψ hs p.1.1 × Fiber ψ hs p.1.2))) *
          (∏ q : Rest, (Fintype.card (Fiber ψ hs q.1) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        gcongr with p _
        exact hAllowed_card p
    _ = (15 / 16 : ℝ) ^ M.card * (Fintype.card (BlockChoice ψ hs) : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          mul_assoc, ← hChoice_split]
    _ = (15 / 16 : ℝ) ^ M.card * (Nat.card (BlockChoice ψ hs) : ℝ) := by
        rw [Nat.card_eq_fintype_card]

end Helpers

section WeightsAndParity

private lemma sharp_weight_algebra {r a : ℕ} (hr : 1 ≤ r) (ha : a ≤ r) (U V : ℝ) :
    ((2 ^ a - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * U) +
      ((2 ^ r - 2 ^ a : ℕ) : ℝ) * (((2 : ℝ) ^ (r - 1) - 1) * U + V) =
      ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + a - 1) - 2 ^ (r + 1) + 2 ^ a) * U +
        ((2 : ℝ) ^ r - 2 ^ a) * V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
    Nat.cast_sub (Nat.pow_le_pow_right (by decide) ha)]
  simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.succ_sub_one,
    show 2 * (k + 1) - 1 = k + k + 1 by omega, show k + 1 + a - 1 = k + a by omega,
    pow_succ, pow_add]
  push_cast
  ring

open Classical in
private lemma sum_index_two_weights (r₁ r₂ : ℕ) (hr : 1 ≤ r₁ + r₂)
    (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i) (U V : ℝ)
    [Fintype {H : AddSubgroup (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2)) |
      H.index = 2}] :
    let P := ((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2)
    let r := r₁ + r₂
    ∑ H : {H : AddSubgroup P | H.index = 2},
      (((Nat.card (H.1[2]) : ℝ) - 1) * U +
        if (Nat.card (H.1[2]) = 2 ^ r) then U else V) =
      ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + r₁ - 1) - 2 ^ (r + 1) + 2 ^ r₁) * U +
        ((2 : ℝ) ^ r - 2 ^ r₁) * V := by
  classical
  intro P r
  let I := {H : AddSubgroup P | H.index = 2}
  let hi := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r}
  let lo := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r - 1}
  have hpr (i : Fin r₁) : 2 ∣ 2 ^ α i := dvd_pow_self 2 (by have := hα i; omega)
  have hc : Nat.card (P[2]) = 2 ^ r := by
    dsimp only [P, r]
    rw [card_twoTorsion_prod, card_twoTorsion_pi, card_twoTorsion_pi]
    simp only [card_twoTorsion_zmod _ (hpr _), card_twoTorsion_zmod 2 dvd_rfl, prod_const,
      card_univ, Fintype.card_fin, pow_add]
  let k := (∑ i, α i) + r₂
  have hPcard : Nat.card P = 2 ^ k := by
    dsimp only [P, k]
    rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
    simp only [Nat.card_zmod, prod_pow_eq_pow_sum]
  have hP : ∃ m : ℕ, ∀ x : P, (2 ^ m : ℕ) • x = 0 :=
    ⟨k, fun x => hPcard ▸ card_nsmul_eq_zero' (x := x)⟩
  have ht (H : AddSubgroup P) : 2 ^ AddGroup.rank H = Nat.card (H[2]) :=
    pow_rank_eq_card_twoTorsion H
      ⟨k, fun x => Subtype.ext (hPcard ▸ card_nsmul_eq_zero' (x := x.val))⟩
  have split_rank (H : I) : AddGroup.rank H.1 = r ∨ AddGroup.rank H.1 = r - 1 := by
    obtain ⟨hy, hn⟩ := index_two_rank_of_twoTorsion hP hr hc H.val H.property
    exact (Classical.em (P[2] ≤ H.val)).imp hy hn
  let weight (H : AddSubgroup P) : ℝ :=
    ((Nat.card (H[2]) : ℝ) - 1) * U + if (Nat.card (H[2]) = 2 ^ r) then U else V
  let finSub : Finite (AddSubgroup P) := Finite.of_injective _ SetLike.coe_injective
  let enumSub := Fintype.ofFinite (AddSubgroup P)
  have decomp : I = hi ∪ lo := by
    ext H
    exact ⟨fun h => (split_rank ⟨H, h⟩).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have disj : Disjoint hi lo := by
    apply Set.disjoint_left.mpr
    rintro H ⟨_, hh⟩ ⟨_, hl⟩
    dsimp only [r] at hh hl
    omega
  have hhi (H : AddSubgroup P) (h : H ∈ hi) : weight H = (2 : ℝ) ^ r * U := by
    dsimp only [weight]
    split_ifs with hcard
    · rw [← ht H, h.2, Nat.cast_pow, Nat.cast_ofNat]; ring
    · exact absurd (by rw [← ht H, h.2]) hcard
  have hlo (H : AddSubgroup P) (h : H ∈ lo) :
      weight H = ((2 : ℝ) ^ (r - 1) - 1) * U + V := by
    have hne : Nat.card (H[2]) ≠ 2 ^ r := by
      rw [← ht H, h.2]
      intro he
      have := Nat.pow_right_injective (by decide : 1 < 2) he
      dsimp only [r] at hr this
      omega
    dsimp only [weight]
    split_ifs with hcard
    · exact absurd hcard hne
    · rw [← ht H, h.2, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨countHi, countLo⟩ := ncard_index_two_addSubgroup_rank r₁ r₂ hr α hα
  change hi.ncard = 2 ^ r₁ - 1 at countHi
  change lo.ncard = 2 ^ r - 2 ^ r₁ at countLo
  rw [← Finset.sum_subtype I.toFinset (fun _ => Set.mem_toFinset) weight]
  have split : I.toFinset = hi.toFinset ∪ lo.toFinset := by
    ext H; simp only [Set.mem_toFinset, Finset.mem_union]
    exact Set.ext_iff.mp decomp H
  rw [split, sum_union (by simpa using disj)]
  rw [sum_congr rfl (fun H h => hhi H (Set.mem_toFinset.mp h)),
    sum_congr rfl (fun H h => hlo H (Set.mem_toFinset.mp h))]
  simp only [sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', countHi, countLo]
  exact sharp_weight_algebra (a := r₁) hr (Nat.le_add_right r₁ r₂) U V

private lemma parity_family {P K : Type*} [AddCommGroup P] [AddCommGroup K] :
    ∃ χ : {H : AddSubgroup P | H.index = 2} → (P × K →+ ZMod 2),
      (∀ i, Function.Surjective (χ i)) ∧
      (∀ i x, χ i x = 0 ↔ x.1 ∈ i.val) ∧
      Function.Injective χ := by
  classical
  let I := {H : AddSubgroup P | H.index = 2}
  have q (H : I) :
      ∃ ψ : P →+ ZMod 2, Function.Surjective ψ ∧ ∀ x, ψ x = 0 ↔ x ∈ H.val := by
    have hc : Nat.card (P ⧸ H.val) = 2 := H.property
    let factTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let cyclic := isAddCyclic_of_prime_card hc
    let e : (P ⧸ H.val) ≃+ ZMod 2 :=
      addEquivOfAddCyclicCardEq (hc.trans (Nat.card_zmod 2).symm)
    refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' H.val),
      e.surjective.comp (QuotientAddGroup.mk'_surjective _), fun x => ?_⟩
    change e (QuotientAddGroup.mk x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact QuotientAddGroup.eq_zero_iff _
  choose f hf hmem using q
  let χ (H : I) := (f H).comp (AddMonoidHom.fst P K)
  have hχ (H : I) (x : P × K) : χ H x = 0 ↔ x.1 ∈ H.val := hmem H x.1
  refine ⟨χ, fun H => (hf H).comp (fun p => ⟨(p, 0), rfl⟩), hχ, fun H₁ H₂ he => ?_⟩
  apply Subtype.ext
  ext p
  have := congrArg (fun g : P × K →+ ZMod 2 => g (p, 0) = 0) he
  simpa only [eq_iff_iff, hχ] using this

open Classical in
private lemma parity_kernel_card {P K : Type*} [AddCommGroup P] [Fintype P] [AddCommGroup K]
    [Fintype K] (hK : Odd (Fintype.card K))
    (H : AddSubgroup P) (χ : P × K →+ ZMod 2) (hχ : ∀ x, χ x = 0 ↔ x.1 ∈ H) :
    (univ.filter fun s : P × K => s + s = 0 ∧ χ s = 0).card = Nat.card (H[2]) := by
  let Z := univ.filter fun s : P × K => s + s = 0 ∧ χ s = 0
  have memZ (x : P × K) : x ∈ Z ↔ x + x = 0 ∧ x.1 ∈ H := by simp [Z, hχ]
  have oddZero {k : K} (h : k + k = 0) : k = 0 := by
    have h1 : addOrderOf k ∣ 2 :=
      addOrderOf_dvd_of_nsmul_eq_zero (by simpa only [two_nsmul] using h)
    have hd := Nat.dvd_gcd h1 (addOrderOf_dvd_card (x := k))
    have hg : Nat.gcd 2 (Fintype.card K) = 1 := Nat.coprime_two_left.mpr hK
    rwa [hg, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hd
  let e : Z ≃ H[2] := {
    toFun := fun x => ⟨⟨x.1.1, ((memZ _).mp x.2).2⟩, (AddSubgroup.torsionBy.nsmul_iff
      (n := 2)).2 (Subtype.ext (by
        change 2 • x.1.1 = 0
        rw [two_nsmul]; exact congrArg Prod.fst ((memZ _).mp x.2).1))⟩
    invFun := fun z => ⟨(z.1.1, 0), (memZ _).mpr ⟨Prod.ext (by
      change z.1.1 + z.1.1 = 0
      rw [← two_nsmul]
      exact congrArg Subtype.val ((AddSubgroup.torsionBy.nsmul_iff (n := 2)).1 z.2))
      (add_zero _), z.1.2⟩⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl
      (oddZero (congrArg Prod.snd ((memZ _).mp x.2).1)).symm)
    right_inv := fun _ => rfl }
  change Z.card = _
  exact (show Z.card = Nat.card Z by simp [Nat.card_eq_fintype_card]).trans (Nat.card_congr e)

private lemma maxDistinct_count_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : maxDistinctSumFreeCount A = maxDistinctSumFreeCount B := by
  let f := e.toEquiv.toOrderIsoSet
  have hp (S : Set A) : IsDistinctSumFreeSet (f S) ↔ IsDistinctSumFreeSet S := by
    change IsDistinctSumFreeSet (e '' S) ↔ _
    constructor
    · intro h x hx y hy hxy hz1 hz2 hsum
      apply h (e x) ⟨x, hx, rfl⟩ (e y) ⟨y, hy, rfl⟩ (e.injective.ne hxy)
      · rw [← map_add]; exact e.injective.ne hz1
      · rw [← map_add]; exact e.injective.ne hz2
      · exact ⟨x + y, hsum, map_add _ _ _⟩
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hz1 hz2 ⟨z, hz, hsum⟩
      rw [← map_add] at hz1 hz2 hsum
      exact h x hx y hy (fun he => hxy (congrArg _ he))
        (fun he => hz1 (congrArg _ he)) (fun he => hz2 (congrArg _ he))
        (e.injective hsum ▸ hz)
  apply Set.ncard_congr'
  refine f.toEquiv.subtypeEquiv (fun S => ?_)
  change Maximal IsDistinctSumFreeSet S ↔ Maximal IsDistinctSumFreeSet (f S)
  constructor
  · intro h
    refine ⟨(hp _).mpr h.prop, fun T ht hST => ?_⟩
    obtain ⟨U, rfl⟩ := f.surjective T
    exact f.monotone (h.le_of_ge ((hp U).mp ht) (f.le_iff_le.mp hST))
  · intro h
    refine ⟨(hp _).mp h.prop, fun T ht hST =>
      f.le_iff_le.mp (h.le_of_ge ((hp T).mpr ht) (f.monotone hST))⟩

private lemma rpow_error {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ) (R : ℝ), N ≤ n →
      (4000000 : ℝ) * R ≤ n → (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * n) ≤
        η * 2 ^ ((n : ℝ) / 4 - R / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-1000000 * Real.logb 2 η)
  refine ⟨N, fun n R hn hR => ?_⟩
  conv_rhs =>
    lhs
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hη]
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have h := Nat.cast_le (α := ℝ).mpr hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma poly_rpow_error : ∃ N : ℕ, ∀ (n R : ℕ), N ≤ n → 4 * 10 ^ 18 * R ≤ n →
    (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
      (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) ≤
      (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := by
  refine ⟨5000000, fun n R hn hR => ?_⟩
  set m : ℕ := n / 50000
  have hm_ge : 100 ≤ m := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
  have hm_n : n ≤ 100000 * m := by
    have := Nat.div_add_mod n 50000
    have hlt := Nat.mod_lt n (by norm_num : 0 < 50000)
    omega
  have hm_rpow : (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hpow4 : (n : ℝ) ^ 4 ≤ (10 : ℝ) ^ 20 * (2 : ℝ) ^ ((n : ℝ) / 12500) := by
    have hn1 : (n : ℝ) ≤ 10 ^ 5 * (m : ℝ) := by exact_mod_cast hm_n
    have hn_le : (n : ℝ) ^ 4 ≤ (10 ^ 5 * (m : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn1 4
    have h4m : 4 * (m : ℝ) ≤ (n : ℝ) / 12500 := by
      have : 50000 * m ≤ n := Nat.mul_div_le n 50000
      have : (50000 : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast this
      linarith
    calc (n : ℝ) ^ 4 ≤ (10 ^ 5 * (m : ℝ)) ^ 4 := hn_le
      _ = (10 : ℝ) ^ 20 * (m : ℝ) ^ 4 := by ring
      _ ≤ (10 : ℝ) ^ 20 * ((2 : ℝ) ^ (m : ℝ)) ^ 4 := by
          gcongr
      _ = (10 : ℝ) ^ 20 * (2 : ℝ) ^ (4 * (m : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ (10 : ℝ) ^ 20 * (2 : ℝ) ^ ((n : ℝ) / 12500) := by
          gcongr; norm_num
  have h2_big : 2 * (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ ((n : ℝ) / 50000) := by
    have hle : (100 : ℝ) ≤ (n : ℝ) / 50000 := by
      have : (5000000 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc 2 * (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (100 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 50000) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
  have hpow4_clean : (n : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 10000) := by
    calc (n : ℝ) ^ 4 ≤ (10 : ℝ) ^ 20 * (2 : ℝ) ^ ((n : ℝ) / 12500) := hpow4
      _ = (1 / 2 : ℝ) * (2 * (10 : ℝ) ^ 20) * (2 : ℝ) ^ ((n : ℝ) / 12500) := by ring
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 50000) * (2 : ℝ) ^ ((n : ℝ) / 12500) := by
          gcongr
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 10000) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2; ring
  have hRn : (R : ℝ) ≤ n := by
    have : R ≤ n := by omega
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hR_le : (160 : ℝ) * (R : ℝ) ≤ (n : ℝ) / 1000 := by
    have h1 : (4 * 10 ^ 18 : ℝ) * (R : ℝ) ≤ n := by exact_mod_cast hR
    linarith
  have hterm1 : (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := by
    have hpoly : (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2)) ≤ (n : ℝ) ^ 4 := by
      have h1 : 1 + (n : ℝ) / 2 ≤ n := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      calc (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2))
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ)) := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    calc (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8))
        = (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2)) *
            (2 : ℝ) ^ ((n : ℝ) / 8) := by ring
      _ ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ ((n : ℝ) / 8) := by gcongr
      _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 10000)) *
            (2 : ℝ) ^ ((n : ℝ) / 8) := by gcongr
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 10000 + (n : ℝ) / 8) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := by
          gcongr
          · norm_num
          · linarith
  have hterm2 : (R : ℝ) ^ 2 * ((n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4 -
        ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := by
    have hpoly : (R : ℝ) ^ 2 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      calc (R : ℝ) ^ 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 2 * (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    calc (R : ℝ) ^ 2 * ((n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4 -
          ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)))
        = ((R : ℝ) ^ 2 * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by ring
      _ ≤ (n : ℝ) ^ 4 *
            (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by gcongr
      _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 10000)) *
            (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by gcongr
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 10000 +
            ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := by
          gcongr
          · norm_num
          · linarith
  calc _ = (R : ℝ) ^ 2 *
          ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8)) +
        (R : ℝ) ^ 2 * ((n : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) +
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) :=
          add_le_add hterm1 hterm2
    _ = (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := by ring

end WeightsAndParity

section Main

private abbrev ZParity {G : Type*} [AddCommGroup G] {I : Type*}
    (χ : I → G →+ ZMod 2) (i : I) :=
  {s : G // s + s = 0 ∧ χ i s = 0}

private def InBadChoice {G : Type*} [AddCommGroup G] {I : Type*}
    (χ : I → G →+ ZMod 2) (i : I) (s : ZParity χ i)
    (c : BlockChoice (χ i) s.2.1) : Prop :=
  (s.1 ≠ 0 ∧ ∃ i' : I, i' ≠ i ∧
    ((Set.range fun q => ((c q).1 : G)) ∩
      {x : G | χ i' x = 0 ∧ χ i x = 1}).ncard ≤ 1) ∨
  (∃ w : G, w ≠ 0 ∧ w ≠ s.1 ∧ χ i w = 0 ∧
    ∀ u ∈ Set.range (fun q => ((c q).1 : G)),
      u + w ∉ Set.range (fun q => ((c q).1 : G)))

private abbrev GoodChoice {G : Type*} [AddCommGroup G] {I : Type*}
    (χ : I → G →+ ZMod 2) (i : I) (s : ZParity χ i) :=
  {c : BlockChoice (χ i) s.2.1 // ¬ InBadChoice χ i s c}

open Classical in
private lemma seed_incompat_pair {G I : Type*} [AddCommGroup G] [Fintype G]
    (χ : I → G →+ ZMod 2) (onto : ∀ i, Function.Surjective (χ i))
    (hχinj : Function.Injective χ) {R : ℕ} (hR1 : 1 ≤ R)
    (hzero_nat : Nat.card {x : G // x + x = 0} = R)
    (hCeN : 4 * 10 ^ 18 * R ≤ Fintype.card G) :
    ∀ x y : Σ (i : I) (s : ZParity χ i), GoodChoice χ i s,
      x ≠ y → ¬ IsDistinctSumFreeSet
        (seed (χ x.1) x.2.1.2.1 x.2.2.1 ∪
          seed (χ y.1) y.2.1.2.1 y.2.2.1) := by
  have hzero : (univ.filter fun x : G => x + x = 0).card = R := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hzero_nat
  let n := Fintype.card G
  let ι := Σ (i : I) (s : ZParity χ i), GoodChoice χ i s
  let S_seed (x : ι) : Set G := seed (χ x.1) x.2.1.2.1 x.2.2.1
  change ∀ x y : ι, x ≠ y → ¬ IsDistinctSumFreeSet (S_seed x ∪ S_seed y)
  intro ⟨i₁, s₁, c₁, hc₁⟩ ⟨i₂, s₂, c₂, hc₂⟩ hne hfree
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hs : s₁ = s₂
    · subst hs
      have hcc : c₁ ≠ c₂ := fun h => hne (by subst h; rfl)
      exact seed_incompat_same (χ i₁) s₁.2.2 s₁.2.1 hcc hfree
    · have hsne : s₁.1 ≠ s₂.1 := fun h => hs (Subtype.ext h)
      by_cases hs20 : s₂.1 = 0
      · have hs10 : s₁.1 ≠ 0 := fun h => hsne (h.trans hs20.symm)
        have hbad_small :
            (univ.filter fun x : G => x + x = 0 ∨ x + x = s₁.1).card ≤ 2 * R := by
          have hcov : (univ.filter fun x : G => x + x = 0 ∨ x + x = s₁.1) ⊆
              (univ.filter fun x : G => x + x = 0) ∪
                (univ.filter fun x : G => x + x = s₁.1) :=
            fun x hx => by
              rcases (mem_filter.mp hx).2 with h | h
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
          calc _ ≤ (univ.filter fun x : G => x + x = 0).card +
                (univ.filter fun x : G => x + x = s₁.1).card :=
                (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
            _ ≤ R + R :=
                Nat.add_le_add (by rw [hzero])
                  ((by convert two_sum_card_le s₁.1 :
                    (univ.filter fun x : G => x + x = s₁.1).card ≤
                      (univ.filter fun x : G => x + x = 0).card).trans hzero.le)
            _ = 2 * R := by ring
        have hex : ∃ x : Odd' (χ i₁),
            (x : G) + (x : G) ≠ 0 ∧ (x : G) + (x : G) ≠ s₁.1 := by
          by_contra h
          push Not at h
          have hsub : (univ : Finset (Odd' (χ i₁))).map
              ⟨Subtype.val, Subtype.val_injective⟩ ⊆
              univ.filter fun x : G => x + x = 0 ∨ x + x = s₁.1 := by
            intro g hg
            obtain ⟨x, _, rfl⟩ := mem_map.mp hg
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            by_cases h0 : (x : G) + (x : G) = 0
            · exact Or.inl h0
            · exact Or.inr (h x h0)
          have hcard_le : Fintype.card (Odd' (χ i₁)) ≤ 2 * R := by
            calc Fintype.card (Odd' (χ i₁)) =
                  ((univ : Finset (Odd' (χ i₁))).map
                    ⟨Subtype.val, Subtype.val_injective⟩).card := by simp
              _ ≤ (univ.filter fun x : G => x + x = 0 ∨ x + x = s₁.1).card :=
                  Finset.card_le_card hsub
              _ ≤ 2 * R := hbad_small
          have hmul := card_odd_mul_two (χ i₁) (onto i₁)
          change Fintype.card (Odd' (χ i₁)) * 2 = n at hmul
          omega
        obtain ⟨x, hx0, hxs⟩ := hex
        let r₂ := blockSetoid (χ i₁) s₂.2.1
        let q₁ := Quotient.mk r₂ x
        let y : Odd' (χ i₁) := ⟨(x : G) + s₁.1, by rw [map_add, x.2, s₁.2.2, add_zero]⟩
        let q₂ := Quotient.mk r₂ y
        let u : G := ((c₂ q₁).1 : G)
        let v : G := ((c₂ q₂).1 : G)
        have hmem_u : u ∈ blockFinset (0 : G) (x : G) := by
          have h1 : u ∈ blockFinset s₂.1 (x : G) :=
            (blockRel_iff_mem _ _).mp (Quotient.eq.mp (c₂ q₁).2.symm)
          exact (congrArg (fun a => u ∈ blockFinset a (x : G)) hs20).mp h1
        have hmem_v : v ∈ blockFinset (0 : G) (y : G) := by
          have h1 : v ∈ blockFinset s₂.1 (y : G) :=
            (blockRel_iff_mem _ _).mp (Quotient.eq.mp (c₂ q₂).2.symm)
          exact (congrArg (fun a => v ∈ blockFinset a (y : G)) hs20).mp h1
        have hu_pair : u = (x : G) ∨ u = -(x : G) := by
          simp only [blockFinset, add_zero, mem_insert, mem_singleton] at hmem_u; tauto
        have hv_pair : v = (x : G) + s₁.1 ∨ v = -(x : G) + s₁.1 := by
          simp only [blockFinset, add_zero, y, mem_insert, mem_singleton] at hmem_v
          rcases hmem_v with h | h | h | h
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inr (by rw [h, neg_add, neg_eq_of_add_eq_zero_left s₁.2.1])
          · exact Or.inr (by rw [h, neg_add, neg_eq_of_add_eq_zero_left s₁.2.1])
        have huv_ne : u ≠ v := by
          intro he
          rcases hu_pair with hu1 | hu1 <;> rcases hv_pair with hv | hv
          · rw [hu1, hv] at he
            exact hs10 (add_left_cancel (he.symm.trans (add_zero _).symm))
          · rw [hu1, hv] at he
            exact hxs (calc (x : G) + (x : G) = (x : G) - -(x : G) := by abel
              _ = (x : G) - (-(x : G) + s₁.1) + s₁.1 := by abel
              _ = 0 + s₁.1 := by rw [← he, sub_self]
              _ = s₁.1 := zero_add _)
          · rw [hu1, hv] at he
            exact hxs (calc (x : G) + (x : G) = (x : G) + s₁.1 - -(x : G) - s₁.1 := by abel
              _ = -s₁.1 := by rw [← he, sub_self, zero_sub]
              _ = s₁.1 := neg_eq_of_add_eq_zero_left s₁.2.1)
          · rw [hu1, hv] at he
            exact hs10 (add_left_cancel (he.symm.trans (add_zero _).symm))
        have mu :
            u ∈ S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪ S_seed ⟨i₁, s₂, c₂, hc₂⟩ :=
          Or.inr (Or.inr ⟨q₁, rfl⟩)
        have mv :
            v ∈ S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪ S_seed ⟨i₁, s₂, c₂, hc₂⟩ :=
          Or.inr (Or.inr ⟨q₂, rfl⟩)
        have ms1 :
            s₁.1 ∈ S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪
              S_seed ⟨i₁, s₂, c₂, hc₂⟩ :=
          Or.inl (Or.inl (Or.inr rfl))
        have hχu : χ i₁ u = 1 := (c₂ q₁).1.2
        have hχv : χ i₁ v = 1 := (c₂ q₂).1.2
        have hus1 : u ≠ s₁.1 := fun h => by
          rw [h, s₁.2.2] at hχu; exact absurd hχu (by decide)
        have hvs1 : v ≠ s₁.1 := fun h => by
          rw [h, s₁.2.2] at hχv; exact absurd hχv (by decide)
        rcases hu_pair with hu1 | hu1 <;> rcases hv_pair with hv1 | hv1
        · have hsum : u + s₁.1 = v := by rw [hu1, hv1]
          exact hfree u mu s₁.1 ms1 hus1
            (fun e => hs10 (add_left_cancel (e.trans (add_zero u).symm)))
            (fun e => hvs1 (hsum.symm.trans e)) (by rw [hsum]; exact mv)
        · have hsum : u + v = s₁.1 := by rw [hu1, hv1]; abel
          exact hfree u mu v mv huv_ne (fun e => hus1 (hsum.symm.trans e).symm)
            (fun e => hvs1 (hsum.symm.trans e).symm) (by rw [hsum]; exact ms1)
        · have hsum : u + v = s₁.1 := by rw [hu1, hv1]; abel
          exact hfree u mu v mv huv_ne (fun e => hus1 (hsum.symm.trans e).symm)
            (fun e => hvs1 (hsum.symm.trans e).symm) (by rw [hsum]; exact ms1)
        · have hsum : u + s₁.1 = v := by rw [hu1, hv1]
          exact hfree u mu s₁.1 ms1 hus1
            (fun e => hs10 (add_left_cancel (e.trans (add_zero u).symm)))
            (fun e => hvs1 (hsum.symm.trans e)) (by rw [hsum]; exact mv)
      · apply hc₁
        refine Or.inr ⟨s₂.1, hs20, hsne.symm, s₂.2.2, fun u hu hmem => ?_⟩
        obtain ⟨q, rfl⟩ := hu
        obtain ⟨q', hq'⟩ := hmem
        have mu :
            ((c₁ q).1 : G) ∈
              S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪ S_seed ⟨i₁, s₂, c₂, hc₂⟩ :=
          Or.inl (Or.inr ⟨q, rfl⟩)
        have ms2 :
            s₂.1 ∈ S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪
              S_seed ⟨i₁, s₂, c₂, hc₂⟩ :=
          Or.inr (Or.inl (Or.inr rfl))
        have msum : ((c₁ q).1 : G) + s₂.1 ∈
            S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪ S_seed ⟨i₁, s₂, c₂, hc₂⟩ :=
          Or.inl (Or.inr ⟨q', hq'⟩)
        have h1 : ((c₁ q).1 : G) ≠ s₂.1 := fun h => by
          have := (c₁ q).1.2; rw [h, s₂.2.2] at this; exact absurd this (by decide)
        have h2 : ((c₁ q).1 : G) + s₂.1 ≠ ((c₁ q).1 : G) :=
          fun h => hs20 (by simpa using h)
        have h3 : ((c₁ q).1 : G) + s₂.1 ≠ s₂.1 := fun h => by
          have := (c₁ q).1.2
          rw [show ((c₁ q).1 : G) = 0 from by simpa using h, map_zero] at this
          exact absurd this (by decide)
        exact hfree _ mu _ ms2 h1 h2 h3 msum
  · have hW_ge : 2 ≤ ((Set.range fun q => ((c₂ q).1 : G)) ∩
        {x : G | χ i₁ x = 0 ∧ χ i₂ x = 1}).ncard := by
      by_cases hs20 : s₂.1 = 0
      · let S01 := univ.filter fun x : G => χ i₁ x = 0 ∧ χ i₂ x = 1
        have hS01_card : S01.card * 4 = n :=
          parity_quad_card (χ i₁) (χ i₂) (onto i₁) (onto i₂) (fun h => hi (hχinj h))
        let Q01 := univ.filter fun q : Quotient (blockSetoid (χ i₂) s₂.2.1) =>
          χ i₁ (q.out : G) = 0
        have hcov : S01 ⊆ Q01.biUnion fun q =>
            (univ : Finset (Fiber (χ i₂) s₂.2.1 q)).image fun x => (x.1 : G) := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := (mem_filter.mp hx).2
          let x' : Odd' (χ i₂) := ⟨x, hx2⟩
          let q := Quotient.mk (blockSetoid (χ i₂) s₂.2.1) x'
          have hmem0 : (q.out : G) ∈ blockFinset s₂.1 x :=
            (blockRel_iff_mem _ _).mp (Quotient.eq.mp (Quotient.out_eq q).symm)
          have hmem : (q.out : G) ∈ blockFinset (0 : G) x :=
            (congrArg (fun a => (q.out : G) ∈ blockFinset a x) hs20).mp hmem0
          have hqx1 : χ i₁ (q.out : G) = 0 := by
            simp only [blockFinset, add_zero, mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h | h <;> simp [h, hx1]
          exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hqx1⟩,
            mem_image.mpr ⟨⟨x', rfl⟩, mem_univ _, rfl⟩⟩
        have hQ01_ge : n ≤ 8 * Q01.card := by
          have hle2 : ∀ q : Quotient (blockSetoid (χ i₂) s₂.2.1),
              Fintype.card (Fiber (χ i₂) s₂.2.1 q) ≤ 2 := fun q => by
            have hb_eq : blockFinset s₂.1 (q.out : G) = blockFinset (0 : G) (q.out : G) :=
              congrArg (fun a => blockFinset a (q.out : G)) hs20
            rw [card_fiber_eq_out (χ i₂) s₂.2.2 s₂.2.1 q, hb_eq]
            by_cases hx : (q.out : G) + (q.out : G) = 0
            · rw [card_blockFinset_zero_eq_one hx]; decide
            · rw [card_blockFinset_zero_eq_two hx]
          have hsle : S01.card ≤ 2 * Q01.card := by
            calc S01.card ≤ (Q01.biUnion fun q =>
                  (univ : Finset (Fiber (χ i₂) s₂.2.1 q)).image
                    fun x => (x.1 : G)).card := Finset.card_le_card hcov
              _ ≤ ∑ q ∈ Q01, ((univ : Finset (Fiber (χ i₂) s₂.2.1 q)).image
                    fun x => (x.1 : G)).card := Finset.card_biUnion_le
              _ ≤ ∑ q ∈ Q01, Fintype.card (Fiber (χ i₂) s₂.2.1 q) :=
                  Finset.sum_le_sum fun _ _ => Finset.card_image_le
              _ ≤ ∑ _q ∈ Q01, 2 := Finset.sum_le_sum fun q _ => hle2 q
              _ = 2 * Q01.card := by simp [mul_comm]
          omega
        have hsub : (↑(Q01.image fun q => ((c₂ q).1 : G)) : Set G) ⊆
            (Set.range fun q => ((c₂ q).1 : G)) ∩
              {x : G | χ i₁ x = 0 ∧ χ i₂ x = 1} := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_image] at hx
          obtain ⟨q, hq, rfl⟩ := hx
          have hmem0 : ((c₂ q).1 : G) ∈ blockFinset s₂.1 (q.out : G) :=
            (blockRel_iff_mem _ _).mp
              (Quotient.eq.mp ((Quotient.out_eq q).trans (c₂ q).2.symm))
          have hmem : ((c₂ q).1 : G) ∈ blockFinset (0 : G) (q.out : G) :=
            (congrArg (fun a => ((c₂ q).1 : G) ∈ blockFinset a (q.out : G)) hs20).mp
              hmem0
          have hq0 := (mem_filter.mp hq).2
          have hc0 : χ i₁ ((c₂ q).1 : G) = 0 := by
            simp only [blockFinset, add_zero, mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h | h <;> simp [h, hq0]
          exact ⟨⟨q, rfl⟩, hc0, (c₂ q).1.2⟩
        have hinj : Set.InjOn (fun q => ((c₂ q).1 : G)) (Q01 : Set _) :=
          fun q₁ _ q₂ _ h => by
            have h' : (c₂ q₁).1 = (c₂ q₂).1 := Subtype.ext h
            rw [← (c₂ q₁).2, ← (c₂ q₂).2, h']
        calc 2 ≤ Q01.card := by omega
          _ = (Q01.image fun q => ((c₂ q).1 : G)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ = (↑(Q01.image fun q => ((c₂ q).1 : G)) : Set G).ncard :=
              (Set.ncard_coe_finset _).symm
          _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
      · by_contra hle
        push Not at hle
        exact hc₂ (Or.inl ⟨hs20, i₁, hi, Nat.lt_succ_iff.mp (by omega)⟩)
    have hW_ne : (((Set.range fun q => ((c₂ q).1 : G)) ∩
        {x : G | χ i₁ x = 0 ∧ χ i₂ x = 1}) \ {s₁.1}).Nonempty := by
      rw [← Set.ncard_pos (s := _)]
      have h1 : (((Set.range fun q => ((c₂ q).1 : G)) ∩
          {x : G | χ i₁ x = 0 ∧ χ i₂ x = 1}) \ {s₁.1}).ncard + 1 ≥ 2 := by
        by_cases hm : s₁.1 ∈ (Set.range fun q => ((c₂ q).1 : G)) ∩
            {x : G | χ i₁ x = 0 ∧ χ i₂ x = 1}
        · rw [Set.ncard_sdiff_singleton_add_one hm]
          exact hW_ge
        · rw [Set.sdiff_singleton_eq_self hm]; omega
      omega
    obtain ⟨w, ⟨⟨qw, hw_eq⟩, hw1, hw2⟩, hws1⟩ := hW_ne
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw2; exact absurd hw2 (by decide)
    apply hc₁
    refine Or.inr ⟨w, hw0, hws1, hw1, fun u hu hmem => ?_⟩
    obtain ⟨qu, rfl⟩ := hu
    obtain ⟨qu', hqu'⟩ := hmem
    have mu :
        ((c₁ qu).1 : G) ∈
          S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪ S_seed ⟨i₂, s₂, c₂, hc₂⟩ :=
      Or.inl (Or.inr ⟨qu, rfl⟩)
    have mw : w ∈ S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪
        S_seed ⟨i₂, s₂, c₂, hc₂⟩ :=
      Or.inr (Or.inr ⟨qw, hw_eq⟩)
    have msum : ((c₁ qu).1 : G) + w ∈
        S_seed ⟨i₁, s₁, c₁, hc₁⟩ ∪ S_seed ⟨i₂, s₂, c₂, hc₂⟩ :=
      Or.inl (Or.inr ⟨qu', hqu'⟩)
    have h1 : ((c₁ qu).1 : G) ≠ w := fun h => by
      have := (c₁ qu).1.2; rw [h, hw1] at this; exact absurd this (by decide)
    have h2 : ((c₁ qu).1 : G) + w ≠ ((c₁ qu).1 : G) := fun h => hw0 (by simpa using h)
    have h3 : ((c₁ qu).1 : G) + w ≠ w := fun h => by
      have := (c₁ qu).1.2
      rw [show ((c₁ qu).1 : G) = 0 from by simpa using h, map_zero] at this
      exact absurd this (by decide)
    exact hfree _ mu _ mw h1 h2 h3 msum

open Classical in
private lemma bad_choice_card_le {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (χ : I → G →+ ZMod 2) (onto : ∀ i, Function.Surjective (χ i))
    (hχinj : Function.Injective χ) {R : ℕ} (hI_card : Fintype.card I ≤ R)
    (hzero_nat : Nat.card {x : G // x + x = 0} = R) (hn_ge_32 : 32 ≤ Fintype.card G)
    (i : I) (s : ZParity χ i) :
    (Nat.card {c : BlockChoice (χ i) s.2.1 // InBadChoice χ i s c} : ℝ) ≤
      (R : ℝ) * (1 + (Fintype.card G : ℝ) / 2) *
          (2 : ℝ) ^ ((Fintype.card G : ℝ) / 8) +
        (Fintype.card G : ℝ) *
          (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 -
            ((Fintype.card G : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by
  let n := Fintype.card G
  let I' := (univ : Finset I).filter (fun i' => i' ≠ i)
  let W := univ.filter fun w : G => w ≠ 0 ∧ w ≠ s.1 ∧ χ i w = 0
  let BadAll := (univ : Finset (BlockChoice (χ i) s.2.1)).filter
    fun c => InBadChoice χ i s c
  let BadA := if hs0 : s.1 ≠ 0 then
    I'.biUnion fun i' =>
      (univ : Finset (BlockChoice (χ i) s.2.1)).filter fun c =>
        ((Set.range fun q => ((c q).1 : G)) ∩
          {x : G | χ i' x = 0 ∧ χ i x = 1}).ncard ≤ 1
    else ∅
  let BadB := W.biUnion fun w =>
    (univ : Finset (BlockChoice (χ i) s.2.1)).filter fun c =>
      ∀ u ∈ Set.range (fun q => ((c q).1 : G)),
        u + w ∉ Set.range (fun q => ((c q).1 : G))
  have hBad_cov : BadAll ⊆ BadA ∪ BadB := by
    intro c hc
    rcases (mem_filter.mp hc).2 with ⟨hs0, i', hi', hnc⟩ | ⟨w, hw0, hws, hwi, hforb⟩
    · refine mem_union_left _ ?_
      dsimp only [BadA]
      rw [dite_eq_left_of_eq_true (eq_true hs0)]
      refine mem_biUnion.mpr ⟨i', mem_filter.mpr ⟨mem_univ _, hi'⟩,
        mem_filter.mpr ⟨mem_univ _, hnc⟩⟩
    · refine mem_union_right _ (mem_biUnion.mpr ⟨w,
        mem_filter.mpr ⟨mem_univ _, hw0, hws, hwi⟩,
        mem_filter.mpr ⟨mem_univ _, hforb⟩⟩)
  have hBadA_le : (BadA.card : ℝ) ≤
      (R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) := by
    by_cases hs0 : s.1 ≠ 0
    · dsimp only [BadA]
      rw [dite_eq_left_of_eq_true (eq_true hs0)]
      have hQ_le : Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) ≤ n / 2 := by
        have h1 : Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) ≤
            Fintype.card (Odd' (χ i)) :=
          Fintype.card_le_of_injective Quotient.out (fun q₁ q₂ h => by
            rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, h])
        have h2 := card_odd_mul_two (χ i) (onto i)
        change Fintype.card (Odd' (χ i)) * 2 = n at h2
        omega
      calc ((I'.biUnion fun i' =>
            (univ : Finset (BlockChoice (χ i) s.2.1)).filter fun c =>
              ((Set.range fun q => ((c q).1 : G)) ∩
                {x : G | χ i' x = 0 ∧ χ i x = 1}).ncard ≤ 1).card : ℝ)
          ≤ ∑ i' ∈ I',
              (((univ : Finset (BlockChoice (χ i) s.2.1)).filter fun c =>
                ((Set.range fun q => ((c q).1 : G)) ∩
                  {x : G | χ i' x = 0 ∧ χ i x = 1}).ncard ≤ 1).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _i' ∈ I',
              (((1 + Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) : ℕ) : ℝ) *
                (2 : ℝ) ^ ((n : ℝ) / 8)) := by
          refine Finset.sum_le_sum fun i' hi' => ?_
          have hne : χ i ≠ χ i' := fun h => (mem_filter.mp hi').2 (hχinj h).symm
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          have hba := card_bad_a (χ i) (χ i') (onto i) (onto i') hne s.2.2 s.2.1 hs0
            hn_ge_32
          have hq_nat : Nat.card (Quotient (blockSetoid (χ i) s.2.1)) =
              Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) :=
            Nat.card_eq_fintype_card
          exact hba.trans_eq (by rw [hq_nat])
        _ ≤ (R : ℝ) * ((1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul ?_ ?_ (by positivity) (Nat.cast_nonneg _)
            · have h1 : I'.card ≤ Fintype.card I := by
                calc I'.card ≤ (univ : Finset I).card := Finset.card_filter_le _ _
                  _ = Fintype.card I := by simp
              exact_mod_cast h1.trans hI_card
            · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) : ℝ) ≤
                  (n : ℝ) / 2 := by
                have : (Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) : ℝ) * 2 ≤ n := by
                  exact_mod_cast (by omega :
                    Fintype.card (Quotient (blockSetoid (χ i) s.2.1)) * 2 ≤ n)
                linarith
              push_cast; linarith
        _ = _ := by ring
    · dsimp only [BadA]
      split_ifs
      simp only [card_empty, Nat.cast_zero]
      positivity
  have hBadB_le : (BadB.card : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by
    have hchoice_le : (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) / 4) := by
      by_cases hs0 : s.1 = 0
      · rcases s with ⟨s_val, hs1, hs2⟩
        dsimp only at hs0 ⊢
        subst hs0
        have h := card_blockChoice_zero (χ i) (onto i)
        dsimp only at h
        rw [h]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        dsimp only [n]
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.card {x : G // x + x = 0 ∧ χ i x = 1})]
      · rw [card_blockChoice_ne_zero (χ i) (onto i) s.2.2 s.2.1 hs0]
    calc (BadB.card : ℝ)
        ≤ ∑ w ∈ W,
          (((univ : Finset (BlockChoice (χ i) s.2.1)).filter fun c =>
            ∀ u ∈ Set.range (fun q => ((c q).1 : G)),
              u + w ∉ Set.range (fun q => ((c q).1 : G))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W,
            (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨hw0, hws, hwi⟩ := (mem_filter.mp hw).2
          obtain ⟨m, hm1, hm2⟩ := card_bad_b (χ i) (onto i) s.2.2 s.2.1 hw0 hws hwi
          have hm1' : n ≤ 144 * m + 160 * R := by rwa [hzero_nat] at hm1
          have hrpow16 : (15 / 16 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / 16) := by
            have h1 : (15 / 16 : ℝ) ^ (16 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
            calc (15 / 16 : ℝ) ^ (m : ℝ)
                = ((15 / 16 : ℝ) ^ (16 : ℝ)) ^ ((m : ℝ) / 16) := by
                    rw [← Real.rpow_mul (by norm_num)]; ring_nf
              _ ≤ ((2 : ℝ)⁻¹) ^ ((m : ℝ) / 16) :=
                    Real.rpow_le_rpow (by positivity) h1 (by positivity)
              _ = (2 : ℝ) ^ (-(m : ℝ) / 16) := by
                    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
          have hm_exp : -(m : ℝ) / 16 ≤ -((n : ℝ) - 160 * (R : ℝ)) / (144 * 16) := by
            have hm1R : (n : ℝ) ≤ 144 * (m : ℝ) + 160 * (R : ℝ) := by exact_mod_cast hm1'
            linarith
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          have hchoice_nat : (Nat.card (BlockChoice (χ i) s.2.1) : ℝ) ≤
              (2 : ℝ) ^ ((n : ℝ) / 4) := by
            rw [Nat.card_eq_fintype_card]; exact hchoice_le
          calc _ ≤ (15 / 16 : ℝ) ^ m * (Nat.card (BlockChoice (χ i) s.2.1) : ℝ) := hm2
            _ ≤ (2 : ℝ) ^ (-(m : ℝ) / 16) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
                refine mul_le_mul ?_ hchoice_nat (Nat.cast_nonneg _) (by positivity)
                simpa only [Real.rpow_natCast] using hrpow16
            _ = (2 : ℝ) ^ ((n : ℝ) / 4 + -(m : ℝ) / 16) := by
                rw [mul_comm, ← Real.rpow_add (by norm_num)]
            _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by
                refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                linarith
      _ ≤ (n : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hW_le_n : W.card ≤ n :=
            (Finset.card_filter_le _ _).trans Finset.card_univ.le
          exact_mod_cast hW_le_n
  have hBad_nat : BadAll.card ≤ BadA.card + BadB.card :=
    (Finset.card_le_card hBad_cov).trans (Finset.card_union_le BadA BadB)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (BadAll.card : ℝ)
      ≤ ((BadA.card + BadB.card : ℕ) : ℝ) := Nat.cast_le.mpr hBad_nat
    _ = (BadA.card : ℝ) + (BadB.card : ℝ) := Nat.cast_add _ _
    _ ≤ _ := add_le_add hBadA_le hBadB_le

open Classical in
private lemma main_lower_bound {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (r₁ r₂ : ℕ) (α : Fin r₁ → ℕ) (K : Type)
      [AddCommGroup K] [Fintype K],
      1 ≤ r₁ + r₂ → (∀ i, 2 ≤ α i) → Odd (Fintype.card K) →
      N ≤ Fintype.card (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) →
      ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ (Fintype.card
        (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) /
          2 ^ (r₁ + r₂) →
      ((2 : ℝ) ^ (2 * (r₁ + r₂) - 1) + 2 ^ (r₁ + r₂ + r₁ - 1) -
          2 ^ (r₁ + r₂ + 1) + 2 ^ r₁) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) ×
                (Fin r₂ → ZMod 2) × K) : ℝ) / 4) +
          ((2 : ℝ) ^ (r₁ + r₂) - 2 ^ r₁ - η) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) ×
                (Fin r₂ → ZMod 2) × K) : ℝ) / 4 -
                (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2)) ≤
        (maxDistinctSumFreeCount
          (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := poly_rpow_error
  obtain ⟨N₂, hN₂⟩ := rpow_error hη
  refine ⟨max N₁ N₂, fun r₁ r₂ α K _ _ hr hα hK hn hC => ?_⟩
  let r := r₁ + r₂
  let A := (i : Fin r₁) → ZMod (2 ^ α i)
  let B := Fin r₂ → ZMod 2
  let P := A × B
  let G := P × K
  let n := Fintype.card G
  let R := (2 : ℕ) ^ r
  let I := {H : AddSubgroup P | H.index = 2}
  have finSub : Finite (AddSubgroup P) := Finite.of_injective _ SetLike.coe_injective
  let enumSub := Fintype.ofFinite (AddSubgroup P)
  let enumI := Fintype.ofFinite I
  let e : G ≃+ A × B × K := AddEquiv.prodAssoc
  have hncard : Fintype.card (A × B × K) = n := (Fintype.card_congr e.toEquiv).symm
  have hcnt : maxDistinctSumFreeCount (A × B × K) = maxDistinctSumFreeCount G :=
    (maxDistinct_count_congr e).symm
  change max N₁ N₂ ≤ Fintype.card (A × B × K) at hn
  change ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ (Fintype.card (A × B × K) : ℝ) / 2 ^ r at hC
  rw [hncard] at hn hC
  have hCeN : 4 * 10 ^ 18 * R ≤ n := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ r by positivity)).mp hC
    have h2 : ((4 * 10 ^ 18 : ℕ) : ℝ) * (R : ℝ) ≤ (n : ℝ) := by
      simpa only [R, Nat.cast_pow, Nat.cast_ofNat] using h1
    exact_mod_cast h2
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge_32 : 32 ≤ n := by
    have : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨χ, onto, mem, hχinj⟩ := parity_family (P := P) (K := K)
  have hpr (i : Fin r₁) : 2 ∣ 2 ^ α i := dvd_pow_self 2 (by have := hα i; omega)
  have hc : Nat.card (P[2]) = R := by
    change Nat.card ((A × B)[2]) = 2 ^ (r₁ + r₂)
    rw [card_twoTorsion_prod, card_twoTorsion_pi, card_twoTorsion_pi]
    simp only [card_twoTorsion_zmod _ (hpr _), card_twoTorsion_zmod 2 dvd_rfl, prod_const,
      card_univ, Fintype.card_fin, pow_add]
  have hzero : (univ.filter fun x : G => x + x = 0).card = R := by
    have h := parity_kernel_card hK (⊤ : AddSubgroup P) (0 : G →+ ZMod 2) (fun x => by simp)
    have et : (⊤ : AddSubgroup P)[2] ≃ P[2] :=
      { toFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
        invFun := fun z => ⟨⟨z.1, trivial⟩, Subtype.ext z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    convert h.trans ((Nat.card_congr et).trans hc) using 2
    ext x
    simp only [AddMonoidHom.zero_apply, and_true, mem_filter, mem_univ, true_and]
  have hzero_nat : Nat.card {x : G // x + x = 0} = R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hzero
  let Z := ZParity χ
  have hZ_card : ∀ i : I, Fintype.card (Z i) = Nat.card (i.1[2]) := fun i => by
    rw [Fintype.card_subtype]
    convert parity_kernel_card hK i.1 (χ i) (mem i)
  have hI_card : Fintype.card I ≤ R := by
    have hhall : I.ncard = R - 1 := by
      let k := (∑ i, α i) + r₂
      have hPcard : Nat.card P = 2 ^ k := by
        dsimp only [P, k]
        rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
        simp only [Nat.card_zmod, prod_pow_eq_pow_sum]
      obtain ⟨cH, cL⟩ := ncard_index_two_addSubgroup_rank r₁ r₂ hr α hα
      let hi := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r}
      let lo := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r - 1}
      have hP : ∃ m : ℕ, ∀ x : P, (2 ^ m : ℕ) • x = 0 :=
        ⟨k, fun x => hPcard ▸ card_nsmul_eq_zero' (x := x)⟩
      have decomp : I = hi ∪ lo := by
        ext H
        refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
        obtain ⟨hy, hno⟩ := index_two_rank_of_twoTorsion hP hr hc H h
        exact (Classical.em (P[2] ≤ H)).imp (fun hp => ⟨h, hy hp⟩) (fun hp => ⟨h, hno hp⟩)
      have disj : Disjoint hi lo := by
        refine Set.disjoint_left.mpr fun H hh hl => ?_
        dsimp only [hi, lo, r, Set.mem_ofPred_eq] at hh hl; omega
      rw [decomp, Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _)]
      dsimp only [R, r] at cL ⊢
      rw [cH, cL]
      have h1 : 1 ≤ 2 ^ r₁ := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ r₁ ≤ 2 ^ (r₁ + r₂) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right r₁ r₂)
      omega
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  have hZ_le : ∀ i : I, Fintype.card (Z i) ≤ R := fun i => by
    rw [hZ_card i]
    have hcard : Nat.card (i.1[2]) ≤ Nat.card (P[2]) := by
      refine Nat.card_le_card_of_injective (fun x : i.1[2] => (⟨x.1.1,
        (AddSubgroup.torsionBy.nsmul_iff (n := 2)).mpr (by
          have hx := congrArg Subtype.val ((AddSubgroup.torsionBy.nsmul_iff (n := 2)).mp x.2)
          simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using hx)⟩ : P[2]))
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : P[2] => (z : P)) h)))
    exact hcard.trans hc.le
  let InBad := InBadChoice χ
  let Good := GoodChoice χ
  let ι := Σ (i : I) (s : Z i), Good i s
  let S_seed (x : ι) : Set G := seed (χ x.1) x.2.1.2.1 x.2.2.1
  have h_isDSF : ∀ x : ι, IsDistinctSumFreeSet (S_seed x) := fun x =>
    seed_isDistinctSumFree (χ x.1) x.2.1.2.2 x.2.1.2.1 x.2.2.1
  have h_incomp : ∀ x y : ι, x ≠ y → ¬ IsDistinctSumFreeSet (S_seed x ∪ S_seed y) :=
    seed_incompat_pair χ onto hχinj (show 1 ≤ R from Nat.one_le_pow _ _ (by decide))
      hzero_nat hCeN
  let instZ (i : I) : Fintype (Z i) :=
    Subtype.fintype (fun s : G => s + s = 0 ∧ χ i s = 0)
  let instGood (i : I) (s : Z i) : Fintype (Good i s) :=
    Subtype.fintype (fun c : BlockChoice (χ i) s.2.1 => ¬ InBad i s c)
  let instι : Fintype ι :=
    @Sigma.instFintype I (fun i => Σ s : Z i, Good i s)
      (fun i => @Sigma.instFintype (Z i) (Good i) (instGood i) (instZ i)) enumI
  have hmax_ge : Fintype.card ι ≤ maxDistinctSumFreeCount G :=
    card_le_maxDistinctSumFreeCount S_seed h_isDSF h_incomp
  have hBad_pair : ∀ (i : I) (s : Z i),
      (((univ : Finset (BlockChoice (χ i) s.2.1)).filter fun c => InBad i s c).card : ℝ) ≤
        (R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
          (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) :=
    fun i s => by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact bad_choice_card_le χ onto hχinj hI_card hzero_nat hn_ge_32 i s
  let U : ℝ := (2 : ℝ) ^ ((n : ℝ) / 4)
  let V : ℝ := (2 : ℝ) ^ ((n : ℝ) / 4 - (R : ℝ) / 4)
  have hChoice_sum : ∀ i : I, ∑ s : Z i, (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) =
      ((Nat.card (i.1[2]) : ℝ) - 1) * U +
        if Nat.card (i.1[2]) = 2 ^ r then U else V := by
    intro i
    let s₀ : Z i := ⟨0, add_zero _, map_zero _⟩
    have hs₀_split : ∑ s : Z i, (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) =
        (∑ s ∈ (univ : Finset (Z i)).erase s₀,
          (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ)) +
        (Fintype.card (BlockChoice (χ i) s₀.2.1) : ℝ) :=
      (Finset.sum_erase_add _ _ (mem_univ s₀)).symm
    have hnz : ∀ s ∈ (univ : Finset (Z i)).erase s₀,
        (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) = U := fun s hs => by
      have hs0 : s.1 ≠ 0 := fun h => (mem_erase.mp hs).1 (Subtype.ext h)
      exact card_blockChoice_ne_zero (χ i) (onto i) s.2.2 s.2.1 hs0
    have hterm1 : ∑ s ∈ (univ : Finset (Z i)).erase s₀,
        (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) =
        ((Nat.card (i.1[2]) : ℝ) - 1) * U := by
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
        (mem_univ s₀), Finset.card_univ, hZ_card i]
      have hpos : 1 ≤ Nat.card (i.1[2]) := Nat.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hterm2 : (Fintype.card (BlockChoice (χ i) s₀.2.1) : ℝ) =
        if Nat.card (i.1[2]) = 2 ^ r then U else V := by
      have h0 := card_blockChoice_zero (χ i) (onto i)
      dsimp only at h0
      have hk_card :
          (univ.filter fun x : G => x + x = 0 ∧ χ i x = 0).card = Nat.card (i.1[2]) := by
        convert parity_kernel_card hK i.1 (χ i) (mem i)
      have hodd : Nat.card {x : G // x + x = 0 ∧ χ i x = 1} +
          Nat.card (i.1[2]) = R := by
        have hsum_filt : (univ.filter fun x : G => x + x = 0 ∧ χ i x = 1).card +
            Nat.card (i.1[2]) = R := by
          rw [← hk_card, ← hzero, ← card_union_of_disjoint]
          · congr 1; ext x
            simp only [mem_union, mem_filter, mem_univ, true_and]
            rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (χ i x) with h | h <;> tauto
          · refine disjoint_left.mpr fun x h1 h0' => ?_
            exact one_ne_zero (((mem_filter.mp h1).2.2).symm.trans (mem_filter.mp h0').2.2)
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
      let hi := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r}
      let lo := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r - 1}
      let k := (∑ j, α j) + r₂
      have hPcard : Nat.card P = 2 ^ k := by
        dsimp only [P, k]
        rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
        simp only [Nat.card_zmod, prod_pow_eq_pow_sum]
      have hP : ∃ m : ℕ, ∀ x : P, (2 ^ m : ℕ) • x = 0 :=
        ⟨k, fun x => hPcard ▸ card_nsmul_eq_zero' (x := x)⟩
      have ht : 2 ^ AddGroup.rank i.1 = Nat.card (i.1[2]) :=
        pow_rank_eq_card_twoTorsion i.1
          ⟨k, fun x => Subtype.ext (hPcard ▸ card_nsmul_eq_zero' (x := x.val))⟩
      obtain ⟨hy, hno⟩ := index_two_rank_of_twoTorsion hP hr hc i.1 i.2
      have hn_eq : (Fintype.card (P × K) : ℝ) = (n : ℝ) :=
        congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))
      by_cases hP2 : P[2] ≤ i.1
      · have heq : Nat.card (i.1[2]) = 2 ^ r := by rw [← ht, hy hP2]
        simp only [heq, ↓reduceIte]
        have hodd0 : Nat.card {x : G // x + x = 0 ∧ χ i x = 1} = 0 := by omega
        change (Fintype.card (BlockChoice (χ i) (add_zero (0 : G))) : ℝ) = U
        rw [h0, hn_eq, hodd0]
        simp [U]
      · have heq : Nat.card (i.1[2]) = 2 ^ (r - 1) := by rw [← ht, hno hP2]
        have hne : Nat.card (i.1[2]) ≠ 2 ^ r := by
          rw [heq]; intro h
          exact absurd (Nat.pow_right_injective (by decide : 1 < 2) h) (by omega)
        simp only [hne, ↓reduceIte]
        have h2r : R = 2 * 2 ^ (r - 1) := by
          dsimp only [R]; rw [← pow_succ', Nat.sub_add_cancel hr]
        have hoddR : (Nat.card {x : G // x + x = 0 ∧ χ i x = 1} : ℝ) = (R : ℝ) / 2 := by
          have hmul : 2 * Nat.card {x : G // x + x = 0 ∧ χ i x = 1} = R := by omega
          have hmulR :
              (2 : ℝ) * (Nat.card {x : G // x + x = 0 ∧ χ i x = 1} : ℝ) = (R : ℝ) := by
            exact_mod_cast hmul
          linarith
        change (Fintype.card (BlockChoice (χ i) (add_zero (0 : G))) : ℝ) = V
        rw [h0, hn_eq, hoddR]
        simp only [V]
        congr 1; ring
    rw [hs₀_split, hterm1, hterm2]
  have hGood_sum : ∑ i : I, ∑ s : Z i, (Fintype.card (Good i s) : ℝ) ≥
      ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + r₁ - 1) - 2 ^ (r + 1) + 2 ^ r₁) * U +
        ((2 : ℝ) ^ r - 2 ^ r₁ - η) * V := by
    have hsplit_good : ∀ (i : I) (s : Z i), (Fintype.card (Good i s) : ℝ) =
        (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) -
          (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
            fun c => InBad i s c).card : ℝ) := by
      intro i s
      have hc1 : Fintype.card (Good i s) =
          ((univ : Finset (BlockChoice (χ i) s.2.1)).filter
            fun c => ¬ InBad i s c).card :=
        Fintype.card_subtype _
      have hc2 :
          ((univ : Finset (BlockChoice (χ i) s.2.1)).filter
            fun c => ¬ InBad i s c).card +
          ((univ : Finset (BlockChoice (χ i) s.2.1)).filter
            fun c => InBad i s c).card =
          Fintype.card (BlockChoice (χ i) s.2.1) := by
        rw [add_comm, Finset.card_filter_add_card_filter_not (fun c => InBad i s c),
          Finset.card_univ]
      have hc2R :
          (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
              fun c => ¬ InBad i s c).card : ℝ) +
            (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
              fun c => InBad i s c).card : ℝ) =
            (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) := by
        exact_mod_cast hc2
      rw [hc1]
      linarith
    have hsum_main := sum_index_two_weights r₁ r₂ hr α hα U V
    have hErr1 := hN₁ n R hn1 hCeN
    have hCeN2 : 4000000 * R ≤ n :=
      (Nat.mul_le_mul_right R (by norm_num : 4000000 ≤ 4 * 10 ^ 18)).trans hCeN
    have hErr2 := hN₂ n (R : ℝ) hn2 (by exact_mod_cast hCeN2)
    have hErr_tot : ∑ i : I, ∑ s : Z i,
        (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
          fun c => InBad i s c).card : ℝ) ≤ η * V := by
      calc _ ≤ ∑ i : I, ∑ _s : Z i,
            ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
              (n : ℝ) *
                (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => hBad_pair i s
        _ ≤ (R : ℝ) ^ 2 * ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
              (n : ℝ) *
                (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) := by
            have hinner : ∀ i : I, ∑ _s : Z i,
                ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
                  (n : ℝ) *
                    (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) =
                (Fintype.card (Z i) : ℝ) *
                  ((R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
                    (n : ℝ) *
                      (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16))) :=
              fun i => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.sum_mul]
            have hsum_card : (∑ i : I, (Fintype.card (Z i) : ℝ)) ≤ (R : ℝ) ^ 2 := by
              calc ∑ i : I, (Fintype.card (Z i) : ℝ) ≤ ∑ _i : I, (R : ℝ) :=
                    Finset.sum_le_sum fun i _ => by exact_mod_cast hZ_le i
                _ = (Fintype.card I : ℝ) * (R : ℝ) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                _ ≤ (R : ℝ) * (R : ℝ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card) (Nat.cast_nonneg _)
                _ = (R : ℝ) ^ 2 := by ring
            have hnn : 0 ≤ (R : ℝ) * (1 + (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 8) +
                (n : ℝ) *
                  (2 : ℝ) ^ ((n : ℝ) / 4 - ((n : ℝ) - 160 * (R : ℝ)) / (144 * 16)) := by
              positivity
            exact mul_le_mul_of_nonneg_right hsum_card hnn
        _ ≤ (2 : ℝ) ^ ((1 / 4 - 1 / 400000 : ℝ) * (n : ℝ)) := hErr1
        _ ≤ η * V := hErr2
    have hsum_good_eq : ∑ i : I, ∑ s : Z i, (Fintype.card (Good i s) : ℝ) =
        (∑ i : I, (((Nat.card (i.1[2]) : ℝ) - 1) * U +
          if Nat.card (i.1[2]) = 2 ^ r then U else V)) -
        ∑ i : I, ∑ s : Z i,
          (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
            fun c => InBad i s c).card : ℝ) := by
      calc ∑ i : I, ∑ s : Z i, (Fintype.card (Good i s) : ℝ)
          = ∑ i : I, ∑ s : Z i, ((Fintype.card (BlockChoice (χ i) s.2.1) : ℝ) -
              (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
                fun c => InBad i s c).card : ℝ)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => hsplit_good i s
        _ = ∑ i : I, ((∑ s : Z i, (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ)) -
              ∑ s : Z i, (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
                fun c => InBad i s c).card : ℝ)) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
        _ = (∑ i : I, ∑ s : Z i, (Fintype.card (BlockChoice (χ i) s.2.1) : ℝ)) -
              ∑ i : I, ∑ s : Z i,
                (((univ : Finset (BlockChoice (χ i) s.2.1)).filter
                  fun c => InBad i s c).card : ℝ) := by
            rw [Finset.sum_sub_distrib]
        _ = _ := by
            congr 1
            exact Finset.sum_congr rfl fun i _ => hChoice_sum i
    have hsum_main' :
        (∑ i : I, (((Nat.card (i.1[2]) : ℝ) - 1) * U +
          if Nat.card (i.1[2]) = 2 ^ r then U else V)) =
        ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + r₁ - 1) - 2 ^ (r + 1) + 2 ^ r₁) * U +
          ((2 : ℝ) ^ r - 2 ^ r₁) * V :=
      hsum_main
    rw [hsum_good_eq, hsum_main']
    linarith [hErr_tot]
  have hι_card :
      (Fintype.card ι : ℝ) = ∑ i : I, ∑ s : Z i, (Fintype.card (Good i s) : ℝ) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sigma, Nat.cast_sum]
  have exp_eq : (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2) = (R : ℝ) / 4 := by
    rw [Real.rpow_sub (by norm_num), ← Nat.cast_add, Real.rpow_natCast]
    norm_num [R, r]
  change _ ≤ (maxDistinctSumFreeCount (A × B × K) : ℝ)
  rw [hcnt, hncard]
  have hmaxR : (Fintype.card ι : ℝ) ≤ (maxDistinctSumFreeCount G : ℝ) :=
    by exact_mod_cast hmax_ge
  change _ ≤ (maxDistinctSumFreeCount G : ℝ)
  rw [hι_card] at hmaxR
  have hV_eq : (2 : ℝ) ^ ((n : ℝ) / 4 - (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2)) = V := by
    rw [exp_eq]
  change _ * (2 : ℝ) ^ ((n : ℝ) / 4) + _ *
      (2 : ℝ) ^ ((n : ℝ) / 4 - (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2)) ≤ _
  rw [hV_eq]
  exact hGood_sum.trans hmaxR

end Main

/-- **Sharp lower bound on maximal distinct sum-free sets.** Write $f^*_{\max}(G)$ for the number
of maximal distinct sum-free subsets of an abelian group $G$. There is a natural number $C$ such
that for every real $\eta > 0$ there is $n_0$ with the following property. Let $r_1, r_2 \ge 0$
with $r = r_1 + r_2 \ge 1$, let $\alpha_1, \dots, \alpha_{r_1} \ge 2$, let $K$ be a finite
abelian group of odd order, and let
$G = \mathbb{Z}_{2^{\alpha_1}} \oplus \dots \oplus \mathbb{Z}_{2^{\alpha_{r_1}}} \oplus
\mathbb{Z}_2^{r_2} \oplus K$ have order $n$. If $n \ge n_0$ and $n / 2^r \ge C$, then
$$(2^{2r-1} + 2^{r+r_1-1} - 2^{r+1} + 2^{r_1})\, 2^{n/4} +
(2^r - 2^{r_1} - \eta)\, 2^{n/4 - 2^{r-2}} \le f^*_{\max}(G).$$

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 6 (`integers-2026-A97-thm-6`). -/
public theorem le_maxDistinctSumFreeCount_sharp :
    ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
      ∀ (r₁ r₂ : ℕ) (α : Fin r₁ → ℕ) (K : Type)
      [AddCommGroup K] [Fintype K], 1 ≤ r₁ + r₂ → (∀ i, 2 ≤ α i) →
      Odd (Fintype.card K) → n₀ ≤
        Fintype.card (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) →
      (C : ℝ) ≤ (Fintype.card
        (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) /
          2 ^ (r₁ + r₂) →
      ((2 : ℝ) ^ (2 * (r₁ + r₂) - 1) + 2 ^ (r₁ + r₂ + r₁ - 1) -
          2 ^ (r₁ + r₂ + 1) + 2 ^ r₁) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) ×
                (Fin r₂ → ZMod 2) × K) : ℝ) / 4) +
          ((2 : ℝ) ^ (r₁ + r₂) - 2 ^ r₁ - η) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) ×
                (Fin r₂ → ZMod 2) × K) : ℝ) / 4 -
                (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2)) ≤
        (maxDistinctSumFreeCount
          (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) :=
  ⟨4 * 10 ^ 18, fun _ hη => main_lower_bound hη⟩

end MetaMathlibExt
