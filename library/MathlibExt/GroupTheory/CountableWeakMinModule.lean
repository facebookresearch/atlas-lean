/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Countable
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel

/-!
# Countability from a weak minimal condition on submodules

Over a countable commutative ring, `Submodule.countable_of_weakMin` rules out an uncountable
module in which every descending chain of submodules has a step of finite additive index.
The proof constructs a sequence in a minimal uncountable submodule and splits it into blocks.
-/

open Set

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A descending step witnessed by representatives of infinitely many distinct cosets. -/
private def InfiniteStep (L N : Submodule R M) : Prop :=
  L ≤ N ∧ ∃ x : ℕ → M, (∀ i, x i ∈ N) ∧ ∀ i j, i ≠ j → x i - x j ∉ L

private theorem InfiniteStep.index_eq_zero {L N : Submodule R M} (h : InfiniteStep L N) :
    L.toAddSubgroup.relIndex N.toAddSubgroup = 0 := by
  obtain ⟨_, x, hx, hsep⟩ := h
  let f (i : ℕ) : N.toAddSubgroup := ⟨x i, hx i⟩
  apply AddSubgroup.index_eq_zero_iff_infinite.mpr
  refine Infinite.of_injective (fun i => QuotientAddGroup.mk (f i)) ?_
  intro i j e
  exact by_contra fun hij => hsep i j hij (QuotientAddGroup.eq_iff_sub_mem.mp e)

variable {N : Submodule R M}

/-- On a minimal uncountable submodule, a map with uncountable image has countable fibers. -/
private theorem countable_fiber_of_minimal
    (hmin : ∀ L, InfiniteStep L N → (L : Set M).Countable)
    (f : M →ₗ[R] M) (hf : ¬ (f '' (N : Set M)).Countable) (y : M) :
    {x | x ∈ N ∧ f x = y}.Countable := by
  have hInf : (f '' (N : Set M)).Infinite := fun h => hf h.countable
  let e := hInf.natEmbedding _
  choose x hx he using fun i => (e i).property
  have hk : ((N ⊓ LinearMap.ker f : Submodule R M) : Set M).Countable := by
    refine hmin _ ⟨inf_le_left, x, hx, fun i j hij h => hij (e.injective (Subtype.ext ?_))⟩
    exact (he i).symm.trans ((LinearMap.sub_mem_ker_iff.mp h.2).trans (he j))
  rcases ({x | x ∈ N ∧ f x = y} : Set M).eq_empty_or_nonempty with h | ⟨z, hz, hzy⟩
  · rw [h]; exact countable_empty
  refine (hk.image (· + z)).mono ?_
  rintro w ⟨hw, hwy⟩
  exact ⟨w - z, ⟨N.sub_mem hw hz, LinearMap.sub_mem_ker_iff.mpr (hwy.trans hzy.symm)⟩,
    sub_add_cancel _ _⟩

variable [Countable R]

/-- Avoid the preimages of the earlier span under all scalars with uncountable image.
The remaining scalars take their values in a single countable submodule `F`. -/
private theorem exists_fresh_of_minimal (hN : ¬ (N : Set M).Countable)
    (hmin : ∀ L, InfiniteStep L N → (L : Set M).Countable) :
    ∃ F : Submodule R M, ∀ s : Set M, s.Countable → ∃ x : M,
      x ∉ F ⊔ span R s ∧ ∀ a : R, a • x ∈ F ⊔ span R s → a • x ∈ F := by
  let small : Set R := {a | ((fun x : M => a • x) '' (N : Set M)).Countable}
  let S := ⋃ a ∈ small, (fun x : M => a • x) '' (N : Set M)
  have hS : S.Countable := small.to_countable.biUnion fun _ ha => ha
  refine ⟨span R S, fun s hs => ?_⟩
  let B := span R S ⊔ span R s
  have hB : (B : Set M).Countable := by
    have := (hS.union hs).to_subtype
    rw [show B = span R (S ∪ s) from (span_union _ _).symm, ← Subtype.range_coe (s := S ∪ s)]
    exact Set.countable_coe_iff.mp (inferInstanceAs
      (Countable (span R (range (Subtype.val : (S ∪ s : Set M) → M)))))
  let bad := ⋃ a ∈ smallᶜ, ⋃ y ∈ (B : Set M), {x | x ∈ N ∧ a • x = y}
  have hbad : bad.Countable := smallᶜ.to_countable.biUnion fun a ha =>
    hB.biUnion fun y _ => countable_fiber_of_minimal hmin (LinearMap.lsmul R M a) ha y
  obtain ⟨x, hx, hxb⟩ := not_subset.mp (fun h => hN (hbad.mono h))
  have mem_small (a : R) (h : a • x ∈ B) : a ∈ small := by
    by_contra ha
    exact hxb (mem_biUnion ha (mem_biUnion h ⟨hx, rfl⟩))
  refine ⟨x, fun h => hN ?_, fun a h => subset_span (mem_biUnion (mem_small a h) ⟨x, hx, rfl⟩)⟩
  have h1 : ((fun z : M => (1 : R) • z) '' (N : Set M)).Countable :=
    mem_small 1 (by simpa using h)
  simpa using h1

omit [Countable R] in
/-- Remove the largest index in a putative expression for `x i`. A multiple of that
last vector in the earlier span can be absorbed into `F`, even over a ring with zero divisors. -/
private theorem notMem_other_finset (F : Submodule R M) (x : ℕ → M)
    (fresh : ∀ i, x i ∉ F ⊔ span R (x '' Iio i))
    (avoid : ∀ j (a : R), a • x j ∈ F ⊔ span R (x '' Iio j) → a • x j ∈ F)
    (i : ℕ) (s : Finset ℕ) (his : i ∉ s) : x i ∉ F ⊔ span R (x '' (s : Set ℕ)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro h
    exact fresh i (sup_le_sup_left (span_mono (image_mono (by simp))) F h)
  | @insert j s hj ih =>
    rcases lt_or_gt_of_ne (show j ≠ i from fun h => his (by simp [h])) with hji | hij
    · intro h
      apply fresh i
      refine sup_le_sup_left (span_mono (image_mono ?_)) F h
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hji
      · exact lt_trans (hj _ hk) hji
    · intro h
      rw [Finset.coe_insert, image_insert_eq] at h
      obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.mp h
      obtain ⟨a, w, hw, rfl⟩ := mem_span_insert.mp hv
      have hw' : w ∈ span R (x '' Iio j) :=
        span_mono (image_mono (show (s : Set ℕ) ⊆ Iio j from fun k hk => hj k hk)) hw
      have hm : a • x j ∈ F := by
        apply avoid j a
        refine mem_sup.mpr ⟨-u, F.neg_mem hu, x i - w, ?_, ?_⟩
        · exact (span R (x '' Iio j)).sub_mem (subset_span ⟨i, hij, rfl⟩) hw'
        · rw [← huv]; abel
      apply ih (fun hi => his (Finset.mem_insert_of_mem hi))
      exact mem_sup.mpr ⟨u + a • x j, F.add_mem hu hm, w, hw, (add_assoc _ _ _).trans huv⟩

private theorem exists_separated_of_minimal (hN : ¬ (N : Set M).Countable)
    (hmin : ∀ L, InfiniteStep L N → (L : Set M).Countable) :
    ∃ x : ℕ → M, ∀ i, x i ∉ span R (x '' {j | j ≠ i}) := by
  obtain ⟨F, hF⟩ := exists_fresh_of_minimal hN hmin
  choose pick hpick using hF
  let step (n : ℕ) (p : ∀ i, i < n → M) :=
    pick (range fun i : Iio n => p i i.property) (countable_range _)
  let x := Nat.strongRec (motive := fun _ => M) step
  have hx (n : ℕ) : x n ∉ F ⊔ span R (x '' Iio n) ∧
      ∀ a : R, a • x n ∈ F ⊔ span R (x '' Iio n) → a • x n ∈ F := by
    have heq : x n = pick (range fun i : Iio n => x i) (countable_range _) :=
      Nat.strongRec_eq step n
    rw [image_eq_range, heq]
    exact hpick _ _
  refine ⟨x, fun i hi => ?_⟩
  obtain ⟨t, ht, hmem⟩ := mem_span_finite_of_mem_span hi
  obtain ⟨s, hs, hfin, he⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  obtain ⟨u, rfl⟩ := hfin.exists_finset_coe
  rw [← he] at hmem
  exact notMem_other_finset F x (fun j => (hx j).1) (fun j => (hx j).2) i u
    (fun h => hs h rfl) (mem_sup_right hmem)

omit [Countable R] in
/-- Split a separated sequence into infinite blocks and discard one block at each step. -/
private theorem exists_chain_of_separated (x : ℕ → M)
    (hx : ∀ i, x i ∉ span R (x '' {j | j ≠ i})) :
    ∃ U : ℕ → Submodule R M, ∀ n, InfiniteStep (U (n + 1)) (U n) := by
  let U (n : ℕ) := span R (x '' {i | n ≤ i.unpair.1})
  refine ⟨U, fun n => ⟨span_mono (image_mono ?_), fun j => x (n.pair j), ?_, ?_⟩⟩
  · exact fun _ hi => Nat.le_trans (Nat.le_succ n) hi
  · exact fun j => subset_span ⟨n.pair j, by simp, rfl⟩
  intro i j hij h
  apply hx (n.pair i)
  have hle : U (n + 1) ≤ span R (x '' {k | k ≠ n.pair i}) := by
    refine span_mono (image_mono ?_)
    rintro k hk rfl
    simp at hk
  have hj : x (n.pair j) ∈ span R (x '' {k | k ≠ n.pair i}) :=
    subset_span ⟨n.pair j, by simp [hij.symm], rfl⟩
  simpa using add_mem (hle h) hj

/-- **Countability under the weak minimal condition.** Over a countable commutative ring,
a module is countable if every descending sequence of submodules has some successive pair
of finite additive index. -/
public theorem countable_of_weakMin
    (h : ∀ U : ℕ → Submodule R M, (∀ n, U (n + 1) ≤ U n) →
      ∃ n, (U (n + 1)).toAddSubgroup.relIndex (U n).toAddSubgroup ≠ 0) : Countable M := by
  have wf : WellFounded (InfiniteStep (R := R) (M := M)) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨U, hU⟩ => ?_⟩
    obtain ⟨n, hn⟩ := h U (fun n => (hU n).1)
    exact hn (hU n).index_eq_zero
  by_contra hM
  obtain ⟨N, hN, hmin⟩ := wf.has_min {N : Submodule R M | ¬ (N : Set M).Countable}
    ⟨⊤, fun ht => hM (countable_univ_iff.mp ht)⟩
  obtain ⟨x, hx⟩ := exists_separated_of_minimal (N := N) hN
    (fun L hL => Classical.byContradiction fun hu => hmin L hu hL)
  obtain ⟨U, hU⟩ := exists_chain_of_separated x hx
  exact (wellFounded_iff_isEmpty_descending_chain.mp wf).elim ⟨U, hU⟩

end Submodule
