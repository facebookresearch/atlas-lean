/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Offsets and strict diagonal dominance for permutation sums

An option is a nonzero off-diagonal entry before adding row offsets. For a finite index
type and a finite family of columns with the padding and nonnegativity assumptions of
`select_columns`, infeasibility gives a choice whose diagonal sum strictly exceeds that of
each nonidentity permutation selecting only nonzero entries.
-/

open Finset Equiv

namespace RowInitial

variable {ι G : Type*} [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G]

private def level (l : ℕ) (a b : ℕ → G) (k : ℕ) : G :=
  (∑ j ∈ range k, a j) + ∑ j ∈ Ico k l, b j

omit [LinearOrder G] [IsOrderedCancelAddMonoid G] in
private lemma level_step {l k : ℕ} (hk : k < l) (a b : ℕ → G) :
    a k + level l a b k = b k + level l a b (k + 1) := by
  unfold level
  rw [← sum_Ico_consecutive b (Nat.le_succ k) hk, sum_range_succ]
  simp only [Nat.Ico_succ_singleton, sum_singleton]
  ac_rfl

private lemma cycle_start [Fintype ι] (σ : Perm ι) (hσ : σ ≠ 1) (a b : ι → G)
    (hfix : ∀ i, σ i = i → a i = b i) (hs : ∑ i, a i ≤ ∑ i, b i) :
    ∃ i, σ i ≠ i ∧ ∑ k ∈ range (orderOf σ), a ((σ ^ k) i) ≤
      ∑ k ∈ range (orderOf σ), b ((σ ^ k) i) := by
  by_contra! h
  have hlt : ∑ i, ∑ k ∈ range (orderOf σ), b ((σ ^ k) i) <
      ∑ i, ∑ k ∈ range (orderOf σ), a ((σ ^ k) i) := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : σ i = i
      · have hp (k : ℕ) : (σ ^ k) i = i := by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hi]
        simp only [hp, hfix i hi, le_refl]
      · exact (h i hi).le
    · obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ)
      exact ⟨i, mem_univ _, h i hi⟩
  rw [sum_comm, sum_comm (s := univ)] at hlt
  exact hlt.not_ge (sum_le_sum fun k _ => by simpa only [Equiv.sum_comp] using hs)

/-- Let `ι` be finite and let weights lie in a linearly ordered cancellative additive
commutative monoid. Suppose no nonempty `s` admits offsets `u` such that for each `i ∈ s`
some `j ∈ s` satisfies `j ≠ i`, `p i j ≠ 0`, and `p i i + u i ≤ p i j + u j`.
Then every nonidentity permutation selecting only nonzero entries has strictly smaller
weight sum than the diagonal. -/
public theorem perm_sum_lt [Fintype ι] (p : ι → ι → G)
    (h : ∀ (s : Set ι), s.Nonempty → ∀ u : ι → G,
      ¬∀ i ∈ s, ∃ j ∈ s, j ≠ i ∧ p i j ≠ 0 ∧ p i i + u i ≤ p i j + u j)
    (σ : Perm ι) (hσ : σ ≠ 1) (hn : ∀ i, p i (σ i) ≠ 0) :
    ∑ i, p i (σ i) < ∑ i, p i i := by
  classical
  by_contra! hs
  obtain ⟨x, hx, hsum⟩ := cycle_start σ hσ (fun i => p i i) (fun i => p i (σ i))
    (fun i hi => by rw [hi]) hs
  let l := orderOf σ
  let r (k : ℕ) := (σ ^ k) x
  let a (k : ℕ) := p (r k) (r k)
  let b (k : ℕ) := p (r k) (σ (r k))
  let v := level l a b
  have hw : v l ≤ v 0 := by
    simpa [v, level, a, b, r, l, Nat.Ico_zero_eq_range] using hsum
  have hr (k : ℕ) : r (k + 1) = σ (r k) := by simp [r, pow_succ']
  have hm (k : ℕ) : σ (r k) ≠ r k := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [hr]; exact σ.injective.ne ih
  let s : Set ι := {i | ∃ k < l, r k = i}
  have hmax (i) (hi : i ∈ s) : ∃ k < l, r k = i ∧ ∀ j < l, r j = i → v j ≤ v k := by
    obtain ⟨j, hj, hji⟩ := hi
    obtain ⟨k, hk, hle⟩ := exists_max_image ((range l).filter fun z => r z = i) v
      ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hji⟩⟩
    simp only [mem_filter, mem_range] at hk
    exact ⟨k, hk.1, hk.2, fun t ht hti => hle t (mem_filter.mpr ⟨mem_range.mpr ht, hti⟩)⟩
  choose! k hk he hle using hmax
  have hl : 0 < l := orderOf_pos σ
  let u (i) := v (k i)
  have hub (t : ℕ) (ht : t ≤ l) : r t ∈ s ∧ v t ≤ u (r t) := by
    have aux (j : ℕ) (hj : j < l) : r j ∈ s ∧ v j ≤ u (r j) := by
      have hj' : r j ∈ s := ⟨j, hj, rfl⟩
      exact ⟨hj', hle _ hj' _ hj rfl⟩
    rcases ht.eq_or_lt with rfl | ht
    · have heq : r l = r 0 := by simp [r, l, pow_orderOf_eq_one]
      rw [heq]
      exact ⟨(aux 0 hl).1, hw.trans (aux 0 hl).2⟩
    · exact aux _ ht
  apply h s ⟨r 0, (hub 0 hl.le).1⟩ u
  intro i hi
  obtain ⟨hj, hu⟩ := hub (k i + 1) (hk i hi)
  rw [hr, he i hi] at hj hu
  refine ⟨σ i, hj, he i hi ▸ hm (k i), hn i, ?_⟩
  have step : p (r (k i)) (r (k i)) + v (k i) =
      p (r (k i)) (σ (r (k i))) + v (k i + 1) := level_step (hk i hi) a b
  rw [he i hi] at step
  exact step.le.trans (add_le_add le_rfl hu)


private def met (c : ι × (ι → G)) (u : ι → G) : Prop :=
  ∃ j, j ≠ c.1 ∧ c.2 j ≠ 0 ∧ c.2 c.1 + u c.1 ≤ c.2 j + u j

private lemma extend_met {c : ι × (ι → G)} {u v : ι → G} {t : G} (h : met c u)
    (hle : ∀ i, u i + t ≤ v i) (he : v c.1 = u c.1 + t) : met c v := by
  obtain ⟨j, hj, hn, hu⟩ := h
  refine ⟨j, hj, hn, ?_⟩
  rw [he, ← add_assoc]
  exact (add_le_add hu (le_refl t)).trans (by rw [add_assoc]; exact add_le_add le_rfl (hle _))

private lemma unique_left {C : Finset (ι × (ι → G))}
    (bad : ¬∃ u, ∀ c ∈ C, met c u)
    (good : ∀ c ∈ C, ∃ u, ∀ d ∈ C, d ≠ c → met d u)
    {c d} (hc : c ∈ C) (hd : d ∈ C) (he : c.1 = d.1) : c = d := by
  by_contra h
  obtain ⟨u, hu⟩ := good c hc
  obtain ⟨v, hv⟩ := good d hd
  let w (i) := max (u i + v c.1) (v i + u c.1)
  have hw : w c.1 = v c.1 + u c.1 := by simp [w, add_comm]
  apply bad
  refine ⟨w, fun e hen => ?_⟩
  by_cases hec : e = c
  · subst e
    exact extend_met (hv c hc h) (fun _ => le_max_right _ _) hw
  by_cases hed : e = d
  · subst e
    exact extend_met (hu d hd hec) (fun _ => le_max_left _ _) (by rw [← he, hw, add_comm])
  rcases le_total (u e.1 + v c.1) (v e.1 + u c.1) with hle | hle
  · exact extend_met (hv e hen hed) (fun _ => le_max_right _ _) (max_eq_right hle)
  · exact extend_met (hu e hen hec) (fun _ => le_max_left _ _) (max_eq_left hle)

private lemma obstructed [Finite ι] (hn : ∀ x : G, 0 ≤ x) {C : Finset (ι × (ι → G))}
    (bad : ¬∃ u, ∀ c ∈ C, met c u)
    (good : ∀ c ∈ C, ∃ u, ∀ d ∈ C, d ≠ c → met d u)
    (s : Set ι) (u : ι → G) (hs : ∃ c ∈ C, c.1 ∈ s)
    (h : ∀ c ∈ C, c.1 ∈ s → ∃ j ∈ s, j ≠ c.1 ∧ c.2 j ≠ 0 ∧
      c.2 c.1 + u c.1 ≤ c.2 j + u j) : False := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨c, hc, hcs⟩ := hs
  obtain ⟨v, hv⟩ := good c hc
  let t := ∑ i, v i
  let w (i) := if i ∈ s then u i + t else v i
  have hle (i) : v i ≤ w i := by
    dsimp only [w]
    split
    · have ht : v i ≤ t := single_le_sum (fun _ _ => hn _) (mem_univ i)
      exact ht.trans (le_add_of_nonneg_left (hn _))
    · exact le_rfl
  apply bad
  refine ⟨w, fun d hd => ?_⟩
  by_cases ds : d.1 ∈ s
  · obtain ⟨j, hj, hne, hnz, hu⟩ := h d hd ds
    refine ⟨j, hne, hnz, ?_⟩
    simp only [w, ite_eq_left ds, ite_eq_left hj, ← add_assoc]
    exact add_le_add hu le_rfl
  · obtain ⟨j, hj, hnz, hu⟩ := hv d hd (by rintro rfl; contradiction)
    refine ⟨j, hj, hnz, ?_⟩
    rw [show w d.1 = v d.1 from ite_eq_right ds]
    exact hu.trans (add_le_add le_rfl (hle j))

/-- Let `ι` be finite and `G` a linearly ordered cancellative additive commutative monoid
in which every element is nonnegative. Let `C` be a finite set of allowed columns `(i, p)`.
For each `i ≠ r`, assume an allowed column at `i` has no nonzero off-diagonal entry except
possibly at `r`. Suppose there are no offsets `u` such that for every `(i, p) ∈ C` some
`j ≠ i` satisfies `p j ≠ 0` and `p i + u i ≤ p j + u j`. Then `ι` is nonempty and one can
choose an allowed column at each index so that the diagonal sum strictly exceeds the sum
for any nonidentity permutation selecting only nonzero entries. -/
public theorem select_columns [Fintype ι] (hn : ∀ x : G, 0 ≤ x)
    (C : Set (ι × (ι → G))) (hc : C.Finite)
    (pad : ∀ i r : ι, i ≠ r → ∃ p, (i, p) ∈ C ∧ ∀ j, j ≠ i → p j ≠ 0 → j = r)
    (fail : ¬∃ u : ι → G, ∀ c ∈ C, ∃ j, j ≠ c.1 ∧ c.2 j ≠ 0 ∧
      c.2 c.1 + u c.1 ≤ c.2 j + u j) :
    Nonempty ι ∧ ∃ p : ι → ι → G, (∀ i, (i, p i) ∈ C) ∧
      ∀ σ : Perm ι, σ ≠ 1 → (∀ i, p i (σ i) ≠ 0) → ∑ i, p i (σ i) < ∑ i, p i i := by
  classical
  let F := hc.toFinset.powerset.filter fun D => ¬∃ u, ∀ c ∈ D, met c u
  have hf : F.Nonempty := by
    refine ⟨hc.toFinset, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ?_⟩⟩
    simpa only [Set.Finite.mem_toFinset, met] using fail
  obtain ⟨D, hd, hmin⟩ := exists_min_image F card hf
  obtain ⟨hsub, bad⟩ := mem_filter.mp hd
  have sub (c) (h : c ∈ D) : c ∈ C := hc.mem_toFinset.mp (mem_powerset.mp hsub h)
  have good (c) (h : c ∈ D) : ∃ u, ∀ d ∈ D, d ≠ c → met d u := by
    have hsol : ∃ u, ∀ d ∈ D.erase c, met d u := by
      by_contra he
      exact (card_erase_lt_of_mem h).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hsub)), he⟩))
    obtain ⟨u, hu⟩ := hsol
    exact ⟨u, fun d hd' hne => hu d (mem_erase.mpr ⟨hne, hd'⟩)⟩
  obtain ⟨c, hc'⟩ : D.Nonempty := by
    by_contra h
    exact bad ⟨0, fun d hd' => (h ⟨d, hd'⟩).elim⟩
  have pick (i : ι) : ∃ p, (i, p) ∈ C ∧ (∀ d ∈ D, d.1 = i → d.2 = p) ∧
      ((¬∃ d ∈ D, d.1 = i) → ∀ j, j ≠ i → p j ≠ 0 → j = c.1) := by
    by_cases hi : ∃ d ∈ D, d.1 = i
    · obtain ⟨d, hd', rfl⟩ := hi
      exact ⟨d.2, sub d hd', fun e he h => congrArg Prod.snd (unique_left bad good he hd' h),
        fun h => (h ⟨d, hd', rfl⟩).elim⟩
    · obtain ⟨p, hp, h⟩ := pad i c.1 (fun he => hi ⟨c, hc', he.symm⟩)
      exact ⟨p, hp, fun d hd' he => (hi ⟨d, hd', he⟩).elim, fun _ => h⟩
  choose p hp he hpad using pick
  refine ⟨⟨c.1⟩, p, hp, fun σ hσ hne => perm_sum_lt p ?_ σ hσ hne⟩
  rintro s ⟨i, hi⟩ u hu
  have hs : ∃ d ∈ D, d.1 ∈ s := by
    by_cases h : ∃ d ∈ D, d.1 = i
    · obtain ⟨d, hd', rfl⟩ := h
      exact ⟨d, hd', hi⟩
    · obtain ⟨j, hj, hji, hjn, _⟩ := hu i hi
      exact ⟨c, hc', hpad i h j hji hjn ▸ hj⟩
  apply obstructed hn bad good s u hs
  intro d hd' hds
  rw [he _ d hd' rfl]
  exact hu d.1 hds
end RowInitial
