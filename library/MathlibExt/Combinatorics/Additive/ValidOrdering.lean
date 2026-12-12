/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset

/-!
# Valid orderings in prime residue fields

An ordering of a sufficiently small set of nonzero residues modulo a sufficiently large
prime can have pairwise distinct nonempty partial sums. The proof rectifies a remainder
in the integers and uses permutations of dissociated blocks for the rest.
-/

open scoped BigOperators

namespace ValidOrdering

private noncomputable def skipBudget (L : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 5 then n else 5 + L ^ 2 - 2 * L ^ 2 / (n - 3 : ℕ)

private lemma skipBudget_zero (L : ℝ) : skipBudget L 0 = 0 := by
  simp [skipBudget]

private lemma skipBudget_le (L : ℝ) (n : ℕ) : skipBudget L n ≤ 5 + L ^ 2 := by
  unfold skipBudget
  split_ifs with h
  · have hn : (n : ℝ) ≤ 5 := by exact_mod_cast h
    nlinarith [sq_nonneg L]
  · exact sub_le_self _ (by positivity)

private lemma skipBudget_formula (L : ℝ) {n : ℕ} (hn : 5 ≤ n) :
    skipBudget L n = 5 + L ^ 2 - 2 * L ^ 2 / (n - 3 : ℕ) := by
  by_cases h : n ≤ 5
  · have : n = 5 := by omega
    subst n
    simp [skipBudget]
  · simp [skipBudget, h]

private lemma skipBudget_step_small (L : ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 5) :
    skipBudget L n - skipBudget L (n - 1) = 1 := by
  have h : n - 1 ≤ 5 := by omega
  have hh : (n - 1 : ℕ) + 1 = n := by omega
  have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hh
  simp only [skipBudget, ite_eq_left hn', ite_eq_left h]
  linarith

private lemma skipBudget_step_large (L : ℝ) {n : ℕ} (hn : 6 ≤ n) :
    skipBudget L n - skipBudget L (n - 1) =
      2 * L ^ 2 / ((n - 4 : ℕ) * (n - 3 : ℕ) : ℝ) := by
  rw [skipBudget_formula L (by omega), skipBudget_formula L (by omega)]
  have hsub : n - 1 - 3 = n - 4 := by omega
  have hsucc : n - 3 = (n - 4) + 1 := by omega
  have hp : (0 : ℝ) < (n - 4 : ℕ) := by exact_mod_cast (show 0 < n - 4 by omega)
  rw [hsub, hsucc, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma skipBudget_step_nonneg (L : ℝ) {n : ℕ} (hn : 0 < n) :
    0 ≤ skipBudget L n - skipBudget L (n - 1) := by
  by_cases h : n ≤ 5
  · rw [skipBudget_step_small L hn h]
    positivity
  · rw [skipBudget_step_large L (by omega)]
    positivity

private lemma lower_count_sum {α : Type*} [LinearOrder α] (C : Finset α) :
    (∑ y ∈ C, ((C.filter fun x => x < y).card : ℝ)) =
      (C.card : ℝ) * ((C.card : ℝ) - 1) / 2 := by
  induction C using Finset.induction_on_max with
  | empty => simp
  | @insert a C hmax ih =>
    have ha : a ∉ C := fun h => (hmax a h).false
    have hfilter : (insert a C).filter (fun x => x < a) = C := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hmax x hx⟩
    have hf (y : α) (hy : y ∈ C) :
        (insert a C).filter (fun x => x < y) = C.filter (fun x => x < y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact (not_lt_of_gt (hmax y hy) hlt).elim
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    rw [Finset.sum_insert ha, hfilter]
    simp_rw [Finset.sum_congr rfl (fun y hy => congrArg (fun s : Finset α =>
      (s.card : ℝ)) (hf y hy))]
    rw [ih,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    ring

private lemma weighted_candidates_bound {α : Type*} [LinearOrder α]
    (C : Finset α) (w : α → ℝ) (L M t : ℝ)
    (hL : 0 ≤ L) (hC : C.Nonempty)
    (hw : ∀ y ∈ C, 0 ≤ w y ∧ t ≤ w y ∧ w y ≤ M)
    (hb : ∀ y ∈ C, (∑ x ∈ C.filter (fun x => x < y), w x) ≤ L * w y) :
    t * ((C.card : ℝ) - 1) * ((C.card : ℝ) - 2) ≤ 2 * L ^ 2 * M := by
  let z := C.max' hC
  have hz : z ∈ C := Finset.max'_mem C hC
  have hmax : ∀ x ∈ C, x ≤ z := fun x hx => Finset.le_max' C x hx
  have heq : C.filter (fun x => x < z) = C.erase z := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨hlt.ne, hx⟩
    · rintro ⟨hne, hx⟩
      exact ⟨hx, lt_of_le_of_ne (hmax x hx) hne⟩
  have hpoint (y : α) (hy : y ∈ C.erase z) :
      t * (((C.erase z).filter fun x => x < y).card : ℝ) ≤ L * w y := by
    calc
      _ = ∑ x ∈ (C.erase z).filter (fun x => x < y), t := by simp [mul_comm]
      _ ≤ ∑ x ∈ (C.erase z).filter (fun x => x < y), w x :=
        Finset.sum_le_sum fun x hx => (hw x (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp hx).1)).2.1
      _ ≤ ∑ x ∈ C.filter (fun x => x < y), w x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
        · intro x hx _
          exact (hw x (Finset.mem_filter.mp hx).1).1
      _ ≤ L * w y := hb y (Finset.mem_of_mem_erase hy)
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, lower_count_sum, ← Finset.mul_sum] at hsum
  have hend : (∑ x ∈ C.erase z, w x) ≤ L * M := by
    rw [← heq]
    exact (hb z hz).trans (mul_le_mul_of_nonneg_left (hw z hz).2.2 hL)
  have hcard : ((C.erase z).card : ℝ) = (C.card : ℝ) - 1 := by
    have := Finset.card_erase_add_one hz
    have hc : ((C.erase z).card : ℝ) + 1 = (C.card : ℝ) := by exact_mod_cast this
    linarith
  rw [hcard] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hend hL)
  nlinarith

private noncomputable def massBelow {α : Type*} [LinearOrder α]
    (S : Finset α) (w : α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ S.filter (fun y => y < x), w y

private lemma massBelow_mono {α : Type*} [LinearOrder α]
    (S : Finset α) (w : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    Monotone (massBelow S w) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, h.trans_le hab⟩
  · intro x hx _
    exact hw x (Finset.mem_filter.mp hx).1

private lemma massBelow_sub {α : Type*} [LinearOrder α]
    (S : Finset α) (w : α → ℝ) {a b : α} (hab : a ≤ b) :
    massBelow S w b - massBelow S w a =
      ∑ x ∈ S.filter (fun x => a ≤ x ∧ x < b), w x := by
  unfold massBelow
  have hsub : S.filter (fun x => x < a) ⊆ S.filter (fun x => x < b) := by
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, h.trans_le hab⟩
  have he : (S.filter (fun x => x < b)) \ (S.filter (fun x => x < a)) =
      S.filter (fun x => a ≤ x ∧ x < b) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, hxb⟩, hxa⟩
      exact ⟨hx, le_of_not_gt (fun h => hxa ⟨hx, h⟩), hxb⟩
    · rintro ⟨hx, hax, hxb⟩
      exact ⟨⟨hx, hxb⟩, fun h => (not_lt_of_ge hax) h.2⟩
  rw [← he]
  exact (Finset.sum_sdiff_eq_sub hsub).symm

private lemma massBelow_sum_candidates {α : Type*} [LinearOrder α]
    (S C : Finset α) (w : α → ℝ) (b y : α)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hCS : C ⊆ S)
    (hCb : ∀ x ∈ C, x < b) (hy : y ∈ C) :
    (∑ x ∈ C.filter (fun x => y < x), w x) ≤
      massBelow S w b - massBelow S w y := by
  rw [massBelow_sub S w (hCb y hy).le]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx, hyx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hCS hx, hyx.le, hCb x hx⟩
  · intro x hx _
    exact hw x (Finset.mem_filter.mp hx).1

private lemma choose_weighted_candidate {α : Type*} [LinearOrder α]
    (S C : Finset α) (w : α → ℝ) (b : α) (n : ℕ) (L M : ℝ)
    (hL : 0 < L) (hM : 0 ≤ M) (hn : 0 < n)
    (hC : C.Nonempty) (hCS : C ⊆ S) (hCb : ∀ x ∈ C, x < b)
    (hcard : n ≤ C.card + 2) (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ M) :
    ∃ y ∈ C, w y ≤ (massBelow S w b - massBelow S w y) / L +
      (skipBudget L n - skipBudget L (n - 1)) * M := by
  by_cases hs : ∃ y ∈ C, w y ≤ (massBelow S w b - massBelow S w y) / L
  · obtain ⟨y, hy, hs⟩ := hs
    exact ⟨y, hy, hs.trans (le_add_of_nonneg_right
      (mul_nonneg (skipBudget_step_nonneg L hn) hM))⟩
  have hnonskip (y : α) (hy : y ∈ C) :
      massBelow S w b - massBelow S w y ≤ L * w y := by
    have h : (massBelow S w b - massBelow S w y) / L < w y :=
      lt_of_not_ge (fun h => hs ⟨y, hy, h⟩)
    have := (div_lt_iff₀ hL).mp h
    nlinarith
  obtain ⟨y, hy, hmin⟩ := C.exists_min_image w hC
  refine ⟨y, hy, ?_⟩
  have hm : 0 ≤ (massBelow S w b - massBelow S w y) / L := by
    apply div_nonneg _ hL.le
    exact sub_nonneg.mpr (massBelow_mono S w (fun x hx => (hw x hx).1) (hCb y hy).le)
  by_cases hn5 : n ≤ 5
  · rw [skipBudget_step_small L hn hn5, one_mul]
    exact (hw y (hCS hy)).2.trans (le_add_of_nonneg_left hm)
  have hb : w y * ((C.card : ℝ) - 1) * ((C.card : ℝ) - 2) ≤ 2 * L ^ 2 * M :=
    weighted_candidates_bound (α := OrderDual α) C w L M (w y) hL.le hC
    (fun x hx => ⟨(hw x (hCS hx)).1, hmin x hx, (hw x (hCS hx)).2⟩)
    (fun x hx => (massBelow_sum_candidates S C w b x
      (fun z hz => (hw z hz).1) hCS hCb hx).trans (hnonskip x hx))
  have hnc : (n : ℝ) ≤ (C.card : ℝ) + 2 := by exact_mod_cast hcard
  have hn6 : 6 ≤ n := by omega
  have ha : (0 : ℝ) < (n - 4 : ℕ) := by exact_mod_cast (show 0 < n - 4 by omega)
  have ha' : (0 : ℝ) < (n - 3 : ℕ) := by exact_mod_cast (show 0 < n - 3 by omega)
  have he4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    exact Nat.cast_sub (show 4 ≤ n by omega)
  have he3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    exact Nat.cast_sub (show 3 ≤ n by omega)
  have hq : (0 : ℝ) ≤ (C.card : ℝ) - 2 := by linarith [ha]
  have hwy : 0 ≤ w y := (hw y (hCS hy)).1
  have hprod : ((n - 4 : ℕ) : ℝ) * (n - 3 : ℕ) ≤
      ((C.card : ℝ) - 1) * ((C.card : ℝ) - 2) := by
    rw [he4, he3]
    nlinarith
  have hf : w y ≤ (2 * L ^ 2 * M) / ((n - 4 : ℕ) * (n - 3 : ℕ) : ℝ) := by
    apply (le_div_iff₀ (mul_pos ha ha')).mpr
    exact (mul_le_mul_of_nonneg_left hprod hwy).trans (by simpa [mul_assoc] using hb)
  rw [skipBudget_step_large L hn6]
  calc
    w y ≤ (2 * L ^ 2 * M) / ((n - 4 : ℕ) * (n - 3 : ℕ) : ℝ) := hf
    _ = (2 * L ^ 2 / ((n - 4 : ℕ) * (n - 3 : ℕ) : ℝ)) * M := by ring
    _ ≤ _ := le_add_of_nonneg_left hm

private lemma choose_weighted_candidate_support {α : Type*} [LinearOrder α]
    (S C : Finset α) (w : α → ℝ) (b : α) (n : ℕ) (L M : ℝ)
    (hL : 0 < L) (hM : 0 ≤ M) (hn : 0 < n)
    (hC : C.Nonempty) (hCb : ∀ x ∈ C, x < b) (hcard : n ≤ C.card + 2)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) (hsupp : ∀ x ∉ S, w x = 0) :
    ∃ y ∈ C, w y ≤ (massBelow S w b - massBelow S w y) / L +
      (skipBudget L n - skipBudget L (n - 1)) * M := by
  classical
  by_cases hCS : C ⊆ S
  · exact choose_weighted_candidate S C w b n L M hL hM hn hC hCS hCb hcard
      (fun x _ => hw x)
  · obtain ⟨y, hy, hyS⟩ := Finset.not_subset.mp hCS
    refine ⟨y, hy, ?_⟩
    rw [hsupp y hyS]
    exact add_nonneg (div_nonneg
      (sub_nonneg.mpr (massBelow_mono S w (fun x _ => (hw x).1) (hCb y hy).le)) hL.le)
      (mul_nonneg (skipBudget_step_nonneg L hn) hM)

private def prefixCost (w : ℤ → ℝ) (l : List ℤ) : ℝ :=
  ∑ i ∈ Finset.range l.length, w ((l.take i).sum)

private lemma prefixCost_nil (w : ℤ → ℝ) : prefixCost w [] = 0 := by
  simp [prefixCost]

private lemma prefixCost_append_singleton (w : ℤ → ℝ) (l : List ℤ) (a : ℤ) :
    prefixCost w (l ++ [a]) = prefixCost w l + w l.sum := by
  simp only [prefixCost, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [List.take_append_of_le_length (Nat.le_of_lt (Finset.mem_range.mp hi))]
  · simp

private lemma positive_sum_nonneg (l : List ℤ) (hl : ∀ x ∈ l, 0 < x) : 0 ≤ l.sum :=
  List.sum_nonneg (fun x hx => (hl x hx).le)

private lemma positive_sum_pos (l : List ℤ) (hl : ∀ x ∈ l, 0 < x) (hne : l ≠ []) :
    0 < l.sum := List.sum_pos l hl hne

private lemma positive_take_sum_le (l : List ℤ) (hl : ∀ x ∈ l, 0 < x) (k : ℕ) :
    (l.take k).sum ≤ l.sum := by
  have h := positive_sum_nonneg (l.drop k) (fun x hx => hl x (List.mem_of_mem_drop hx))
  have := List.sum_take_add_sum_drop l k
  linarith

private lemma positive_take_sum_lt (l : List ℤ) (hl : ∀ x ∈ l, 0 < x)
    {k : ℕ} (hk : k < l.length) : (l.take k).sum < l.sum := by
  have hne : l.drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  have h := positive_sum_pos (l.drop k) (fun x hx => hl x (List.mem_of_mem_drop hx)) hne
  have := List.sum_take_add_sum_drop l k
  linarith

private def crossValid (d : ℤ) (p q : List ℤ) : Prop :=
  ∀ k ≤ p.length, ∀ l ≤ q.length,
    d + (p.take k).sum - (q.take l).sum = 0 → k = p.length ∧ l = q.length

private lemma crossValid_nil (d : ℤ) : crossValid d [] [] := by
  intro k hk l hl _
  simp only [List.length_nil] at *
  omega

private lemma crossValid_append_left (d a : ℤ) (p q : List ℤ)
    (hq : ∀ x ∈ q, 0 < x) (hc : crossValid d p q)
    (ht : d + p.sum - q.sum ≠ 0) (hs : 0 ≤ d + (p.sum + a) - q.sum) :
    crossValid d (p ++ [a]) q := by
  intro k hk l hl hz
  have hkp : k ≤ p.length + 1 := by simpa using hk
  by_cases h : k ≤ p.length
  · rw [List.take_append_of_le_length h] at hz
    obtain ⟨rfl, rfl⟩ := hc k h l hl hz
    simp only [List.take_length] at hz
    exact (ht hz).elim
  · have hk' : k = (p ++ [a]).length := by simp; omega
    subst k
    simp only [List.take_length, List.sum_append, List.sum_singleton] at hz
    have hl' : l = q.length := by
      by_contra hne
      have hlt := positive_take_sum_lt q hq (lt_of_le_of_ne hl hne)
      omega
    exact ⟨rfl, hl'⟩

private lemma crossValid_append_right (d a : ℤ) (p q : List ℤ)
    (hp : ∀ x ∈ p, 0 < x) (hc : crossValid d p q)
    (ht : d + p.sum - q.sum ≠ 0)
    (hs : d + p.sum - (q.sum + a) < 0 ∨ p = []) :
    crossValid d p (q ++ [a]) := by
  intro k hk l hl hz
  have hlq : l ≤ q.length + 1 := by simpa using hl
  by_cases h : l ≤ q.length
  · rw [List.take_append_of_le_length h] at hz
    obtain ⟨rfl, rfl⟩ := hc k hk l h hz
    simp only [List.take_length] at hz
    exact (ht hz).elim
  · have hl' : l = (q ++ [a]).length := by simp; omega
    subst l
    simp only [List.take_length, List.sum_append, List.sum_singleton] at hz
    have hk' : k = p.length := by
      rcases hs with hs | rfl
      · by_contra hne
        have hlt := positive_take_sum_lt p hp (lt_of_le_of_ne hk hne)
        omega
      · simpa using hk
    exact ⟨hk', rfl⟩

private lemma positive_finset_sum_nonneg (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) :
    0 ≤ P.sum id := Finset.sum_nonneg (fun x hx => (hP x hx).le)

private lemma positive_finset_sum_pos (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x)
    (h : P.Nonempty) : 0 < P.sum id := Finset.sum_pos (fun x hx => hP x hx) h

private lemma list_sum_of_toFinset {l : List ℤ} {P : Finset ℤ}
    (hn : l.Nodup) (hP : l.toFinset = P) : l.sum = P.sum id := by
  rw [← hP, List.sum_toFinset _ hn, List.map_id]

private lemma list_length_of_toFinset {α : Type*} [DecidableEq α] {l : List α} {P : Finset α}
    (hn : l.Nodup) (hP : l.toFinset = P) : l.length = P.card := by
  rw [← hP, List.toFinset_card_of_nodup hn]

private lemma list_pos_of_toFinset {l : List ℤ} {P : Finset ℤ}
    (hP : l.toFinset = P) (hp : ∀ x ∈ P, 0 < x) : ∀ x ∈ l, 0 < x := by
  intro x hx
  apply hp x
  rw [← hP]
  exact List.mem_toFinset.mpr hx

private lemma left_allowable_nonempty (P Q : Finset ℤ) (d : ℤ)
    (hP : P.Nonempty) (hd : d ≠ Q.sum id) :
    (P.erase (d + P.sum id - Q.sum id)).Nonempty := by
  by_contra h
  have he : P.erase (d + P.sum id - Q.sum id) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp h
  have hs : P ⊆ {d + P.sum id - Q.sum id} := by
    intro x hx
    by_contra hxs
    have hx' : x ∈ P.erase (d + P.sum id - Q.sum id) :=
      Finset.mem_erase.mpr ⟨fun h => hxs (Finset.mem_singleton.mpr h), hx⟩
    rw [he] at hx'
    exact Finset.notMem_empty _ hx'
  have hp : P = {d + P.sum id - Q.sum id} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨x, hx⟩ := hP; have := Finset.mem_singleton.mp (hs hx); simpa [this] using hx,
       fun x hx => Finset.mem_singleton.mp (hs hx)⟩
  have hsum : P.sum id = d + P.sum id - Q.sum id := by
    calc P.sum id = ({d + P.sum id - Q.sum id} : Finset ℤ).sum id :=
      congrArg (fun T : Finset ℤ => T.sum id) hp
    _ = _ := Finset.sum_singleton _ _
  exact hd (by omega)

private lemma right_allowable_nonempty (P Q : Finset ℤ) (d : ℤ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : Q.Nonempty) (hd : 0 < d)
    (hdQ : d ∉ Q) :
    (Q \ {Q.sum id - d, Q.sum id - d - P.sum id}).Nonempty := by
  by_contra h
  have he : Q \ {Q.sum id - d, Q.sum id - d - P.sum id} = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp h
  have hs := Finset.sdiff_eq_empty_iff_subset.mp he
  have hpos := positive_finset_sum_nonneg P hP
  have hc : Q.card ≤ 2 := by
    calc Q.card ≤ ({Q.sum id - d, Q.sum id - d - P.sum id} : Finset ℤ).card :=
      Finset.card_le_card hs
    _ ≤ 2 := Finset.card_le_two
  obtain ⟨a, ha⟩ := hQ
  by_cases hsingle : Q = {a}
  · have has : Q.sum id = a := by rw [hsingle]; simp
    have hm := hs ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm <;> omega
  · have he' : (Q.erase a).Nonempty := by
      by_contra hn
      have hz : Q ≠ ∅ := by intro hh; simp [hh] at ha
      exact hsingle (((Finset.erase_eq_empty_iff Q a).mp
        (Finset.not_nonempty_iff_eq_empty.mp hn)).resolve_left hz)
    obtain ⟨b, hb⟩ := he'
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbQ : b ∈ Q := Finset.mem_of_mem_erase hb
    have hpair : Q = {a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hbQ⟩
      · simpa [hba.symm] using hc
    have hsum : Q.sum id = a + b := by simp [hpair, hba.symm]
    have hna : a ≠ Q.sum id - d := by
      intro h
      apply hdQ
      have : d = b := by omega
      simpa [this] using hbQ
    have hnb : b ≠ Q.sum id - d := by
      intro h
      apply hdQ
      have : d = a := by omega
      simpa [this] using ha
    have hma := hs ha
    have hmb := hs hbQ
    simp only [Finset.mem_insert, Finset.mem_singleton, hna, hnb, false_or] at hma hmb
    exact hba (hma ▸ hmb)

private lemma choose_removal (P C S : Finset ℤ) (w : ℤ → ℝ) (L M : ℝ)
    (hP : ∀ x ∈ P, 0 < x) (hC : C.Nonempty) (hCP : C ⊆ P)
    (hcard : P.card ≤ C.card + 2) (hL : 0 < L) (hM : 0 ≤ M)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) (hsupp : ∀ x ∉ S, w x = 0) :
    ∃ a ∈ C, w ((P.erase a).sum id) ≤
      (massBelow S w (P.sum id) - massBelow S w ((P.erase a).sum id)) / L +
      (skipBudget L P.card - skipBudget L (P.erase a).card) * M := by
  let B := C.image (fun a => P.sum id - a)
  have hinj : Function.Injective (fun a : ℤ => P.sum id - a) := fun a b h => sub_right_injective h
  have hB : B.Nonempty := hC.image _
  have hcardB : B.card = C.card := Finset.card_image_of_injective _ hinj
  have hne : P.Nonempty := hC.mono hCP
  obtain ⟨y, hy, h⟩ := choose_weighted_candidate_support S B w (P.sum id) P.card L M
    hL hM (Finset.card_pos.mpr hne) hB
    (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      have := hP a (hCP ha)
      omega)
    (by simpa [hcardB] using hcard) hw hsupp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨a, ha, ?_⟩
  simpa only [Finset.sum_erase_eq_sub (hCP ha), id_eq,
    Finset.card_erase_of_mem (hCP ha)] using h

private lemma append_singleton_ordering {α : Type*} [DecidableEq α]
    (P : Finset α) (a : α) (ha : a ∈ P) (l : List α)
    (hl : l.Nodup) (he : l.toFinset = P.erase a) :
    (l ++ [a]).Nodup ∧ (l ++ [a]).toFinset = P := by
  constructor
  · apply List.Nodup.append hl (List.nodup_singleton a)
    intro x hx hx'
    have : x = a := by simpa using hx'
    subst x
    have hmem : a ∈ P.erase a := by rw [← he]; exact List.mem_toFinset.mpr hx
    exact Finset.notMem_erase _ _ hmem
  · simp [he, Finset.insert_erase ha]

private lemma budget_combine (u v L B B' M a b : ℝ)
    (ha : a ≤ v / L + B' * M)
    (hb : b ≤ (u - v) / L + (B - B') * M) :
    a + b ≤ u / L + B * M := by
  calc a + b ≤ (v / L + B' * M) + ((u - v) / L + (B - B') * M) := add_le_add ha hb
  _ = _ := by ring

private lemma ordered_positive_ends (P Q : Finset ℤ) (d : ℤ)
    (SP SQ : Finset ℤ) (wP wQ : ℤ → ℝ) (L M : ℝ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
    (hd : 0 < d) (hdQ : d ∉ Q) (hdSum : P.Nonempty → d ≠ Q.sum id)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hwP : ∀ x, 0 ≤ wP x ∧ wP x ≤ M) (hwQ : ∀ x, 0 ≤ wQ x ∧ wQ x ≤ M)
    (hsP : ∀ x ∉ SP, wP x = 0) (hsQ : ∀ x ∉ SQ, wQ x = 0) :
    ∃ p q : List ℤ, p.Nodup ∧ p.toFinset = P ∧ q.Nodup ∧ q.toFinset = Q ∧
      crossValid d p q ∧
      prefixCost wP p ≤ massBelow SP wP (P.sum id) / L + skipBudget L P.card * M ∧
      prefixCost wQ q ≤ massBelow SQ wQ (Q.sum id) / L + skipBudget L Q.card * M := by
  classical
  generalize hsize : P.card + Q.card = n
  induction n using Nat.strong_induction_on generalizing P Q with
  | ind n ih =>
    by_cases hPn : P.Nonempty
    · by_cases htotal : 0 ≤ d + P.sum id - Q.sum id
      · let C := P.erase (d + P.sum id - Q.sum id)
        have hCn : C.Nonempty := left_allowable_nonempty P Q d hPn (hdSum hPn)
        obtain ⟨a, ha, haw⟩ := choose_removal P C SP wP L M hP hCn
          (Finset.erase_subset _ _) (by
            have : P.card - 1 ≤ C.card := Finset.pred_card_le_card_erase
            omega) hL hM hwP hsP
        have haP : a ∈ P := Finset.mem_of_mem_erase ha
        have hsmall : (P.erase a).card + Q.card < n := by
          have := Finset.card_erase_lt_of_mem haP
          omega
        obtain ⟨p, q, hpn, hp, hqn, hq, hcross, hpc, hqc⟩ :=
          ih ((P.erase a).card + Q.card) hsmall (P.erase a) Q
            (fun x hx => hP x (Finset.mem_of_mem_erase hx)) hQ hdQ
            (fun _ => hdSum hPn) rfl
        have hpsum : p.sum = (P.erase a).sum id := list_sum_of_toFinset hpn hp
        have hqsum : q.sum = Q.sum id := list_sum_of_toFinset hqn hq
        have he : (P.erase a).sum id = P.sum id - a := Finset.sum_erase_eq_sub haP
        have htotal' : d + p.sum - q.sum ≠ 0 := by
          have hne := (Finset.mem_erase.mp ha).1
          rw [hpsum, hqsum, he]
          omega
        have ho := append_singleton_ordering P a haP p hpn hp
        refine ⟨p ++ [a], q, ho.1, ho.2, hqn, hq,
          crossValid_append_left d a p q (list_pos_of_toFinset hq hQ) hcross htotal'
            (by rw [hpsum, hqsum, he]; omega), ?_, hqc⟩
        rw [prefixCost_append_singleton, hpsum]
        exact budget_combine _ _ _ _ _ _ _ _ hpc haw
      · have hQn : Q.Nonempty := by
          by_contra h
          have hQe := Finset.not_nonempty_iff_eq_empty.mp h
          have hps := positive_finset_sum_nonneg P hP
          simp only [hQe, Finset.sum_empty, sub_zero] at htotal
          omega
        let C := Q \ {Q.sum id - d, Q.sum id - d - P.sum id}
        have hCn : C.Nonempty := right_allowable_nonempty P Q d hP hQn hd hdQ
        have hcard : Q.card ≤ C.card + 2 := by
          have hc : Q.card ≤ C.card +
              ({Q.sum id - d, Q.sum id - d - P.sum id} : Finset ℤ).card :=
            Finset.card_le_card_sdiff_add_card
          have hc' : ({Q.sum id - d, Q.sum id - d - P.sum id} : Finset ℤ).card ≤ 2 :=
            Finset.card_le_two
          omega
        obtain ⟨a, ha, haw⟩ := choose_removal Q C SQ wQ L M hQ hCn
          Finset.sdiff_subset hcard hL hM hwQ hsQ
        have haQ : a ∈ Q := (Finset.mem_sdiff.mp ha).1
        have haN : a ≠ Q.sum id - d ∧ a ≠ Q.sum id - d - P.sum id := by
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
            (Finset.mem_sdiff.mp ha).2
        have he : (Q.erase a).sum id = Q.sum id - a := Finset.sum_erase_eq_sub haQ
        have hsmall : P.card + (Q.erase a).card < n := by
          have := Finset.card_erase_lt_of_mem haQ
          omega
        obtain ⟨p, q, hpn, hp, hqn, hq, hcross, hpc, hqc⟩ :=
          ih (P.card + (Q.erase a).card) hsmall P (Q.erase a) hP
            (fun x hx => hQ x (Finset.mem_of_mem_erase hx))
            (fun hx => hdQ (Finset.mem_of_mem_erase hx))
            (by intro _; rw [he]; omega) rfl
        have hpsum : p.sum = P.sum id := list_sum_of_toFinset hpn hp
        have hqsum : q.sum = (Q.erase a).sum id := list_sum_of_toFinset hqn hq
        have htotal' : d + p.sum - q.sum ≠ 0 := by rw [hpsum, hqsum, he]; omega
        have ho := append_singleton_ordering Q a haQ q hqn hq
        refine ⟨p, q ++ [a], hpn, hp, ho.1, ho.2,
          crossValid_append_right d a p q (list_pos_of_toFinset hp hP) hcross htotal'
            (Or.inl (by rw [hpsum, hqsum, he]; omega)), hpc, ?_⟩
        rw [prefixCost_append_singleton, hqsum]
        exact budget_combine _ _ _ _ _ _ _ _ hqc haw
    · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPn
      subst P
      by_cases hQn : Q.Nonempty
      · let C := Q \ {Q.sum id - d, Q.sum id - d - (∅ : Finset ℤ).sum id}
        have hCn : C.Nonempty := right_allowable_nonempty ∅ Q d hP hQn hd hdQ
        have hcard : Q.card ≤ C.card + 2 := by
          have hc : Q.card ≤ C.card +
              ({Q.sum id - d, Q.sum id - d - (∅ : Finset ℤ).sum id} : Finset ℤ).card :=
            Finset.card_le_card_sdiff_add_card
          have hc' : ({Q.sum id - d, Q.sum id - d - (∅ : Finset ℤ).sum id} : Finset ℤ).card ≤ 2 :=
            Finset.card_le_two
          omega
        obtain ⟨a, ha, haw⟩ := choose_removal Q C SQ wQ L M hQ hCn
          Finset.sdiff_subset hcard hL hM hwQ hsQ
        have haQ : a ∈ Q := (Finset.mem_sdiff.mp ha).1
        have haN : a ≠ Q.sum id - d := by
          simpa using (Finset.mem_sdiff.mp ha).2
        have he : (Q.erase a).sum id = Q.sum id - a := Finset.sum_erase_eq_sub haQ
        have hsmall : (∅ : Finset ℤ).card + (Q.erase a).card < n := by
          have := Finset.card_erase_lt_of_mem haQ
          omega
        obtain ⟨p, q, hpn, hp, hqn, hq, hcross, hpc, hqc⟩ :=
          ih ((∅ : Finset ℤ).card + (Q.erase a).card) hsmall ∅ (Q.erase a) hP
            (fun x hx => hQ x (Finset.mem_of_mem_erase hx))
            (fun hx => hdQ (Finset.mem_of_mem_erase hx))
            (by simp) rfl
        have hpnil : p = [] := by simpa using hp
        have hqsum : q.sum = (Q.erase a).sum id := list_sum_of_toFinset hqn hq
        have htotal' : d + p.sum - q.sum ≠ 0 := by
          rw [hpnil, List.sum_nil, hqsum, he]
          omega
        have ho := append_singleton_ordering Q a haQ q hqn hq
        refine ⟨p, q ++ [a], hpn, hp, ho.1, ho.2,
          crossValid_append_right d a p q (by simp [hpnil]) hcross htotal' (Or.inr hpnil),
          hpc, ?_⟩
        rw [prefixCost_append_singleton, hqsum]
        exact budget_combine _ _ _ _ _ _ _ _ hqc haw
      · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQn
        subst Q
        refine ⟨[], [], by simp, by simp, by simp, by simp, crossValid_nil d, ?_, ?_⟩
        · simp only [prefixCost_nil, Finset.sum_empty, Finset.card_empty, skipBudget_zero,
            zero_mul, add_zero]
          exact div_nonneg (Finset.sum_nonneg fun x _ => (hwP x).1) hL.le
        · simp only [prefixCost_nil, Finset.sum_empty, Finset.card_empty, skipBudget_zero,
            zero_mul, add_zero]
          exact div_nonneg (Finset.sum_nonneg fun x _ => (hwQ x).1) hL.le

private noncomputable def trueWeight (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private lemma trueWeight_of_true {P : Prop} (h : P) : trueWeight P = 1 := by simp [trueWeight, h]

private lemma trueWeight_of_false {P : Prop} (h : ¬P) : trueWeight P = 0 := by simp [trueWeight, h]

private lemma trueWeight_nonneg (P : Prop) : 0 ≤ trueWeight P := by
  classical
  by_cases h : P <;> simp [trueWeight, h]

private lemma trueWeight_congr {P Q : Prop} (h : P ↔ Q) : trueWeight P = trueWeight Q := by
  rw [propext h]

private noncomputable def finiteProb {α : Type*} (s : Finset α) (E : α → Prop) : ℝ :=
  𝔼 x ∈ s, trueWeight (E x)

private lemma finiteProb_eq {α : Type*} (s : Finset α) (E : α → Prop) [DecidablePred E] :
    finiteProb s E = ((s.filter E).card : ℝ) / s.card := by
  unfold finiteProb
  rw [Finset.expect_eq_sum_div_card]
  have he : (∑ x ∈ s, trueWeight (E x)) = ((s.filter E).card : ℝ) := by
    have hind (x : α) : trueWeight (E x) = if E x then (1 : ℝ) else 0 := by
      by_cases h : E x <;> simp [trueWeight, h]
    simp_rw [hind]
    rw [← Finset.sum_filter]
    simp
  exact congrArg (fun r : ℝ => r / (s.card : ℝ)) he

private lemma finiteProb_nonneg {α : Type*} (s : Finset α) (E : α → Prop) :
    0 ≤ finiteProb s E := by
  classical
  rw [finiteProb_eq]
  positivity

private lemma finiteProb_mono {α : Type*} (s : Finset α) (E F : α → Prop)
    (h : ∀ x ∈ s, E x → F x) : finiteProb s E ≤ finiteProb s F := by
  classical
  apply Finset.expect_le_expect
  intro x hx
  by_cases hE : E x
  · have hF : F x := h x hx hE
    simp [trueWeight, hE, hF]
  · have hF := trueWeight_nonneg (F x)
    simpa only [trueWeight_of_false hE] using hF

private lemma finiteProb_exists {α : Type*} (s : Finset α) (E : α → Prop)
    (hs : s.Nonempty) (h : finiteProb s E < 1) : ∃ x ∈ s, ¬ E x := by
  classical
  by_contra hn
  push Not at hn
  have he : finiteProb s E = 1 := by
    change (𝔼 x ∈ s, trueWeight (E x)) = 1
    rw [Finset.expect_congr rfl (fun x hx => trueWeight_of_true (hn x hx)), Finset.expect_const hs]
  linarith

private lemma finiteProb_union_le {α β : Type*} (s : Finset α) (t : Finset β)
    (E : β → α → Prop) :
    finiteProb s (fun x => ∃ i ∈ t, E i x) ≤ ∑ i ∈ t, finiteProb s (E i) := by
  classical
  unfold finiteProb
  calc
    _ ≤ 𝔼 x ∈ s, ∑ i ∈ t, trueWeight (E i x) := by
      apply Finset.expect_le_expect
      intro x _
      by_cases h : ∃ i ∈ t, E i x
      · rw [trueWeight_of_true h]
        obtain ⟨i, hi, hix⟩ := h
        have hb : trueWeight (E i x) ≤ ∑ i ∈ t, trueWeight (E i x) :=
          Finset.single_le_sum (f := fun i => trueWeight (E i x))
            (fun _ _ => trueWeight_nonneg _) hi
        simpa only [trueWeight_of_true hix] using hb
      · rw [trueWeight_of_false h]
        apply Finset.sum_nonneg
        intro i hi
        exact trueWeight_nonneg _
    _ = _ := Finset.expect_sum_comm s t _

private lemma finiteProb_equiv {α β : Type*} (s : Finset α) (t : Finset β)
    (e : α ≃ β) (he : ∀ x, x ∈ s ↔ e x ∈ t) (E : α → Prop) (F : β → Prop)
    (hf : ∀ x ∈ s, E x ↔ F (e x)) : finiteProb s E = finiteProb t F := by
  classical
  apply Finset.expect_equiv e he
  intro x hx
  exact trueWeight_congr (hf x hx)

private lemma finiteProb_partition {α β : Type*}
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    (∑ y ∈ t, finiteProb s (fun x => f x = y)) = if s.Nonempty then 1 else 0 := by
  classical
  unfold finiteProb
  rw [← Finset.expect_sum_comm]
  have he (x : α) (hx : x ∈ s) :
      (∑ y ∈ t, trueWeight (f x = y)) = 1 := by
    rw [Finset.sum_eq_single (f x)]
    · exact trueWeight_of_true rfl
    · intro y hy hne
      exact trueWeight_of_false hne.symm
    · exact fun h => (h (hf x hx)).elim
  calc
    _ = 𝔼 _x ∈ s, (1 : ℝ) := Finset.expect_congr rfl (by
      intro x hx
      exact he x hx)
    _ = _ := by
      by_cases hs : s.Nonempty
      · simp [hs, Finset.expect_const hs]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private lemma uniform_map_finset {α : Type*} [Fintype α] [DecidableEq α]
    (B V : Finset α) (hBV : B.card = V.card) :
    finiteProb Finset.univ (fun e : Equiv.Perm α => B.map e.toEmbedding = V) =
      1 / ((Fintype.card α).choose B.card : ℝ) := by
  classical
  let W := (Finset.univ : Finset α).powersetCard B.card
  have hWn : W.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using B.card_le_univ)
  have hV : V ∈ W := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBV.symm⟩
  have hequal (U : Finset α) (hU : U ∈ W) :
      finiteProb Finset.univ (fun e : Equiv.Perm α => B.map e.toEmbedding = U) =
      finiteProb Finset.univ (fun e : Equiv.Perm α => B.map e.toEmbedding = V) := by
    obtain ⟨q, hq⟩ := Equiv.Perm.exists_map_finset_eq U V
      ((Finset.mem_powersetCard.mp hU).2.trans hBV)
    let eqv : Equiv.Perm α ≃ Equiv.Perm α :=
      { toFun := fun e => e.trans q
        invFun := fun e => e.trans q.symm
        left_inv := by intro e; ext x; simp
        right_inv := by intro e; ext x; simp }
    apply finiteProb_equiv _ _ eqv (by simp)
    intro e he
    change B.map e.toEmbedding = U ↔ B.map (e.trans q).toEmbedding = V
    change B.map e.toEmbedding = U ↔
      B.map (e.toEmbedding.trans q.toEmbedding) = V
    rw [← Finset.map_map, ← hq]
    exact Finset.map_injective q.toEmbedding |>.eq_iff.symm
  have hpart := finiteProb_partition (Finset.univ : Finset (Equiv.Perm α)) W
    (fun e => B.map e.toEmbedding) (by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
  rw [Finset.sum_congr rfl hequal] at hpart
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.univ_nonempty, ↓reduceIte] at hpart
  have hcard : W.card = (Fintype.card α).choose B.card := by simp [W, Finset.card_powersetCard]
  have hc : (0 : ℝ) < (Fintype.card α).choose B.card := by
    rw [← hcard]
    exact_mod_cast Finset.card_pos.mpr hWn
  rw [hcard] at hpart
  apply (eq_div_iff (ne_of_gt hc)).mpr
  simpa [mul_comm] using hpart

private lemma finiteProb_sum_of_uniform_fibers {α β : Type*}
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t)
    (hU : ∀ y ∈ t, finiteProb s (fun x => f x = y) = 1 / t.card)
    (E : β → Prop) :
    finiteProb s (fun x => E (f x)) = finiteProb t E := by
  classical
  have hind (x : α) (hx : x ∈ s) :
      trueWeight (E (f x)) = ∑ y ∈ t, trueWeight (E y) * trueWeight (f x = y) := by
    rw [Finset.sum_eq_single (f x)]
    · simp [trueWeight]
    · intro y hy hne
      simp [trueWeight_of_false hne.symm]
    · exact fun h => (h (hf x hx)).elim
  unfold finiteProb
  rw [Finset.expect_congr rfl hind, Finset.expect_sum_comm]
  rw [Finset.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.mul_expect]
  change trueWeight (E y) * finiteProb s (fun x => f x = y) = _
  rw [hU y hy]
  simp only [one_div]

private lemma finiteProb_congr {α : Type*} (s : Finset α) (E F : α → Prop)
    (h : ∀ x ∈ s, E x ↔ F x) : finiteProb s E = finiteProb s F := by
  apply le_antisymm (finiteProb_mono s E F (fun x hx => (h x hx).mp))
    (finiteProb_mono s F E (fun x hx => (h x hx).mpr))

private lemma finiteProb_and_le {α : Type*} (s : Finset α) (E F : α → Prop) :
    finiteProb s (fun x => E x ∧ F x) ≤ finiteProb s F :=
  finiteProb_mono s _ F (fun _ _ h => h.2)

private lemma finiteProb_condition {α : Type*} (s : Finset α) (E F : α → Prop) [DecidablePred E] :
    finiteProb s E * finiteProb (s.filter (fun x => E x)) F =
      finiteProb s (fun x => E x ∧ F x) := by
  classical
  by_cases hs : (s.filter E).Nonempty
  · rw [finiteProb_eq, finiteProb_eq, finiteProb_eq]
    have hc : ((s.filter E).card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    rw [Finset.filter_filter]
    field_simp
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    have hEF : s.filter (fun x => E x ∧ F x) = ∅ := by
      have : s.filter (fun x => E x ∧ F x) = (s.filter E).filter F := by
        simp [Finset.filter_filter]
      rw [this, he, Finset.filter_empty]
    rw [finiteProb_eq, finiteProb_eq, finiteProb_eq, he, hEF]
    simp

private lemma finiteProb_product {α β : Type*} (s : Finset α) (t : Finset β) (E : α × β → Prop) :
    finiteProb (s ×ˢ t) E = 𝔼 x ∈ s, finiteProb t (fun y => E (x, y)) := by
  exact Finset.expect_product s t _

private lemma finiteProb_uniform_subset {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α)
    (E : Finset α → Prop) :
    finiteProb Finset.univ (fun e : Equiv.Perm α => E (B.map e.toEmbedding)) =
      finiteProb ((Finset.univ : Finset α).powersetCard B.card) E := by
  classical
  apply finiteProb_sum_of_uniform_fibers
  · intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  · intro V hV
    simpa only [Finset.card_powersetCard, Finset.card_univ] using
      uniform_map_finset B V (Finset.mem_powersetCard.mp hV).2.symm

private lemma dissociated_permutation_sum_bound {α G : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup G] (f : α ↪ G) (hf : AddDissociated (Set.range f))
    (B : Finset α) (x : G) :
    finiteProb Finset.univ (fun e : Equiv.Perm α => (∑ i ∈ B, f (e i)) = x) ≤
      1 / ((Fintype.card α).choose B.card : ℝ) := by
  classical
  have he (e : Equiv.Perm α) :
      (∑ i ∈ B, f (e i)) = ((B.map e.toEmbedding).map f).sum id := by simp
  rw [finiteProb_congr _ _ _ (fun e _ => by rw [he e]),
    finiteProb_uniform_subset B (fun V => (V.map f).sum id = x), finiteProb_eq]
  simp only [Finset.card_powersetCard, Finset.card_univ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (((Finset.univ : Finset α).powersetCard B.card).filter
      (fun V => (V.map f).sum id = x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro U hU V hV
    apply Finset.map_injective f
    apply hf
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨i, rfl⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨i, rfl⟩
    · exact (Finset.mem_filter.mp hU).2.trans (Finset.mem_filter.mp hV).2.symm
  exact_mod_cast hc

private lemma dissociated_insert_of_not_span {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (D : Finset G) (hD : AddDissociated (D : Set G)) (x : G)
    (hx : x ∉ D.addSpan) : AddDissociated (↑(insert x D) : Set G) := by
  classical
  by_contra hn
  obtain ⟨U, V, hU, hV, huv, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.mp hn
  have hUD : U ⊆ insert x D := hU
  have hVD : V ⊆ insert x D := hV
  change U.sum id = V.sum id at hsum
  by_cases hxU : x ∈ U
  · have hxV : x ∉ V := Finset.disjoint_left.mp huv hxU
    have hVs : V ⊆ D := (Finset.subset_insert_iff_of_notMem hxV).mp hVD
    have hUs : U.erase x ⊆ D := Finset.subset_insert_iff.mp hUD
    apply hx
    have he : x = V.sum id - (U.erase x).sum id := by
      have heU := Finset.sum_erase_add U id hxU
      rw [hsum] at heU
      exact eq_sub_of_add_eq' heU
    rw [he]
    exact Finset.sum_sub_sum_mem_addSpan hVs hUs
  · have hUs : U ⊆ D := (Finset.subset_insert_iff_of_notMem hxU).mp hUD
    by_cases hxV : x ∈ V
    · have hVs : V.erase x ⊆ D := Finset.subset_insert_iff.mp hVD
      apply hx
      have he : x = U.sum id - (V.erase x).sum id := by
        have heV := Finset.sum_erase_add V id hxV
        rw [← hsum] at heV
        exact eq_sub_of_add_eq' heV
      rw [he]
      exact Finset.sum_sub_sum_mem_addSpan hUs hVs
    · have hVs : V ⊆ D := (Finset.subset_insert_iff_of_notMem hxV).mp hVD
      exact hne (hD hUs hVs hsum)

private lemma dissociated_sum_ne_zero {G : Type*} [AddCommGroup G]
    (D : Finset G) (hD : AddDissociated (D : Set G)) (B : Finset G)
    (hBD : B ⊆ D) (hB : B.Nonempty) : B.sum id ≠ 0 := by
  classical
  intro he
  have hEq : B = ∅ := hD hBD (Finset.empty_subset _) (by simpa using he)
  exact hB.ne_empty hEq

private lemma dissociated_span_inter {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (U V : Finset G) (hUV : Disjoint U V) (hD : AddDissociated (↑(U ∪ V) : Set G)) :
    U.addSpan ∩ V.addSpan ⊆ {0} := by
  classical
  intro x hx
  obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hx
  obtain ⟨e, he, hes⟩ := Finset.mem_addSpan.mp hu
  obtain ⟨f, hf, hfs⟩ := Finset.mem_addSpan.mp hv
  let Up := U.filter (fun a => e a = 1)
  let Um := U.filter (fun a => e a = -1)
  let Vp := V.filter (fun a => f a = 1)
  let Vm := V.filter (fun a => f a = -1)
  have signed (S : Finset G) (g : G → ℤ)
      (hg : ∀ a, g a = -1 ∨ g a = 0 ∨ g a = 1) :
      (∑ a ∈ S, g a • a) =
        (S.filter (fun a => g a = 1)).sum id - (S.filter (fun a => g a = -1)).sum id := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rcases hg a with h | h | h <;> simp [h]
  have he' : Up.sum id - Um.sum id = x := (signed U e he).symm.trans hes
  have hf' : Vp.sum id - Vm.sum id = x := (signed V f hf).symm.trans hfs
  have hdis (a b : Finset G) (ha : a ⊆ U) (hb : b ⊆ V) : Disjoint a b :=
    hUV.mono ha hb
  have hUp : Up ⊆ U := Finset.filter_subset _ _
  have hUm : Um ⊆ U := Finset.filter_subset _ _
  have hVp : Vp ⊆ V := Finset.filter_subset _ _
  have hVm : Vm ⊆ V := Finset.filter_subset _ _
  have hc : Up ∪ Vm = Um ∪ Vp := by
    apply hD
    · exact Finset.union_subset (hUp.trans Finset.subset_union_left)
        (hVm.trans Finset.subset_union_right)
    · exact Finset.union_subset (hUm.trans Finset.subset_union_left)
        (hVp.trans Finset.subset_union_right)
    · change (Up ∪ Vm).sum id = (Um ∪ Vp).sum id
      rw [Finset.sum_union (hdis _ _ hUp hVm), Finset.sum_union (hdis _ _ hUm hVp)]
      have hh := sub_eq_sub_iff_add_eq_add.mp (he'.trans hf'.symm)
      simpa only [add_comm] using hh
  have hUpe : Up = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hh : a ∈ Um ∪ Vp := hc ▸ Finset.mem_union_left Vm ha
    rcases Finset.mem_union.mp hh with hh | hh
    · have he1 : e a = 1 := (Finset.mem_filter.mp ha).2
      have he2 : e a = -1 := (Finset.mem_filter.mp hh).2
      omega
    · exact Finset.disjoint_left.mp hUV (hUp ha) (hVp hh)
  have hUme : Um = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hh : a ∈ Up ∪ Vm := hc.symm ▸ Finset.mem_union_left Vp ha
    rcases Finset.mem_union.mp hh with hh | hh
    · have he1 : e a = 1 := (Finset.mem_filter.mp hh).2
      have he2 : e a = -1 := (Finset.mem_filter.mp ha).2
      omega
    · exact Finset.disjoint_left.mp hUV (hUm ha) (hVm hh)
  simp only [hUpe, hUme, Finset.sum_empty, sub_zero] at he'
  exact Finset.mem_singleton.mpr he'.symm

private lemma dissociated_absorption {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (U V : Finset G) (hUV : Disjoint U V) (hD : AddDissociated (↑(U ∪ V) : Set G))
    (x : G) (hx : x ≠ 0) :
    AddDissociated (↑(insert x U) : Set G) ∨ AddDissociated (↑(insert x V) : Set G) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  by_cases hu : x ∈ U.addSpan
  · have hv : x ∉ V.addSpan := by
      intro hv
      exact hx (Finset.mem_singleton.mp (dissociated_span_inter U V hUV hD
        (Finset.mem_inter.mpr ⟨hu, hv⟩)))
    exact Or.inr (dissociated_insert_of_not_span V
      (AddDissociated.subset (by exact Finset.subset_union_right) hD) x hv)
  · exact Or.inl (dissociated_insert_of_not_span U
      (AddDissociated.subset (by exact Finset.subset_union_left) hD) x hu)

private lemma dissociated_decomposition {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (A : Finset G) (r : ℕ) (hr : 0 < r) :
    ∃ E ⊆ A, ∃ blocks : List (Finset G),
      (∀ D ∈ blocks, D ⊆ A ∧ D.card = r ∧ AddDissociated (D : Set G)) ∧
      blocks.Pairwise Disjoint ∧ (∀ D ∈ blocks, Disjoint E D) ∧
      E ∪ blocks.toFinset.biUnion id = A ∧
      (∀ D ⊆ E, AddDissociated (D : Set G) → D.card < 2 * r) ∧
      (blocks ≠ [] → r ≤ E.card) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hlow : ∀ D ⊆ A, AddDissociated (D : Set G) → D.card < 2 * r
    · exact ⟨A, Finset.Subset.refl _, [], by simp, by simp, by simp, by simp, hlow, by simp⟩
    · push Not at hlow
      obtain ⟨D, hDA, hD, hsize⟩ := hlow
      obtain ⟨U, hUD, hUcard⟩ := Finset.exists_subset_card_eq
        (show r ≤ D.card by omega)
      have hUA : U ⊆ A := hUD.trans hDA
      have hU : AddDissociated (U : Set G) := AddDissociated.subset hUD hD
      have hUn : U.Nonempty := Finset.card_pos.mp (by omega)
      have hlt : A \ U ⊂ A := by
        exact Finset.sdiff_ssubset hUA hUn
      obtain ⟨E, hEA, blocks, hblocks, hpair, hdis, hunion, hres, hcard⟩ :=
        ih (A \ U) hlt
      refine ⟨E, hEA.trans Finset.sdiff_subset, U :: blocks, ?_, ?_, ?_, ?_, hres, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact ⟨hUA, hUcard, hU⟩
        · obtain ⟨hB, hBc, hBd⟩ := hblocks B hB
          exact ⟨hB.trans Finset.sdiff_subset, hBc, hBd⟩
      · apply List.pairwise_cons.mpr
        exact ⟨fun B hB => Finset.disjoint_left.mpr (fun x hx hxB =>
          (Finset.mem_sdiff.mp ((hblocks B hB).1 hxB)).2 hx), hpair⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Finset.disjoint_left.mpr (fun x hx hxU => (Finset.mem_sdiff.mp (hEA hx)).2 hxU)
        · exact hdis B hB
      · simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq]
        rw [← Finset.union_assoc, Finset.union_comm E U, Finset.union_assoc, hunion,
          Finset.union_sdiff_of_subset hUA]
      · intro hne
        by_cases hb : blocks = []
        · subst blocks
          simp only [List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty] at hunion
          rw [hunion, Finset.card_sdiff_of_subset hUA, hUcard]
          have hc := Finset.card_le_card hDA
          omega
        · exact hcard hb

private lemma bucket_difference {b x y : ℕ} (hb : 0 < b) (h : x / b = y / b) :
    |(x : ℤ) - y| < b := by
  have hx := Nat.mod_lt x hb
  have hy := Nat.mod_lt y hb
  have hxe := Nat.mod_add_div x b
  have hye := Nat.mod_add_div y b
  have hm : b * (x / b) = b * (y / b) := congrArg (b * ·) h
  apply abs_lt.mpr
  omega

private lemma simultaneous_rectify (p : ℕ) [hp : Fact p.Prime] (D : Finset (ZMod p))
    (q : ℕ) (hq : 0 < q) (hqp : q ^ D.card < p) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ v : D → ℤ,
      (∀ d : D, (v d : ZMod p) = u * (d : ZMod p)) ∧
      (∀ d : D, |v d| < (p / q + 1 : ℕ)) := by
  classical
  let b : ℕ := p / q + 1
  have hb : 0 < b := Nat.succ_pos _
  have hbp : p < q * b := by
    have hm := Nat.mod_lt p hq
    have he := Nat.mod_add_div p q
    dsimp [b]
    nlinarith
  let f : ZMod p → D → Fin q := fun u d =>
    ⟨(u * d).val / b, by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      exact (u * d).val_lt.trans (by simpa [mul_comm] using hbp)⟩
  have hf : ¬ Function.Injective f := by
    apply Fintype.not_injective_of_card_lt
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card] using hqp
  obtain ⟨u₁, u₂, heq, hne⟩ := Function.not_injective_iff.mp hf
  refine ⟨u₁ - u₂, sub_ne_zero.mpr hne,
    (fun d => ((u₁ * d).val : ℤ) - (u₂ * d).val), ?_, ?_⟩
  · intro d
    simp [sub_mul]
  · intro d
    apply bucket_difference hb
    exact congrArg Fin.val (congrFun heq d)

private lemma rectify_spanned (p : ℕ) [Fact p.Prime] (B D : Finset (ZMod p))
    (hB : B ⊆ D.addSpan) (q : ℕ) (hq : 0 < q) (hqp : q ^ D.card < p) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ v : B → ℤ,
      (∀ a : B, (v a : ZMod p) = u * (a : ZMod p)) ∧
      (∀ a : B, |v a| ≤ D.card * (p / q + 1 : ℕ)) := by
  classical
  obtain ⟨u, hu, v, hv, hvb⟩ := simultaneous_rectify p D q hq hqp
  have he (a : B) : ∃ e : ZMod p → ℤ,
      (∀ d, e d = -1 ∨ e d = 0 ∨ e d = 1) ∧ ∑ d ∈ D, e d • d = (a : ZMod p) :=
    Finset.mem_addSpan.mp (hB a.property)
  choose e he hes using he
  let w : B → ℤ := fun a => ∑ d : D, e a d * v d
  refine ⟨u, hu, w, ?_, ?_⟩
  · intro a
    dsimp [w]
    push_cast
    simp_rw [hv, ← mul_assoc, mul_comm (↑(e a _)) u, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [← hes a]
    simpa only [zsmul_eq_mul] using Finset.sum_attach D (fun x => (e a x : ZMod p) * x)
  · intro a
    dsimp [w]
    calc
      |∑ d : D, e a d * v d| ≤ ∑ d : D, |e a d * v d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d : D, ((p / q + 1 : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro d hd
        rcases he a d with he | he | he <;> simp only [he, neg_one_mul, abs_neg, zero_mul,
          abs_zero, one_mul]
        · exact (hvb d).le
        · positivity
        · exact (hvb d).le
      _ = _ := by simp

private lemma rectification_bound (n r p : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hp : 1000 * n * r ≤ p) :
    100 * n * (r * (p / (1000 * n * r) + 1)) < p := by
  have hq : 0 < 1000 * n * r := by positivity
  have hdiv : (1000 * n * r) * (p / (1000 * n * r)) ≤ p := Nat.mul_div_le _ _
  have hpositive : 0 < p := hq.trans_le hp
  nlinarith

private lemma small_dimension_rectifiable (p : ℕ) [Fact p.Prime] (A E : Finset (ZMod p))
    (hEA : E ⊆ A) (delta : ZMod p) (r : ℕ) (hr : 0 < r)
    (hD : ∀ D ⊆ E, AddDissociated (D : Set (ZMod p)) → D.card < r)
    (hp : (1000 * (A.card + 1) * r) ^ (r + 1) < p) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ v : ↥(insert delta E : Finset (ZMod p)) → ℤ,
      (∀ a, (v a : ZMod p) = u * (a : ZMod p)) ∧
      (∀ a, 100 * (E.card + 1) * |v a| < p) := by
  classical
  obtain ⟨D, _, hDsmall, hgen⟩ :=
    (insert delta E).exists_subset_addSpan_card_le_of_forall_addDissociated (d := r) (by
      intro D hDE hDd
      have hDs := hD (D.erase delta) (Finset.subset_insert_iff.mp hDE)
        (AddDissociated.subset (Finset.erase_subset _ _) hDd)
      have hcard : D.card - 1 ≤ (D.erase delta).card := Finset.pred_card_le_card_erase
      omega)
  let q := 1000 * (A.card + 1) * r
  have hq : 0 < q := by dsimp [q]; positivity
  have hqp : q ^ D.card < p :=
    (Nat.pow_le_pow_right hq (by omega : D.card ≤ r + 1)).trans_lt hp
  obtain ⟨u, hu, v, hv, hvb⟩ := rectify_spanned p (insert delta E) D hgen q hq hqp
  refine ⟨u, hu, v, hv, ?_⟩
  have hqpp : q ≤ p := by
    have h : q ≤ q ^ (r + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq (by omega : 1 ≤ r + 1)
    exact h.trans hp.le
  have hrb := rectification_bound (A.card + 1) r p (by omega) hr hqpp
  have hEr : E.card ≤ A.card := Finset.card_le_card hEA
  intro a
  have ha := hvb a
  have ha0 : 0 ≤ |v a| := abs_nonneg _
  have hd : (D.card : ℤ) ≤ r := by exact_mod_cast hDsmall
  have hn : (E.card : ℤ) ≤ A.card := by exact_mod_cast hEr
  have hnat : (100 : ℤ) * (A.card + 1) * (r * (p / q + 1 : ℕ)) < p := by
    exact_mod_cast hrb
  calc
    100 * (E.card + 1) * |v a| ≤ 100 * (A.card + 1) * |v a| := by gcongr
    _ ≤ 100 * (A.card + 1) * (D.card * (p / q + 1 : ℕ)) := by gcongr
    _ ≤ 100 * (A.card + 1) * (r * (p / q + 1 : ℕ)) := by gcongr
    _ < p := hnat

private lemma split_large_finset {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ)
    (hm : 2 * m ≤ S.card) :
    ∃ U V : Finset α, U ∪ V = S ∧ Disjoint U V ∧ U.card = m ∧ m ≤ V.card := by
  obtain ⟨U, hUS, hUm⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
  refine ⟨U, S \ U, Finset.union_sdiff_of_subset hUS, ?_,
    hUm, ?_⟩
  · exact Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp hx').2 hx)
  rw [Finset.card_sdiff_of_subset hUS, hUm]
  omega

private lemma absorb_into_blocks {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (H B : Finset G) (hH : AddDissociated (H : Set G))
    (hHB : Disjoint H B) (hB : 0 ∉ B) (m : ℕ) (_hm : 0 < m)
    (hsize : 2 ^ B.card * m ≤ H.card) :
    ∃ blocks : List (Finset G), blocks ≠ [] ∧ blocks.Pairwise Disjoint ∧
      (∀ D ∈ blocks, m ≤ D.card ∧ AddDissociated (D : Set G)) ∧
      blocks.toFinset.biUnion id = H ∪ B := by
  classical
  let : Fintype G := Fintype.ofFinite G
  induction B using Finset.induction_on generalizing H with
  | empty =>
    refine ⟨[H], by simp, by simp, ?_, by simp⟩
    intro D hD
    have he : D = H := by simpa using hD
    subst D
    exact ⟨by simpa using hsize, hH⟩
  | @insert x B hx ih =>
    have hx0 : x ≠ 0 := fun h => hB (by simp [h])
    have hxH : x ∉ H := fun hxH => Finset.disjoint_left.mp hHB hxH (by simp)
    have hHB' : Disjoint H B := hHB.mono_right (Finset.subset_insert _ _)
    have hB' : 0 ∉ B := fun h => hB (Finset.mem_insert_of_mem h)
    have hs : 2 * (2 ^ B.card * m) ≤ H.card := by
      simpa [Finset.card_insert_of_notMem hx, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hsize
    obtain ⟨U, V, hUV, hdUV, hUc, hVc⟩ := split_large_finset H (2 ^ B.card * m) hs
    have hUH : U ⊆ H := hUV ▸ Finset.subset_union_left
    have hVH : V ⊆ H := hUV ▸ Finset.subset_union_right
    have hD : AddDissociated (↑(U ∪ V) : Set G) := hUV.symm ▸ hH
    have hmin : m ≤ 2 ^ B.card * m := Nat.le_mul_of_pos_left m (Nat.pow_pos (by omega))
    have step (U V : Finset G) (hUV : U ∪ V = H) (hdUV : Disjoint U V)
        (hUc : 2 ^ B.card * m ≤ U.card) (hVc : m ≤ V.card)
        (hDU : AddDissociated (↑(insert x U) : Set G))
        (hDV : AddDissociated (V : Set G)) :
        ∃ blocks : List (Finset G), blocks ≠ [] ∧ blocks.Pairwise Disjoint ∧
          (∀ D ∈ blocks, m ≤ D.card ∧ AddDissociated (D : Set G)) ∧
          blocks.toFinset.biUnion id = H ∪ insert x B := by
      have hUH : U ⊆ H := hUV ▸ Finset.subset_union_left
      have hVH : V ⊆ H := hUV ▸ Finset.subset_union_right
      have hdis : Disjoint (insert x U) B := Finset.disjoint_insert_left.mpr
        ⟨hx, hHB'.mono_left hUH⟩
      obtain ⟨blocks, hbn, hbp, hb, he⟩ := ih (insert x U) hDU hdis hB'
        (hUc.trans (Finset.card_le_card (Finset.subset_insert _ _)))
      refine ⟨V :: blocks, by simp, ?_, ?_, ?_⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_, hbp⟩
        intro D hD
        apply Finset.disjoint_left.mpr
        intro z hzV hzD
        have hz : z ∈ (insert x U) ∪ B := by
          rw [← he]
          exact Finset.mem_biUnion.mpr ⟨D, List.mem_toFinset.mpr hD, hzD⟩
        rcases Finset.mem_union.mp hz with hz | hz
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hxH (hVH hzV)
          · exact Finset.disjoint_left.mp hdUV hz hzV
        · exact Finset.disjoint_left.mp hHB' (hVH hzV) hz
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD
        · exact ⟨hVc, hDV⟩
        · exact hb D hD
      · simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq, he]
        rw [← hUV]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
    rcases dissociated_absorption U V hdUV hD x hx0 with hU | hV
    · exact step U V hUV hdUV hUc.ge (hmin.trans hVc) hU
        (AddDissociated.subset hVH hH)
    · exact step V U (by rw [Finset.union_comm, hUV]) hdUV.symm hVc (hmin.trans hUc.ge) hV
        (AddDissociated.subset hUH hH)

private lemma end_blocks {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (H : Finset G) (hH : AddDissociated (H : Set G))
    (delta : G) (hdelta : delta ≠ 0) (m : ℕ) (hm : 0 < m) (hsize : 8 * m + 1 ≤ H.card) :
    ∃ F M L : Finset G,
      F ∪ M ∪ L = H ∧ Disjoint F M ∧ Disjoint F L ∧ Disjoint M L ∧
      F.card = m ∧ L.card = m ∧ m ≤ M.card ∧
      AddDissociated (↑(insert delta (F ∪ L)) : Set G) ∧ delta ∉ F ∪ L := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hsmall : 8 * m ≤ (H.erase delta).card := by
    have : H.card - 1 ≤ (H.erase delta).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨U, V, hUV, hdUV, hUc, hVc⟩ := split_large_finset (H.erase delta) (4 * m) (by omega)
  have hUH : U ⊆ H.erase delta := hUV ▸ Finset.subset_union_left
  have hVH : V ⊆ H.erase delta := hUV ▸ Finset.subset_union_right
  have hDH : AddDissociated (↑(U ∪ V) : Set G) :=
    AddDissociated.subset (by rw [hUV]; exact Finset.erase_subset _ _) hH
  have step (S : Finset G) (hSH : S ⊆ H.erase delta) (hSsize : 2 * m ≤ S.card)
      (hSD : AddDissociated (↑(insert delta S) : Set G)) :
      ∃ F M L : Finset G,
        F ∪ M ∪ L = H ∧ Disjoint F M ∧ Disjoint F L ∧ Disjoint M L ∧
        F.card = m ∧ L.card = m ∧ m ≤ M.card ∧
        AddDissociated (↑(insert delta (F ∪ L)) : Set G) ∧ delta ∉ F ∪ L := by
    obtain ⟨F, R, hFR, hdFR, hFc, hRc⟩ := split_large_finset S m hSsize
    obtain ⟨L, hLR, hLc⟩ := Finset.exists_subset_card_eq hRc
    have hFS : F ⊆ S := hFR ▸ Finset.subset_union_left
    have hLS : L ⊆ S := hLR.trans (hFR ▸ Finset.subset_union_right)
    have hdis : Disjoint F L := hdFR.mono_right hLR
    have hsub : F ∪ L ⊆ H := (Finset.union_subset hFS hLS).trans
      (hSH.trans (Finset.erase_subset _ _))
    refine ⟨F, H \ (F ∪ L), L, ?_, ?_, hdis, ?_, hFc, hLc, ?_, ?_, ?_⟩
    · have he := Finset.union_sdiff_of_subset hsub
      rw [← he]
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    · exact Finset.disjoint_left.mpr (fun z hz hzd => (Finset.mem_sdiff.mp hzd).2
        (Finset.mem_union_left _ hz))
    · exact Finset.disjoint_left.mpr (fun z hz hzl => (Finset.mem_sdiff.mp hz).2
        (Finset.mem_union_right _ hzl))
    · rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdis, hFc, hLc]
      omega
    · exact AddDissociated.subset (Finset.insert_subset_insert delta
        (Finset.union_subset hFS hLS)) hSD
    · intro h
      exact Finset.notMem_erase _ _ (hSH ((Finset.union_subset hFS hLS) h))
  rcases dissociated_absorption U V hdUV hDH delta hdelta with hU | hV
  · exact step U hUH (by omega) hU
  · exact step V hVH (by omega) hV

private lemma mem_restrictedPairs {P : Finset ℤ} {x : ℤ} :
    x ∈ MetaMathlibExt.restrictedSumset 2 P ↔ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ a + b = x := by
  classical
  simp only [MetaMathlibExt.restrictedSumset, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨B, ⟨hBP, hBc⟩, hsum⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hBc
    exact ⟨a, hBP (by simp), b, hBP (by simp), hab, by simpa [hab] using hsum⟩
  · rintro ⟨a, ha, b, hb, hab, hsum⟩
    exact ⟨{a, b}, ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
      by simp [hab]⟩, by simpa [hab] using hsum⟩

private lemma restrictedPairs_card (P : Finset ℤ) : 2 * P.card ≤ (MetaMathlibExt.restrictedSumset 2 P).card + 3 := by
  classical
  by_cases hP : P.Nonempty
  · let a := P.min' hP
    let b := P.max' hP
    have ha : a ∈ P := P.min'_mem hP
    have hb : b ∈ P := P.max'_mem hP
    let U := (P.erase a).image (fun x => a + x)
    let V := (P.erase b).image (fun x => b + x)
    have hU : U ⊆ MetaMathlibExt.restrictedSumset 2 P := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact mem_restrictedPairs.mpr ⟨a, ha, x, Finset.mem_of_mem_erase hx,
        (Finset.mem_erase.mp hx).1.symm, rfl⟩
    have hV : V ⊆ MetaMathlibExt.restrictedSumset 2 P := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact mem_restrictedPairs.mpr ⟨b, hb, x, Finset.mem_of_mem_erase hx,
        (Finset.mem_erase.mp hx).1.symm, rfl⟩
    have hIc : (U ∩ V).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      have hh (z : ℤ) (hz : z ∈ U ∩ V) : z = a + b := by
        obtain ⟨hzU, hzV⟩ := Finset.mem_inter.mp hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hzU
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hzV
        have hu' : u ≤ b := P.le_max' _ (Finset.mem_of_mem_erase hu)
        have hv' : a ≤ v := P.min'_le _ (Finset.mem_of_mem_erase hv)
        omega
      intro z hz w hw
      exact (hh z hz).trans (hh w hw).symm
    have hUc : U.card = P.card - 1 := by
      rw [Finset.card_image_of_injective _ (add_right_injective a), Finset.card_erase_of_mem ha]
    have hVc : V.card = P.card - 1 := by
      rw [Finset.card_image_of_injective _ (add_right_injective b), Finset.card_erase_of_mem hb]
    have hsum := Finset.card_union_add_card_inter U V
    have hc := Finset.card_le_card (Finset.union_subset hU hV)
    have hn := Finset.card_pos.mpr hP
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP]
    simp

private lemma finiteProb_not {α : Type*} (s : Finset α) (hs : s.Nonempty) (E : α → Prop) :
    finiteProb s (fun x => ¬ E x) = 1 - finiteProb s E := by
  have hw (x : α) : trueWeight (¬E x) = 1 - trueWeight (E x) := by
    classical
    by_cases h : E x <;> simp [trueWeight, h]
  unfold finiteProb
  rw [Finset.expect_congr rfl (fun x _ => hw x), Finset.expect_sub_distrib,
    Finset.expect_const hs]

private lemma finiteProb_zero_of_none {α : Type*} (s : Finset α) (E : α → Prop)
    (h : ∀ x ∈ s, ¬ E x) : finiteProb s E = 0 := by
  apply Finset.expect_eq_zero
  intro x hx
  exact trueWeight_of_false (h x hx)

private lemma finiteProb_pos {α : Type*} (s : Finset α) (E : α → Prop)
    (h : ∃ x ∈ s, E x) : 0 < finiteProb s E := by
  classical
  rw [finiteProb_eq]
  apply div_pos
  · apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    obtain ⟨x, hx, he⟩ := h
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
  · exact_mod_cast Finset.card_pos.mpr ⟨h.choose, h.choose_spec.1⟩

private lemma pi_probability_as_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (E : (∀ i, X i) → Prop)
    (i : ι) (base : ∀ j, X j) :
    finiteProb Finset.univ E =
      𝔼 y : (∀ j : {j // j ≠ i}, X j),
        finiteProb Finset.univ
          (fun a : X i => E (Function.update ((Equiv.piSplitAt i X).symm (base i, y)) i a)) := by
  classical
  let e := Equiv.piSplitAt i X
  have he : finiteProb Finset.univ E =
      finiteProb ((Finset.univ : Finset (X i)) ×ˢ Finset.univ)
        (fun ab => E (e.symm ab)) := by
    apply finiteProb_equiv _ _ e (by simp)
    intro x _
    simp
  rw [he, finiteProb_product]
  unfold finiteProb
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y hy
  apply Finset.expect_congr rfl
  intro a ha
  apply congrArg trueWeight
  apply congrArg E
  funext j
  by_cases h : j = i
  · subst j
    simp [e, Equiv.piSplitAt_symm_apply]
  · simp [e, Equiv.piSplitAt_symm_apply, h]

private lemma pi_probability_le_of_slices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (E F : (∀ i, X i) → Prop)
    (i : ι) (x₀ : ∀ j, X j) (r : ℝ)
    (h : ∀ x : ∀ j, X j,
      finiteProb Finset.univ (fun a : X i => E (Function.update x i a)) ≤
        r * finiteProb Finset.univ (fun a : X i => F (Function.update x i a))) :
    finiteProb Finset.univ E ≤ r * finiteProb Finset.univ F := by
  rw [pi_probability_as_average E i x₀, pi_probability_as_average F i x₀,
    Finset.mul_expect]
  apply Finset.expect_le_expect
  intro y hy
  exact h _

private lemma local_avoidance_exists {ι J : Type*} [Finite ι] [DecidableEq ι] [Finite J]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (scope : J → Finset ι) (E : J → (∀ i, X i) → Prop)
    (hne : ∀ j, (scope j).Nonempty)
    (hdep : ∀ j x y, (∀ i ∈ scope j, x i = y i) → (E j x ↔ E j y))
    (hlocal : ∀ i x, finiteProb Finset.univ
      (fun a : X i => ∃ j, i ∈ scope j ∧ E j (Function.update x i a)) < 1) :
    ∃ x : ∀ i, X i, ∀ j, ¬ E j x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype J := Fintype.ofFinite J
  let bad : (∀ i, X i) → Finset J := fun x => Finset.univ.filter (fun j => E j x)
  obtain ⟨x, hx, hmin⟩ := (Finset.univ : Finset (∀ i, X i)).exists_min_image
    (fun x => (bad x).card) Finset.univ_nonempty
  refine ⟨x, ?_⟩
  intro j hj
  obtain ⟨i, hij⟩ := hne j
  obtain ⟨a, ha, hgood⟩ := finiteProb_exists Finset.univ
    (fun a : X i => ∃ j, i ∈ scope j ∧ E j (Function.update x i a))
    Finset.univ_nonempty (hlocal i x)
  let y := Function.update x i a
  have he (k : J) (hk : i ∉ scope k) : E k y ↔ E k x := by
    apply hdep
    intro l hl
    have hli : l ≠ i := by intro h; subst l; exact hk hl
    exact Function.update_of_ne hli _ _
  have hsub : bad y ⊆ bad x := by
    intro k hk
    have hkE : E k y := (Finset.mem_filter.mp hk).2
    by_cases hki : i ∈ scope k
    · exact (hgood ⟨k, hki, hkE⟩).elim
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he k hki).mp hkE⟩
  have hproper : bad y ⊂ bad x := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro hh
    have hj' : j ∈ bad y := hh.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact hgood ⟨j, hij, (Finset.mem_filter.mp hj').2⟩
  have hlt := Finset.card_lt_card hproper
  have hle := hmin y (Finset.mem_univ _)
  omega

private lemma local_avoidance_slice {ι J : Type*} [Finite ι] [DecidableEq ι] [Finite J]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (scope : J → Finset ι) (E : J → (∀ i, X i) → Prop)
    (hdep : ∀ j x y, (∀ i ∈ scope j, x i = y i) → (E j x ↔ E j y))
    (hlocal : ∀ i x, finiteProb Finset.univ
      (fun a : X i => ∃ j, i ∈ scope j ∧ E j (Function.update x i a)) ≤ (1 : ℝ) / 2)
    (i : ι) (x : ∀ j, X j) :
    (∀ a : X i, ¬ (∀ j, ¬ E j (Function.update x i a))) ∨
      (1 : ℝ) / 2 ≤ finiteProb Finset.univ
        (fun a : X i => ∀ j, ¬ E j (Function.update x i a)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype J := Fintype.ofFinite J
  by_cases hn : ∃ a : X i, ∀ j, ¬ E j (Function.update x i a)
  · obtain ⟨a₀, ha₀⟩ := hn
    right
    have he (a : X i) :
        (∀ j, ¬ E j (Function.update x i a)) ↔
          ¬ (∃ j, i ∈ scope j ∧ E j (Function.update x i a)) := by
      constructor
      · intro h ⟨j, hj, he⟩
        exact h j he
      · intro h j hj
        by_cases hij : i ∈ scope j
        · exact h ⟨j, hij, hj⟩
        · apply ha₀ j
          apply (hdep j _ _ _).mp hj
          intro l hl
          have hli : l ≠ i := by intro he; subst l; exact hij hl
          simp only [Function.update_of_ne hli]
    rw [finiteProb_congr _ _ _ (fun a _ => he a), finiteProb_not _ Finset.univ_nonempty]
    have := hlocal i x
    linarith
  · exact Or.inl (fun a h => hn ⟨a, h⟩)

private lemma locally_conditioned_bound {ι J : Type*} [Fintype ι] [DecidableEq ι] [Finite J]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (scope : J → Finset ι) (E : J → (∀ i, X i) → Prop)
    (hdep : ∀ j x y, (∀ i ∈ scope j, x i = y i) → (E j x ↔ E j y))
    (hlocal : ∀ i x, finiteProb Finset.univ
      (fun a : X i => ∃ j, i ∈ scope j ∧ E j (Function.update x i a)) ≤ (1 : ℝ) / 2)
    (F : (∀ i, X i) → Prop) (i : ι) (r : ℝ) (hr : 0 ≤ r)
    (hF : ∀ x : ∀ j, X j,
      finiteProb Finset.univ (fun a : X i => F (Function.update x i a)) ≤ r)
    (hgood : ∃ x : ∀ j, X j, ∀ j, ¬ E j x) :
    finiteProb (@Finset.filter (∀ i, X i) (fun x => ∀ j, ¬ E j x)
      (fun _ => Classical.propDecidable _) Finset.univ) F ≤ 2 * r := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let G := fun x : ∀ i, X i => ∀ j, ¬ E j x
  have hp : 0 < finiteProb Finset.univ G := finiteProb_pos _ _
    (by obtain ⟨x, hx⟩ := hgood; exact ⟨x, Finset.mem_univ _, hx⟩)
  have hs : finiteProb Finset.univ (fun x => G x ∧ F x) ≤
      (2 * r) * finiteProb Finset.univ G := by
    apply pi_probability_le_of_slices _ G i (Classical.choose hgood) (2 * r)
    intro x
    rcases local_avoidance_slice scope E hdep hlocal i x with hz | hl
    · have hnone : finiteProb Finset.univ (fun a : X i => G (Function.update x i a) ∧
          F (Function.update x i a)) = 0 := finiteProb_zero_of_none _ _ (fun a _ h => hz a h.1)
      rw [hnone]
      exact mul_nonneg (by positivity) (finiteProb_nonneg _ _)
    · have hle := (finiteProb_and_le Finset.univ
        (fun a : X i => G (Function.update x i a))
        (fun a : X i => F (Function.update x i a))).trans (hF x)
      nlinarith
  rw [← finiteProb_condition Finset.univ G F] at hs
  have he : (Finset.univ.filter G) = @Finset.filter (∀ i, X i) (fun x => ∀ j, ¬ E j x)
      (fun _ => Classical.propDecidable _) Finset.univ := by
    ext x
    simp [G]
  rw [he] at hs
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa [mul_comm] using hs)

private lemma choose_le_choose_in_middle {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n - a) :
    n.choose a ≤ n.choose b := by
  have hmon : ∀ b, a ≤ b → b ≤ n / 2 → n.choose a ≤ n.choose b := by
    intro b hab hbn
    induction hab with
    | refl => rfl
    | @step b hab ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hb : b ≤ n / 2
  · exact hmon b hab hb
  · have hle : b ≤ n := by omega
    rw [← Nat.choose_symm hle]
    apply hmon
    · omega
    · omega

private lemma choose_ge_two_power (n k : ℕ) (hk : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hn : 0 < n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.choose_succ_succ, pow_succ]
    have h1 := ih m (by omega)
    have h2 : m.choose k ≤ m.choose (k + 1) := choose_le_choose_in_middle
      (by omega) (by omega)
    change 2 ^ k * 2 ≤ m.choose k + m.choose (k + 1)
    omega

private lemma sum_reciprocal_choose (n K : ℕ) (hK : 1 ≤ K) (hsmall : 4 * K ≤ n) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / n.choose k) ≤ 2 / n := by
  have hratio : ∀ k, 1 ≤ k → k + 1 ≤ K →
      (1 : ℝ) / n.choose (k + 1) ≤ ((1 : ℝ) / n.choose k) / 2 := by
    intro k hk hkK
    have hrec := Nat.choose_succ_right_eq n k
    have hck : 0 < n.choose k := Nat.choose_pos (by omega)
    have hcs : 0 < n.choose (k + 1) := Nat.choose_pos (by omega)
    have hmul : 2 * (k + 1) ≤ n - k := by omega
    have hg : 2 * n.choose k ≤ n.choose (k + 1) := by
      apply Nat.le_of_mul_le_mul_right (c := k + 1) _ (by omega)
      rw [hrec]
      nlinarith
    have hc' : (0 : ℝ) < n.choose k := by exact_mod_cast hck
    have hs' : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast hcs
    have hg' : 2 * (n.choose k : ℝ) ≤ n.choose (k + 1) := by exact_mod_cast hg
    apply (div_le_iff₀ hs').mpr
    field_simp
    nlinarith
  have hind : ∀ j, 1 ≤ j → j ≤ K →
      (∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / n.choose k) + (1 : ℝ) / n.choose j ≤ 2 / n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro h
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_one_right]
      ring_nf
      rfl
    | succ j hj ih =>
      intro hjs
      have hi := ih (by omega)
      have hr := hratio j hj hjs
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith
  have hi := hind K hK (by omega)
  have hn : 0 ≤ (1 : ℝ) / n.choose K := by positivity
  linarith

private noncomputable def subsetWeight {G : Type*} [AddCommGroup G]
    (D : Finset G) (K : ℕ) (x : G) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    finiteProb (D.powersetCard k) (fun B => B.sum id = x)

private lemma subsetWeight_nonneg {G : Type*} [AddCommGroup G]
    (D : Finset G) (K : ℕ) (x : G) : 0 ≤ subsetWeight D K x := by
  apply Finset.sum_nonneg
  intro k hk
  exact finiteProb_nonneg _ _

private lemma dissociated_sum_injective {G : Type*} [AddCommGroup G]
    (D : Finset G) (hD : AddDissociated (D : Set G)) {B C : Finset G}
    (hB : B ⊆ D) (hC : C ⊆ D) (h : B.sum id = C.sum id) : B = C := by
  classical
  exact hD hB hC h

private lemma subsetWeight_le {G : Type*} [AddCommGroup G]
    (D : Finset G) (hD : AddDissociated (D : Set G)) (K : ℕ)
    (hK : 1 ≤ K) (hsmall : 4 * K ≤ D.card) (x : G) :
    subsetWeight D K x ≤ 2 / D.card := by
  classical
  calc
    subsetWeight D K x ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / D.card.choose k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [finiteProb_eq, Finset.card_powersetCard]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hcard : ((D.powersetCard k).filter (fun B => B.sum id = x)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro B hB C hC
        apply dissociated_sum_injective D hD
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).1
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).1
        exact (Finset.mem_filter.mp hB).2.trans (Finset.mem_filter.mp hC).2.symm
      exact_mod_cast hcard
    _ ≤ _ := sum_reciprocal_choose D.card K hK hsmall

private lemma subsetWeight_total {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Finset G) (K : ℕ) : (∑ x : G, subsetWeight D K x) ≤ K := by
  unfold subsetWeight
  rw [Finset.sum_comm]
  calc
    (∑ k ∈ Finset.Icc 1 K, ∑ x : G, finiteProb (D.powersetCard k) (fun B => B.sum id = x))
      ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [finiteProb_partition (D.powersetCard k) Finset.univ (fun B => B.sum id)
          (fun _ _ => Finset.mem_univ _)]
        split_ifs <;> norm_num
    _ = _ := by simp

private lemma sum_probability_equals_weight {α G : Type*} [Finite G]
    (s : Finset α) (f : α → G) (T : Finset G) :
    finiteProb s (fun x => f x ∈ T) = ∑ y ∈ T, finiteProb s (fun x => f x = y) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  unfold finiteProb
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x hx
  by_cases hf : f x ∈ T
  · rw [trueWeight_of_true hf, Finset.sum_eq_single (f x)]
    · exact (trueWeight_of_true rfl).symm
    · intro y hy hyne
      exact trueWeight_of_false hyne.symm
    · exact fun h => (h hf).elim
  · rw [trueWeight_of_false hf]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    apply trueWeight_of_false
    intro he
    exact hf (he.symm ▸ hy)

private lemma union_prefix_probability {G : Type*} [AddCommGroup G] [Finite G]
    (D : Finset G) (K : ℕ) (T : Finset G) :
    (∑ k ∈ Finset.Icc 1 K, finiteProb (D.powersetCard k) (fun B => B.sum id ∈ T)) =
      ∑ x ∈ T, subsetWeight D K x := by
  classical
  let : Fintype G := Fintype.ofFinite G
  simp_rw [sum_probability_equals_weight]
  exact Finset.sum_comm

private lemma choose_positive_pair (P : Finset ℤ) (T : Finset ℤ) (d : ℤ)
    (h : T.card + 3 < 2 * P.card) :
    ∃ B ⊆ P, B.card = 2 ∧ d + B.sum id ∉ T := by
  classical
  let U := T.image (fun t => t - d)
  have hU : U.card ≤ T.card := Finset.card_image_le
  have hS := restrictedPairs_card P
  have hsize : U.card < (MetaMathlibExt.restrictedSumset 2 P).card := by omega
  obtain ⟨z, hz, hzU⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  obtain ⟨a, ha, b, hb, hab, hsum⟩ := mem_restrictedPairs.mp hz
  refine ⟨{a, b}, Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
    by simp [hab], ?_⟩
  intro ht
  apply hzU
  have he : d + ({a, b} : Finset ℤ).sum id - d = z := by simp [hab]; omega
  exact Finset.mem_image.mpr ⟨_, ht, he⟩

private lemma signed_adjustment (P Q : Finset ℤ) (d : ℤ)
    (_hP : ∀ x ∈ P, 0 < x) (_hQ : ∀ x ∈ Q, 0 < x)
    (hlarge : 20 ≤ P.card) (hPQ : Q.card ≤ P.card) :
    ∃ Bp ⊆ P, ∃ Bq ⊆ Q, Bp.card = 2 ∧ Bq.card ≤ 9 ∧
      let P' := P \ Bp
      let Q' := Q \ Bq
      let d' := d + Bp.sum id - Bq.sum id
      P'.Nonempty ∧ d' ≠ 0 ∧ -d' ∉ P' ∧ d' ∉ Q' ∧
      (Q'.Nonempty → d' ≠ -P'.sum id) ∧ d' ≠ Q'.sum id := by
  classical
  by_cases hsmall : Q.card < 10
  · let T := insert 0 (P.image (fun x => -x))
    have hT : T.card + 3 < 2 * P.card := by
      have hcard : T.card ≤ P.card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      omega
    obtain ⟨Bp, hBp, hBpc, hav⟩ := choose_positive_pair P T (d - Q.sum id) hT
    refine ⟨Bp, hBp, Q, Finset.Subset.refl _, hBpc, by omega, ?_⟩
    dsimp only
    have hne : (P \ Bp).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hBp, hBpc]
      omega
    have hd0 : d + Bp.sum id - Q.sum id ≠ 0 := by
      intro h
      apply hav
      have he : d - Q.sum id + Bp.sum id = 0 := by omega
      exact Finset.mem_insert.mpr (Or.inl he)
    have hdP : -(d + Bp.sum id - Q.sum id) ∉ P \ Bp := by
      intro h
      apply hav
      apply Finset.mem_insert.mpr
      right
      refine Finset.mem_image.mpr ⟨_, (Finset.mem_sdiff.mp h).1, ?_⟩
      omega
    exact ⟨hne, hd0, hdP, by simp, by simp, by simpa using hd0⟩
  · obtain ⟨B₀, hB₀, hB₀c⟩ := Finset.exists_subset_card_eq (show 5 ≤ Q.card by omega)
    let Q₀ := Q \ B₀
    have hQ₀c : Q₀.card = Q.card - 5 := by rw [Finset.card_sdiff_of_subset hB₀, hB₀c]
    have hQ₀n : (Q₀.erase (d - B₀.sum id + P.sum id)).Nonempty := by
      apply Finset.card_pos.mp
      have he : Q₀.card - 1 ≤ (Q₀.erase (d - B₀.sum id + P.sum id)).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨q, hq⟩ := hQ₀n
    have hqQ₀ : q ∈ Q₀ := Finset.mem_of_mem_erase hq
    have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hqQ₀).1
    have hqB : q ∉ B₀ := (Finset.mem_sdiff.mp hqQ₀).2
    let Bq := insert q B₀
    let Q' := Q \ Bq
    let d₀ := d - Bq.sum id
    have hBq : Bq ⊆ Q := Finset.insert_subset_iff.mpr ⟨hqQ, hB₀⟩
    have hBqc : Bq.card = 6 := by simp [Bq, hqB, hB₀c]
    have hQ'c : Q'.card = Q.card - 6 := by rw [Finset.card_sdiff_of_subset hBq, hBqc]
    have hd₀ : d₀ + P.sum id ≠ 0 := by
      dsimp [d₀, Bq]
      rw [Finset.sum_insert hqB]
      have := (Finset.mem_erase.mp hq).1
      change d - (q + B₀.sum id) + P.sum id ≠ 0
      omega
    let T := ({0, Q'.sum id} ∪ (P.image (fun x => -x))) ∪ Q'
    have hTc : T.card ≤ 2 + P.card + Q'.card := by
      calc
        T.card ≤ ({0, Q'.sum id} ∪ (P.image (fun x => -x))).card + Q'.card :=
          Finset.card_union_le _ _
        _ ≤ ({0, Q'.sum id} : Finset ℤ).card + (P.image (fun x => -x)).card + Q'.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add Finset.card_le_two Finset.card_image_le) _
    obtain ⟨Bp, hBp, hBpc, hav⟩ := choose_positive_pair P T d₀ (by omega)
    refine ⟨Bp, hBp, Bq, hBq, hBpc, by omega, ?_⟩
    dsimp only
    have hne : (P \ Bp).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hBp, hBpc]
      omega
    have he : d + Bp.sum id - Bq.sum id = d₀ + Bp.sum id := by dsimp [d₀]; omega
    rw [he]
    have hd0 : d₀ + Bp.sum id ≠ 0 := by
      intro h
      apply hav
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl h)))
    have hdP : -(d₀ + Bp.sum id) ∉ P \ Bp := by
      intro h
      apply hav
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_, (Finset.mem_sdiff.mp h).1, neg_neg _⟩
    have hdQ : d₀ + Bp.sum id ∉ Q \ Bq := by
      intro h
      exact hav (Finset.mem_union_right _ h)
    have hdsumP : d₀ + Bp.sum id ≠ -(P \ Bp).sum id := by
      rw [Finset.sum_sdiff_eq_sub hBp]
      change d₀ + Bp.sum id ≠ -(P.sum id - Bp.sum id)
      intro heq
      apply hd₀
      omega
    have hdsumQ : d₀ + Bp.sum id ≠ (Q \ Bq).sum id := by
      intro h
      apply hav
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
    exact ⟨hne, hd0, hdP, hdQ, fun _ => hdsumP, hdsumQ⟩

private lemma sum_abs_removed (P Q Bp Bq : Finset ℤ) (hBp : Bp ⊆ P) (hBq : Bq ⊆ Q)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x) (d : ℤ) :
    |d + Bp.sum id - Bq.sum id| + (P \ Bp).sum id + (Q \ Bq).sum id ≤
      |d| + P.sum id + Q.sum id := by
  have hp0 := positive_finset_sum_nonneg Bp (fun x hx => hP x (hBp hx))
  have hq0 := positive_finset_sum_nonneg Bq (fun x hx => hQ x (hBq hx))
  have hadd : |d + Bp.sum id| ≤ |d| + |Bp.sum id| := abs_add_le d (Bp.sum id)
  have hsub : |d + Bp.sum id - Bq.sum id| ≤ |d + Bp.sum id| + |Bq.sum id| :=
    abs_sub (d + Bp.sum id) (Bq.sum id)
  rw [abs_of_nonneg hp0] at hadd
  rw [abs_of_nonneg hq0] at hsub
  have habs : |d + Bp.sum id - Bq.sum id| ≤ |d| + Bp.sum id + Bq.sum id := by
    omega
  rw [Finset.sum_sdiff_eq_sub hBp, Finset.sum_sdiff_eq_sub hBq]
  change |d + Bp.sum id - Bq.sum id| + (P.sum id - Bp.sum id) + (Q.sum id - Bq.sum id) ≤ _
  omega

private lemma local_and_global_avoidance {ι J K : Type*} [Finite ι] [DecidableEq ι]
    [Finite J] [Fintype K] {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (scope : J → Finset ι) (E : J → (∀ i, X i) → Prop)
    (hne : ∀ j, (scope j).Nonempty)
    (hdep : ∀ j x y, (∀ i ∈ scope j, x i = y i) → (E j x ↔ E j y))
    (hlocal : ∀ i x, finiteProb Finset.univ
      (fun a : X i => ∃ j, i ∈ scope j ∧ E j (Function.update x i a)) ≤ (1 : ℝ) / 2)
    (F : K → (∀ i, X i) → Prop) (r : K → ℝ) (hr : ∀ k, 0 ≤ r k)
    (hF : ∀ k, ∃ i : ι, ∀ x : ∀ j, X j,
      finiteProb Finset.univ (fun a : X i => F k (Function.update x i a)) ≤ r k)
    (hsmall : 2 * ∑ k, r k < 1) :
    ∃ x : ∀ i, X i, (∀ j, ¬ E j x) ∧ ∀ k, ¬ F k x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype J := Fintype.ofFinite J
  have hgood : ∃ x : ∀ i, X i, ∀ j, ¬ E j x :=
    local_avoidance_exists scope E hne hdep (fun i x => (hlocal i x).trans_lt (by norm_num))
  let S := Finset.univ.filter (fun x : ∀ i, X i => ∀ j, ¬ E j x)
  have hSn : S.Nonempty := by
    obtain ⟨x, hx⟩ := hgood
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hglobal : ∀ k, finiteProb S (F k) ≤ 2 * r k := by
    intro k
    obtain ⟨i, hi⟩ := hF k
    have hh := locally_conditioned_bound scope E hdep hlocal (F k) i (r k) (hr k) hi hgood
    have he : @Finset.filter (∀ i, X i) (fun x => ∀ j, ¬ E j x)
        (fun _ => Classical.propDecidable _) Finset.univ = S := by
      ext x
      simp [S]
    rw [he] at hh
    exact hh
  have hfail : finiteProb S (fun x => ∃ k, F k x) < 1 := by
    have hbound : finiteProb S (fun x => ∃ k, F k x) ≤ ∑ k, finiteProb S (F k) := by
      simpa only [Finset.mem_univ, true_and] using finiteProb_union_le S Finset.univ F
    calc
      _ ≤ ∑ k, finiteProb S (F k) := hbound
      _ ≤ ∑ k, 2 * r k := Finset.sum_le_sum (fun k _ => hglobal k)
      _ = 2 * ∑ k, r k := (Finset.mul_sum _ _ _).symm
      _ < 1 := hsmall
  obtain ⟨x, hx, hxf⟩ := finiteProb_exists S _ hSn hfail
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun k hk => hxf ⟨k, hk⟩⟩

private def slotPrefix {n : ℕ} (i : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j => j.val < i)

private lemma mem_slotPrefix {n i : ℕ} (j : Fin n) : j ∈ slotPrefix i ↔ j.val < i := by
  simp [slotPrefix]

private lemma card_slotPrefix {n i : ℕ} (hi : i ≤ n) : (slotPrefix (n := n) i).card = i := by
  by_cases h : i < n
  · have he : slotPrefix (n := n) i = Finset.Iio (⟨i, h⟩ : Fin n) := by
      ext j
      simp [slotPrefix, Fin.lt_def]
    rw [he, Fin.card_Iio]
  · have hin : i = n := by omega
    subst i
    have he : slotPrefix (n := n) n = Finset.univ := by
      ext j
      simp [slotPrefix]
    simp [he]

private lemma slotPrefix_mono {n : ℕ} {i j : ℕ} (h : i ≤ j) :
    slotPrefix (n := n) i ⊆ slotPrefix j := by
  intro k hk
  exact (mem_slotPrefix k).mpr (((mem_slotPrefix k).mp hk).trans_le h)

private lemma sum_ofFn_take {G : Type*} [AddCommMonoid G] {n : ℕ} (f : Fin n → G) (i : ℕ)
    (hi : i ≤ n) : ((List.ofFn f).take i).sum = ∑ j ∈ slotPrefix i, f j := by
  induction i with
  | zero => simp [slotPrefix]
  | succ i ih =>
    have hin : i < n := by omega
    have hilen : i < (List.ofFn f).length := by simpa using hin
    rw [List.sum_take_succ _ _ hilen, ih (by omega), List.getElem_ofFn]
    have hs : slotPrefix (n := n) (i + 1) = insert ⟨i, hin⟩ (slotPrefix i) := by
      ext j
      simp only [mem_slotPrefix, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hs, Finset.sum_insert (by simp [slotPrefix])]
    exact add_comm _ _

private lemma foldl_add_eq_sum {G : Type*} [AddMonoid G] (l : List G) (a : G) :
    l.foldl (fun x y => x + y) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

private lemma valid_list_of_nonzero_intervals {G : Type*} [AddCommGroup G] {l : List G}
    (h : ∀ i j : ℕ, 0 < i → i < j → j ≤ l.length →
      (l.take j).sum - (l.take i).sum ≠ 0) :
    (l.scanl (fun x y => x + y) 0).tail.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j he
  apply Fin.ext
  have hi : i.val < l.length := by simpa using i.isLt
  have hj : j.val < l.length := by simpa using j.isLt
  have hsum : (l.take (i.val + 1)).sum = (l.take (j.val + 1)).sum := by
    simpa only [List.get_eq_getElem, List.getElem_tail, List.getElem_scanl,
      foldl_add_eq_sum, zero_add] using he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact h _ _ (by omega) (by omega) (by omega) (sub_eq_zero.mpr hsum.symm)
  · exact h _ _ (by omega) (by omega) (by omega) (sub_eq_zero.mpr hsum)

private lemma indexed_interval_sum {ι G : Type*}
    [AddCommMonoid G] (S : Finset ι) (f : ι → G) :
    ∑ i ∈ S, f i = ∑ i : S, f i := by
  classical
  exact (Finset.sum_attach S f).symm

private lemma sum_reindex_permutation {α G : Type*} [Fintype α]
    [AddCommMonoid G] (f : α → G) (e : Equiv.Perm α) :
    (∑ a, f (e a)) = ∑ a, f a := by
  classical
  exact Equiv.sum_comp e f

private noncomputable def blockPermute {s n : ℕ} (C : Fin n → Fin s)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) : Equiv.Perm (Fin n) :=
  (Equiv.sigmaFiberEquiv C).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv C))

private lemma blockPermute_apply {s n : ℕ} (C : Fin n → Fin s)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (i : Fin n) :
    blockPermute C e i = (e (C i) ⟨i, rfl⟩).val := rfl

private lemma blockPermute_apply_fiber {s n : ℕ} (C : Fin n → Fin s)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (b : Fin s)
    (i : {i : Fin n // C i = b}) :
    blockPermute C e i = (e b i).val := by
  obtain ⟨i, hi⟩ := i
  subst b
  rfl

private lemma blockPermute_color {s n : ℕ} (C : Fin n → Fin s)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (i : Fin n) :
    C (blockPermute C e i) = C i := (e (C i) ⟨i, rfl⟩).property

private def fiberPart {s n : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s) :
    Finset {i : Fin n // C i = b} := Finset.univ.filter (fun i => i.val ∈ S)

private lemma sum_fiberPart {s n : ℕ} {G : Type*} [AddCommMonoid G]
    (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s) (f : Fin n → G) :
    (∑ i ∈ S.filter (fun i => C i = b), f i) = ∑ i ∈ fiberPart C S b, f i := by
  classical
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.property⟩
  · intro i hi j hj he
    exact Subtype.ext he
  · intro i hi
    obtain ⟨hiS, hiC⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i, hiC⟩, by simp [fiberPart, hiS], rfl⟩
  · intro i hi
    rfl

private lemma sum_blockPermute_split {s n : ℕ} {G : Type*} [AddCommMonoid G]
    (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s) (f : Fin n → G)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) :
    (∑ i ∈ S, f (blockPermute C e i)) =
      (∑ i ∈ fiberPart C S b, f (e b i)) +
        (∑ i ∈ S.filter (fun i => C i ≠ b), f (blockPermute C e i)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun i => C i = b)
    (fun i => f (blockPermute C e i))
  rw [sum_fiberPart C S b] at hsplit
  simp only [blockPermute_apply_fiber] at hsplit
  exact hsplit.symm

private lemma blockPermute_update_other {s n : ℕ} (C : Fin n → Fin s)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (b : Fin s)
    (a : Equiv.Perm {i : Fin n // C i = b}) (i : Fin n) (hi : C i ≠ b) :
    blockPermute C (Function.update e b a) i = blockPermute C e i := by
  rw [blockPermute_apply, blockPermute_apply, Function.update_of_ne hi]

private lemma sum_blockPermute_slice_probability {s n : ℕ} {G : Type*} [AddCommGroup G]
     (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s)
    (f : Fin n ↪ G)
    (hD : AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (x : G) :
    finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      (∑ i ∈ S, f (blockPermute C (Function.update e b a) i)) = x) ≤
      1 / ((Fintype.card {i : Fin n // C i = b}).choose (fiberPart C S b).card : ℝ) := by
  classical
  let z := ∑ i ∈ S.filter (fun i => C i ≠ b), f (blockPermute C e i)
  have he (a : Equiv.Perm {i : Fin n // C i = b}) :
      (∑ i ∈ S, f (blockPermute C (Function.update e b a) i)) =
        (∑ i ∈ fiberPart C S b, f (a i)) + z := by
    rw [sum_blockPermute_split C S b f, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [blockPermute_update_other C e b a i (Finset.mem_filter.mp hi).2]
  have hh := dissociated_permutation_sum_bound
    (⟨fun i : {i : Fin n // C i = b} => f i,
      f.injective.comp Subtype.val_injective⟩ : {i : Fin n // C i = b} ↪ G)
    hD (fiberPart C S b) (x - z)
  have hcon : finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      (∑ i ∈ S, f (blockPermute C (Function.update e b a) i)) = x) =
        finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
          (∑ i ∈ fiberPart C S b, f (a i)) = x - z) := by
    apply finiteProb_congr
    intro a ha
    rw [he, eq_sub_iff_add_eq]
  exact hcon.trans_le hh

private lemma finite_weight_pullback {α β : Type*} [Fintype β]
    (S : Finset α) (f : α → β) (hf : Set.InjOn f S) (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ S, w (f x)) ≤ ∑ y : β, w y := by
  classical
  rw [← Finset.sum_image hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun y _ _ => hw y)

private def pieceSet {n : ℕ} (L : Fin n → ℕ) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => L i = t)

private def originalSet {n s : ℕ} (C : Fin n → Fin s) (b : Fin s) : Finset (Fin n) :=
  Finset.univ.filter (fun i => C i = b)

private def intervalMask (n i j : ℕ) : Finset (Fin n) := slotPrefix j \ slotPrefix i

private def convexMask {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → z ∈ S

private lemma intervalMask_mem {n i j : ℕ} (x : Fin n) :
    x ∈ intervalMask n i j ↔ i ≤ x.val ∧ x.val < j := by
  simp only [intervalMask, Finset.mem_sdiff, mem_slotPrefix]
  omega

private lemma intervalMask_convex (n i j : ℕ) : convexMask (intervalMask n i j) := by
  intro x hx y hy z hxz hzy
  rw [intervalMask_mem] at hx hy ⊢
  exact ⟨hx.1.trans (show x.val ≤ z.val from hxz),
    (show z.val ≤ y.val from hzy).trans_lt hy.2⟩

private lemma label_lt_implies_lt {n : ℕ} (L : Fin n → ℕ) (hL : Monotone L)
    {x y : Fin n} (h : L x < L y) : x < y := by
  by_contra hn
  have hyx : y ≤ x := le_of_not_gt hn
  exact (not_le_of_gt h) (hL hyx)

private lemma whole_piece_between {n : ℕ} (L : Fin n → ℕ) (hL : Monotone L)
    (S : Finset (Fin n)) (hS : convexMask S) (a b t : ℕ)
    (ha : (S ∩ pieceSet L a).Nonempty) (hb : (S ∩ pieceSet L b).Nonempty)
    (hat : a < t) (htb : t < b) : pieceSet L t ⊆ S := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hxS := (Finset.mem_inter.mp hx).1
  have hyS := (Finset.mem_inter.mp hy).1
  have hxL : L x = a := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hyL : L y = b := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  intro z hz
  have hzL : L z = t := (Finset.mem_filter.mp hz).2
  exact hS x hxS y hyS z
    (label_lt_implies_lt L hL (by omega)).le (label_lt_implies_lt L hL (by omega)).le

private lemma piece_subset_original {n s : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (b : Fin s) : pieceSet L b.val ⊆ originalSet C b ∧
      pieceSet L (b.val + s) ⊆ originalSet C b := by
  constructor <;> intro i hi <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _, ?_⟩
  · exact (hc i b).mpr (Or.inl (Finset.mem_filter.mp hi).2)
  · exact (hc i b).mpr (Or.inr (Finset.mem_filter.mp hi).2)

private lemma nearfull_meets_piece {n s K : ℕ} (C : Fin n → Fin s) (S P : Finset (Fin n))
    (b : Fin s) (hP : P ⊆ originalSet C b) (hPc : K ≤ P.card)
    (hnear : (originalSet C b \ S).card < K) : (S ∩ P).Nonempty := by
  by_contra h
  have hdis : Disjoint S P := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp h)
  have hsub : P ⊆ originalSet C b \ S := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hP hi, fun hs => Finset.disjoint_left.mp hdis hs hi⟩
  have := Finset.card_le_card hsub
  omega

private lemma full_piece_forces_nearfull {n s K : ℕ} (C : Fin n → Fin s) (S P : Finset (Fin n))
    (b : Fin s) (hP : P ⊆ originalSet C b) (hPc : K ≤ P.card) (hPS : P ⊆ S)
    (hno : (S ∩ originalSet C b).card < K ∨ (originalSet C b \ S).card < K) :
    (originalSet C b \ S).card < K := by
  rcases hno with hsmall | hnear
  · have hc := Finset.card_le_card (Finset.subset_inter hPS hP)
    omega
  · exact hnear

private lemma all_nearfull_of_one {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hL : Monotone L) (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (S : Finset (Fin n)) (hS : convexMask S)
    (hno : ∀ b, (S ∩ originalSet C b).card < K ∨ (originalSet C b \ S).card < K)
    (c : Fin s) (hnear : (originalSet C c \ S).card < K) :
    ∀ b : Fin s, (originalSet C b \ S).card < K := by
  have hp := piece_subset_original L C hc c
  have hfirst : (S ∩ pieceSet L c.val).Nonempty :=
    nearfull_meets_piece C S _ c hp.1 (hpieces _ (by omega)) hnear
  have hsecond : (S ∩ pieceSet L (c.val + s)).Nonempty :=
    nearfull_meets_piece C S _ c hp.2 (hpieces _ (by omega)) hnear
  intro b
  rcases lt_trichotomy b c with hbc | rfl | hcb
  · have hp := piece_subset_original L C hc b
    apply full_piece_forces_nearfull C S _ b hp.2 (hpieces _ (by omega)) _ (hno b)
    exact whole_piece_between L hL S hS c.val (c.val + s) (b.val + s) hfirst hsecond
      (by omega) (by exact Nat.add_lt_add_right hbc s)
  · exact hnear
  · have hp := piece_subset_original L C hc b
    apply full_piece_forces_nearfull C S _ b hp.1 (hpieces _ (by omega)) _ (hno b)
    exact whole_piece_between L hL S hS c.val (c.val + s) b.val hfirst hsecond hcb (by omega)

private lemma original_of_piece {n s : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    {t : ℕ} (ht : t < 2 * s) : ∃ b : Fin s, pieceSet L t ⊆ originalSet C b := by
  by_cases h : t < s
  · exact ⟨⟨t, h⟩, (piece_subset_original L C hc ⟨t, h⟩).1⟩
  · have hs : t - s < s := by omega
    refine ⟨⟨t - s, hs⟩, ?_⟩
    have he : t - s + s = t := by omega
    simpa only [he] using (piece_subset_original L C hc ⟨t - s, hs⟩).2

private lemma convex_all_small_two_pieces {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (S : Finset (Fin n)) (hSn : S.Nonempty) (hS : convexMask S)
    (hsmall : ∀ b, (S ∩ originalSet C b).card < K) :
    ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ (∀ i ∈ S, a ≤ i ∧ i ≤ b) ∧ L b ≤ L a + 1 := by
  let a := S.min' hSn
  let b := S.max' hSn
  have ha : a ∈ S := S.min'_mem hSn
  have hb : b ∈ S := S.max'_mem hSn
  refine ⟨a, b, ha, hb, fun i hi => ⟨S.min'_le i hi, S.le_max' i hi⟩, ?_⟩
  by_contra h
  have ht : L a + 1 < 2 * s := by have := hbound b; omega
  have hfull : pieceSet L (L a + 1) ⊆ S :=
    whole_piece_between L hL S hS (L a) (L b) (L a + 1)
      ⟨a, Finset.mem_inter.mpr ⟨ha, by simp [pieceSet]⟩⟩
      ⟨b, Finset.mem_inter.mpr ⟨hb, by simp [pieceSet]⟩⟩ (by omega) (by omega)
  obtain ⟨c, hc'⟩ := original_of_piece L C hc ht
  have hcard := Finset.card_le_card (Finset.subset_inter hfull hc')
  have hh := hsmall c
  have hk := hpieces (L a + 1) ht
  omega

private lemma convex_nearfull_complement_edges {n s K : ℕ} (hs : 0 < s)
    (L : Fin n → ℕ) (C : Fin n → Fin s) (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (S : Finset (Fin n)) (hS : convexMask S)
    (hnear : ∀ b, (originalSet C b \ S).card < K) :
    Finset.univ \ S ⊆ pieceSet L 0 ∪ pieceSet L (2 * s - 1) := by
  let b₀ : Fin s := ⟨0, hs⟩
  let b₁ : Fin s := ⟨s - 1, by omega⟩
  have hp := piece_subset_original L C hc b₀
  have hq := piece_subset_original L C hc b₁
  have hfirst : (S ∩ pieceSet L 0).Nonempty :=
    nearfull_meets_piece C S _ b₀ hp.1 (hpieces _ (by omega)) (hnear b₀)
  have hlast : (S ∩ pieceSet L (2 * s - 1)).Nonempty := by
    have he : b₁.val + s = 2 * s - 1 := by dsimp [b₁]; omega
    rw [← he]
    exact nearfull_meets_piece C S _ b₁ hq.2 (hpieces _ (by omega)) (hnear b₁)
  intro i hi
  have hnS := (Finset.mem_sdiff.mp hi).2
  by_cases h0 : L i = 0
  · exact Finset.mem_union_left _ (by simp [pieceSet, h0])
  by_cases h1 : L i = 2 * s - 1
  · exact Finset.mem_union_right _ (by simp [pieceSet, h1])
  have hsub := whole_piece_between L hL S hS 0 (2 * s - 1) (L i) hfirst hlast
    (by omega) (by have := hbound i; omega)
  exact (hnS (hsub (by simp [pieceSet]))).elim

private def lowerIn {α : Type*} [LE α] (P U : Finset α) : Prop :=
  U ⊆ P ∧ ∀ x ∈ U, ∀ y ∈ P, y ≤ x → y ∈ U

private def upperIn {α : Type*} [LE α] (P U : Finset α) : Prop :=
  U ⊆ P ∧ ∀ x ∈ U, ∀ y ∈ P, x ≤ y → y ∈ U

private lemma lowerIn_nested {α : Type*} [LinearOrder α] {P U V : Finset α}
    (hU : lowerIn P U) (hV : lowerIn P V) : U ⊆ V ∨ V ⊆ U := by
  by_cases hUV : U ⊆ V
  · exact Or.inl hUV
  · obtain ⟨x, hxU, hxV⟩ := Finset.not_subset.mp hUV
    right
    intro y hyV
    have hyx : y ≤ x := by
      by_contra h
      exact hxV (hV.2 y hyV x (hU.1 hxU) (le_of_not_ge h))
    exact hU.2 x hxU y (hV.1 hyV) hyx

private lemma lowerIn_eq_of_card {α : Type*} [LinearOrder α] {P U V : Finset α}
    (hU : lowerIn P U) (hV : lowerIn P V) (hcard : U.card = V.card) : U = V := by
  rcases lowerIn_nested hU hV with h | h
  · exact Finset.eq_of_subset_of_card_le h hcard.ge
  · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm

private lemma upperIn_eq_of_card {α : Type*} [LinearOrder α] {P U V : Finset α}
    (hU : upperIn P U) (hV : upperIn P V) (hcard : U.card = V.card) : U = V :=
  lowerIn_eq_of_card (α := OrderDual α) hU hV hcard

private noncomputable def initialPart {α : Type*} [LinearOrder α] (P : Finset α) (k : ℕ) : Finset α :=
  ((P.sort (· ≤ ·)).take k).toFinset

private lemma initialPart_spec {α : Type*} [LinearOrder α] (P : Finset α) (k : ℕ) (hk : k ≤ P.card) :
    lowerIn P (initialPart P k) ∧ (initialPart P k).card = k := by
  have hs := P.sortedLT_sort
  have hnod := P.sort_nodup (· ≤ ·)
  constructor
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    · intro x hx y hy hyx
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      have hil : i < (P.sort (· ≤ ·)).length := by
        simp only [List.length_take] at hi
        omega
      have hik : i < k := by simp only [List.length_take] at hi; omega
      have hxsort : (P.sort (· ≤ ·))[i] = x := by simpa only [List.getElem_take] using hxi
      obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
      have hji : j ≤ i := by
        by_contra h
        have hij : i < j := by omega
        have hh : (P.sort (· ≤ ·))[i] < (P.sort (· ≤ ·))[j] :=
          hs.getElem_lt_getElem_of_lt hij
        rw [hxsort, hyj] at hh
        exact (not_lt_of_ge hyx) hh
      apply List.mem_toFinset.mpr
      apply List.mem_iff_getElem.mpr
      refine ⟨j, ?_, ?_⟩
      · simp only [List.length_take]
        omega
      · simpa only [List.getElem_take] using hyj
  · unfold initialPart
    rw [List.toFinset_card_of_nodup hnod.take, List.length_take, Finset.length_sort,
      Nat.min_eq_left hk]

private noncomputable def terminalPart {α : Type*} [LinearOrder α] (P : Finset α) (k : ℕ) : Finset α :=
  initialPart (α := OrderDual α) P k

private lemma terminalPart_spec {α : Type*} [LinearOrder α] (P : Finset α) (k : ℕ) (hk : k ≤ P.card) :
    upperIn P (terminalPart P k) ∧ (terminalPart P k).card = k :=
  initialPart_spec (α := OrderDual α) P k hk

private lemma same_label_one_color {n s : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    {a b : Fin n} (h : L a = L b) : C a = C b := by
  have hca := (hc a (C a)).mp rfl
  symm
  apply (hc b (C a)).mpr
  simpa only [h] using hca

private lemma small_two_pieces_parts {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (S : Finset (Fin n)) (hSn : S.Nonempty) (hS : convexMask S)
    (hsmall : ∀ b, (S ∩ originalSet C b).card < K) :
    (∃ b : Fin s, S ⊆ originalSet C b) ∨
      ∃ t u v : ℕ, t + 1 < 2 * s ∧ 0 < u ∧ u < K ∧ 0 < v ∧ v < K ∧
        S = terminalPart (pieceSet L t) u ∪ initialPart (pieceSet L (t + 1)) v := by
  obtain ⟨a, b, ha, hb, hbounds, hab⟩ :=
    convex_all_small_two_pieces L C hL hbound hc hpieces S hSn hS hsmall
  have hable : a ≤ b := (hbounds b hb).1
  by_cases heq : L a = L b
  · left
    refine ⟨C a, ?_⟩
    intro i hi
    have hia : L a ≤ L i := hL (hbounds i hi).1
    have hib : L i ≤ L b := hL (hbounds i hi).2
    have hei : L i = L a := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_label_one_color L C hc hei⟩
  · right
    have heq : L b = L a + 1 := by have := hL hable; omega
    let U := S ∩ pieceSet L (L a)
    let V := S ∩ pieceSet L (L b)
    have hUn : U.Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, by simp [pieceSet]⟩⟩
    have hVn : V.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, by simp [pieceSet]⟩⟩
    have hUsub : U ⊆ originalSet C (C a) := by
      intro i hi
      have hei : L i = L a := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_label_one_color L C hc hei⟩
    have hVsub : V ⊆ originalSet C (C b) := by
      intro i hi
      have hei : L i = L b := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_label_one_color L C hc hei⟩
    have hUc : U.card < K :=
      (Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hUsub)).trans_lt (hsmall (C a))
    have hVc : V.card < K :=
      (Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hVsub)).trans_lt (hsmall (C b))
    have hUupper : upperIn (pieceSet L (L a)) U := by
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro x hx y hy hxy
      have hyL : L y = L a := (Finset.mem_filter.mp hy).2
      have hyb : y ≤ b := (label_lt_implies_lt L hL (by omega : L y < L b)).le
      exact Finset.mem_inter.mpr ⟨hS x (Finset.mem_inter.mp hx).1 b hb y hxy hyb, hy⟩
    have hVlower : lowerIn (pieceSet L (L b)) V := by
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro x hx y hy hyx
      have hyL : L y = L b := (Finset.mem_filter.mp hy).2
      have hay : a ≤ y := (label_lt_implies_lt L hL (by omega : L a < L y)).le
      exact Finset.mem_inter.mpr ⟨hS a ha x (Finset.mem_inter.mp hx).1 y hay hyx, hy⟩
    have hUp : U = terminalPart (pieceSet L (L a)) U.card :=
      upperIn_eq_of_card hUupper (terminalPart_spec _ _ (Finset.card_le_card hUupper.1)).1
        (terminalPart_spec _ _ (Finset.card_le_card hUupper.1)).2.symm
    have hVp : V = initialPart (pieceSet L (L b)) V.card :=
      lowerIn_eq_of_card hVlower (initialPart_spec _ _ (Finset.card_le_card hVlower.1)).1
        (initialPart_spec _ _ (Finset.card_le_card hVlower.1)).2.symm
    have hUV : S = U ∪ V := by
      apply Finset.Subset.antisymm
      · intro i hi
        have hh := hbounds i hi
        have hia := hL hh.1
        have hib := hL hh.2
        have hei : L i = L a ∨ L i = L b := by omega
        rcases hei with hei | hei
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi, by simp [pieceSet, hei]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi, by simp [pieceSet, hei]⟩)
      · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    refine ⟨L a, U.card, V.card, by have := hbound b; omega,
      Finset.card_pos.mpr hUn, hUc, Finset.card_pos.mpr hVn, hVc, ?_⟩
    calc
      S = U ∪ V := hUV
      _ = terminalPart (pieceSet L (L a)) U.card ∪ initialPart (pieceSet L (L b)) V.card :=
        congrArg₂ (fun X Y : Finset (Fin n) => X ∪ Y) hUp hVp
      _ = _ := by rw [heq]

private lemma prefix_small_first_piece {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hL : Monotone L) (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 0 < s) (hpiece : K ≤ (pieceSet L 0).card)
    (S : Finset (Fin n)) (hlower : lowerIn Finset.univ S)
    (hsmall : ∀ b, (S ∩ originalSet C b).card < K) :
    S = initialPart (pieceSet L 0) S.card ∧ S.card < K := by
  have hsub : S ⊆ pieceSet L 0 := by
    intro x hx
    by_contra hn
    have hx0 : 0 < L x := by
      have hn' : L x ≠ 0 := by simpa [pieceSet] using hn
      omega
    have hf : pieceSet L 0 ⊆ S := by
      intro y hy
      have hy0 : L y = 0 := (Finset.mem_filter.mp hy).2
      exact hlower.2 x hx y (Finset.mem_univ _) (label_lt_implies_lt L hL (by omega)).le
    have hp := (piece_subset_original L C hc (⟨0, hs⟩ : Fin s)).1
    have hcard := Finset.card_le_card (Finset.subset_inter hf hp)
    have hh := hsmall ⟨0, hs⟩
    omega
  have hlo : lowerIn (pieceSet L 0) S := ⟨hsub, fun x hx y hy h =>
    hlower.2 x hx y (Finset.mem_univ _) h⟩
  have hcard : S.card < K := by
    have hp := (piece_subset_original L C hc (⟨0, hs⟩ : Fin s)).1
    have hi := Finset.card_le_card (Finset.subset_inter (Finset.Subset.refl S) (hsub.trans hp))
    exact hi.trans_lt (hsmall ⟨0, hs⟩)
  exact ⟨lowerIn_eq_of_card hlo (initialPart_spec _ _ (Finset.card_le_card hsub)).1
    (initialPart_spec _ _ (Finset.card_le_card hsub)).2.symm, hcard⟩

private lemma suffix_small_last_piece {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 0 < s) (hpiece : K ≤ (pieceSet L (2 * s - 1)).card)
    (S : Finset (Fin n)) (hupper : upperIn Finset.univ S)
    (hsmall : ∀ b, (S ∩ originalSet C b).card < K) :
    S = terminalPart (pieceSet L (2 * s - 1)) S.card ∧ S.card < K := by
  have hp : pieceSet L (2 * s - 1) ⊆ originalSet C (⟨s - 1, by omega⟩ : Fin s) := by
    have he : s - 1 + s = 2 * s - 1 := by omega
    simpa only [he] using (piece_subset_original L C hc (⟨s - 1, by omega⟩ : Fin s)).2
  have hsub : S ⊆ pieceSet L (2 * s - 1) := by
    intro x hx
    by_contra hn
    have hx0 : L x < 2 * s - 1 := by
      have hn' : L x ≠ 2 * s - 1 := by simpa [pieceSet] using hn
      have := hbound x
      omega
    have hf : pieceSet L (2 * s - 1) ⊆ S := by
      intro y hy
      have hy0 : L y = 2 * s - 1 := (Finset.mem_filter.mp hy).2
      exact hupper.2 x hx y (Finset.mem_univ _) (label_lt_implies_lt L hL (by omega)).le
    have hcard := Finset.card_le_card (Finset.subset_inter hf hp)
    have hh := hsmall ⟨s - 1, by omega⟩
    omega
  have hlo : upperIn (pieceSet L (2 * s - 1)) S := ⟨hsub, fun x hx y hy h =>
    hupper.2 x hx y (Finset.mem_univ _) h⟩
  have hcard : S.card < K := by
    have hi := Finset.card_le_card (Finset.subset_inter (Finset.Subset.refl S) (hsub.trans hp))
    exact hi.trans_lt (hsmall ⟨s - 1, by omega⟩)
  exact ⟨upperIn_eq_of_card hlo (terminalPart_spec _ _ (Finset.card_le_card hsub)).1
    (terminalPart_spec _ _ (Finset.card_le_card hsub)).2.symm, hcard⟩

private lemma complement_nearfull_is_small {n s K : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n))
    (hnear : ∀ b, (originalSet C b \ S).card < K) :
    ∀ b, ((Finset.univ \ S) ∩ originalSet C b).card < K := by
  intro b
  have he : (Finset.univ \ S) ∩ originalSet C b = originalSet C b \ S := by
    ext i
    simp [and_comm]
  rw [he]
  exact hnear b

private lemma complement_lower_upper {α : Type*} [LinearOrder α] [Fintype α] (S : Finset α)
    (h : lowerIn Finset.univ S) : upperIn Finset.univ (Finset.univ \ S) := by
  refine ⟨Finset.subset_univ _, ?_⟩
  intro x hx y hy hxy
  exact Finset.mem_sdiff.mpr ⟨hy, fun hyS => (Finset.mem_sdiff.mp hx).2
    (h.2 y hyS x (Finset.mem_univ _) hxy)⟩

private lemma complement_upper_lower {α : Type*} [LinearOrder α] [Fintype α] (S : Finset α)
    (h : upperIn Finset.univ S) : lowerIn Finset.univ (Finset.univ \ S) :=
  complement_lower_upper (α := OrderDual α) S h

private lemma slotPrefix_lower {n k : ℕ} : lowerIn (Finset.univ : Finset (Fin n)) (slotPrefix k) := by
  refine ⟨Finset.subset_univ _, ?_⟩
  intro x hx y hy hyx
  exact (mem_slotPrefix y).mpr ((show y.val ≤ x.val from hyx).trans_lt ((mem_slotPrefix x).mp hx))

private lemma interval_end_upper {n k : ℕ} : upperIn (Finset.univ : Finset (Fin n)) (intervalMask n k n) := by
  have he : intervalMask n k n = Finset.univ \ slotPrefix k := by
    ext i
    simp [intervalMask, slotPrefix]
  rw [he]
  exact complement_lower_upper _ slotPrefix_lower

private lemma fiberPart_card {n s : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s) :
    (fiberPart C S b).card = (S ∩ originalSet C b).card := by
  have he : S ∩ originalSet C b = S.filter (fun i => C i = b) := by
    ext i
    simp [originalSet]
  rw [he]
  have hh := sum_fiberPart C S b (fun _ => (1 : ℕ))
  simpa using hh.symm

private lemma original_card {n s : ℕ} (C : Fin n → Fin s) (b : Fin s) :
    (originalSet C b).card = Fintype.card {i : Fin n // C i = b} := by
  simp [originalSet, Fintype.card_subtype]

private lemma medium_card_iff {n s K : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s) :
    (K ≤ (S ∩ originalSet C b).card ∧ K ≤ (originalSet C b \ S).card) ↔
      (K ≤ (fiberPart C S b).card ∧
        (fiberPart C S b).card ≤ Fintype.card {i : Fin n // C i = b} - K) := by
  rw [fiberPart_card, ← original_card]
  have hsum := Finset.card_inter_add_card_sdiff (originalSet C b) S
  rw [Finset.inter_comm] at hsum
  omega

private lemma single_original_sum_nonzero {n s : ℕ} {G : Type*} [AddCommGroup G]
    (C : Fin n → Fin s) (f : Fin n ↪ G) (b : Fin s)
    (hD : AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (S : Finset (Fin n))
    (hSn : S.Nonempty) (hS : S ⊆ originalSet C b) :
    (∑ i ∈ S, f (blockPermute C e i)) ≠ 0 := by
  classical
  let g : Fin n ↪ G := (blockPermute C e).toEmbedding.trans f
  have hsub : (↑(S.map g) : Set G) ⊆ Set.range (fun i : {i : Fin n // C i = b} => f i) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have hiC : C i = b := (Finset.mem_filter.mp (hS hi)).2
    refine ⟨⟨blockPermute C e i, (blockPermute_color C e i).trans hiC⟩, rfl⟩
  have hsd := AddDissociated.subset hsub hD
  have hn : (S.map g).Nonempty := hSn.map
  have hh := dissociated_sum_ne_zero (S.map g) hsd (S.map g) (Finset.Subset.refl _) hn
  simpa [g] using hh

private lemma complement_sum_nonzero {n s : ℕ} {G : Type*} [AddCommGroup G]
    (C : Fin n → Fin s) (f : Fin n ↪ G) (b c : Fin s) (delta : G)
    (hdelta : (∑ i, f i) = delta)
    (hD : AddDissociated (insert delta (Set.range (fun i : {i : Fin n // C i = b} => f i) ∪
      Set.range (fun i : {i : Fin n // C i = c} => f i))))
    (hdnot : ∀ i, C i = b ∨ C i = c → f i ≠ delta)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (S : Finset (Fin n))
    (hcomp : Finset.univ \ S ⊆ originalSet C b ∪ originalSet C c) :
    (∑ i ∈ S, f (blockPermute C e i)) ≠ 0 := by
  classical
  let g : Fin n ↪ G := (blockPermute C e).toEmbedding.trans f
  have hall : (∑ i, f (blockPermute C e i)) = delta :=
    (sum_reindex_permutation f (blockPermute C e)).trans hdelta
  intro hz
  have hcs : ((Finset.univ \ S).map g).sum id = delta := by
    simp only [Finset.sum_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, g, id_eq]
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), hall, hz, sub_zero]
  have hsub : (↑((Finset.univ \ S).map g) : Set G) ⊆
      insert delta (Set.range (fun i : {i : Fin n // C i = b} => f i) ∪
        Set.range (fun i : {i : Fin n // C i = c} => f i)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    right
    rcases Finset.mem_union.mp (hcomp hi) with hib | hic
    · left
      exact ⟨⟨blockPermute C e i, (blockPermute_color C e i).trans
        (Finset.mem_filter.mp hib).2⟩, rfl⟩
    · right
      exact ⟨⟨blockPermute C e i, (blockPermute_color C e i).trans
        (Finset.mem_filter.mp hic).2⟩, rfl⟩
  have he : (Finset.univ \ S).map g = {delta} :=
    hD hsub (by simp) (by simpa using hcs)
  have hmem : delta ∈ (Finset.univ \ S).map g := by rw [he]; simp
  obtain ⟨i, hi, hif⟩ := Finset.mem_map.mp hmem
  have hiC : C i = b ∨ C i = c := by
    simpa [originalSet] using hcomp hi
  have hiC' : C (blockPermute C e i) = b ∨ C (blockPermute C e i) = c := by
    simpa only [blockPermute_color] using hiC
  exact hdnot _ hiC' hif

private noncomputable def boundaryMask {n : ℕ} (L : Fin n → ℕ) (t u v : ℕ) : Finset (Fin n) :=
  terminalPart (pieceSet L t) u ∪ initialPart (pieceSet L (t + 1)) v

private lemma fiberPart_of_subset {n s : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n)) (b : Fin s)
    (hS : S ⊆ originalSet C b) : (fiberPart C S b).card = S.card := by
  rw [fiberPart_card, Finset.inter_eq_left.mpr hS]

private lemma fiberPart_of_other {n s : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n)) (b c : Fin s)
    (hS : S ⊆ originalSet C c) (hbc : b ≠ c) : fiberPart C S b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hiS : i.val ∈ S := (Finset.mem_filter.mp hi).2
  have hiC := (Finset.mem_filter.mp (hS hiS)).2
  exact hbc (i.property.symm.trans hiC)

private lemma fiberPart_union {n s : ℕ} (C : Fin n → Fin s) (S T : Finset (Fin n)) (b : Fin s) :
    fiberPart C (S ∪ T) b = fiberPart C S b ∪ fiberPart C T b := by
  ext i
  simp [fiberPart]

private lemma boundary_scope_dependence {n s : ℕ} {G : Type*} [AddCommGroup G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n → G) (t u v : ℕ)
    (b c : Fin s) (hb : pieceSet L t ⊆ originalSet C b)
    (hc : pieceSet L (t + 1) ⊆ originalSet C c)
    (hu : u ≤ (pieceSet L t).card) (hv : v ≤ (pieceSet L (t + 1)).card)
    (e e' : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b})
    (he : ∀ a ∈ ({b, c} : Finset (Fin s)), e a = e' a) :
    (∑ i ∈ boundaryMask L t u v, f (blockPermute C e i)) =
      ∑ i ∈ boundaryMask L t u v, f (blockPermute C e' i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hiC : C i = b ∨ C i = c := by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Or.inl (Finset.mem_filter.mp (hb ((terminalPart_spec _ _ hu).1.1 hi))).2
    · exact Or.inr (Finset.mem_filter.mp (hc ((initialPart_spec _ _ hv).1.1 hi))).2
  rw [blockPermute_apply, blockPermute_apply]
  rw [he (C i) (by simpa using hiC)]

private lemma sum_medium_probability {n s K R : ℕ} {G : Type*} [AddCommGroup G]
    (C : Fin n → Fin s) (f : Fin n ↪ G)
    (hd : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (hsize : ∀ b, R ≤ Fintype.card {i : Fin n // C i = b}) (hKR : K ≤ R)
    (S : Finset (Fin n)) (b : Fin s)
    (hmedium : K ≤ (S ∩ originalSet C b).card ∧ K ≤ (originalSet C b \ S).card)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) (x : G) :
    finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      (∑ i ∈ S, f (blockPermute C (Function.update e b a) i)) = x) ≤
      1 / (R.choose K : ℝ) := by
  classical
  have hm := (medium_card_iff C S b).mp hmedium
  have hchoose : R.choose K ≤
      (Fintype.card {i : Fin n // C i = b}).choose (fiberPart C S b).card :=
    (Nat.choose_le_choose K (hsize b)).trans (choose_le_choose_in_middle hm.1 hm.2)
  have hb := sum_blockPermute_slice_probability C S b f (hd b) e x
  exact hb.trans (one_div_le_one_div_of_le (by exact_mod_cast Nat.choose_pos hKR)
    (by exact_mod_cast hchoose))

private lemma finiteProb_map {α β : Type*} (s : Finset α) (f : α ↪ β) (E : β → Prop) :
    finiteProb (s.map f) E = finiteProb s (fun x => E (f x)) := by
  unfold finiteProb
  simp only [Finset.expect, Finset.sum_map, Finset.card_map]

private lemma subset_sum_distribution {α G : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup G] (f : α ↪ G) (B : Finset α) (T : Finset G) :
    finiteProb Finset.univ (fun e : Equiv.Perm α => (∑ i ∈ B, f (e i)) ∈ T) =
      finiteProb ((Finset.univ.map f).powersetCard B.card) (fun U => U.sum id ∈ T) := by
  classical
  have he (e : Equiv.Perm α) : (∑ i ∈ B, f (e i)) = ((B.map e.toEmbedding).map f).sum id := by simp
  rw [finiteProb_congr _ _ _ (fun e _ => by rw [he e]),
    finiteProb_uniform_subset B (fun V => (V.map f).sum id ∈ T),
    Finset.powersetCard_map, finiteProb_map]
  rfl

private lemma fiber_subset_sum_distribution {n s : ℕ} {G : Type*} [AddCommGroup G]
    (C : Fin n → Fin s) (f : Fin n ↪ G) (S : Finset (Fin n)) (b : Fin s)
    (hS : S ⊆ originalSet C b) (T : Finset G)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) :
    finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      (∑ i ∈ S, f (blockPermute C (Function.update e b a) i)) ∈ T) =
      finiteProb (((originalSet C b).map f).powersetCard S.card) (fun U => U.sum id ∈ T) := by
  classical
  let g : {i : Fin n // C i = b} ↪ G :=
    ⟨fun i => f i, f.injective.comp Subtype.val_injective⟩
  have himage : Finset.univ.map g = (originalSet C b).map f := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, originalSet, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have he (a : Equiv.Perm {i : Fin n // C i = b}) :
      (∑ i ∈ S, f (blockPermute C (Function.update e b a) i)) =
        ∑ i ∈ fiberPart C S b, g (a i) := by
    rw [sum_blockPermute_split C S b f, Function.update_self]
    have hz : S.filter (fun i => C i ≠ b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact hi'.2 (Finset.mem_filter.mp (hS hi'.1)).2
    rw [hz, Finset.sum_empty, add_zero]
    rfl
  rw [finiteProb_congr _ _ _ (fun a _ => by rw [he a]), subset_sum_distribution g,
    himage, fiberPart_of_subset C S b hS]

private lemma sum_prefix_weights_le_cost {p : ℕ} (l : List ℤ) (w : ZMod p → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ (Finset.range (l.length + 1)).image (fun k => ((l.take k).sum : ZMod p)), w x) ≤
      prefixCost (fun x => w (x : ZMod p)) l + w (l.sum : ZMod p) := by
  have h : (∑ x ∈ (Finset.range (l.length + 1)).image (fun k => ((l.take k).sum : ZMod p)), w x) ≤
      ∑ k ∈ Finset.range (l.length + 1), w ((l.take k).sum : ZMod p) :=
    Finset.sum_image_le_of_nonneg (fun x _ => hw x)
  rw [Finset.sum_range_succ, List.take_length] at h
  exact h

private def mediumMask {n s : ℕ} (C : Fin n → Fin s) (K : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ b : Fin s, K ≤ (S ∩ originalSet C b).card ∧ K ≤ (originalSet C b \ S).card

private lemma not_medium_cases {n s K : ℕ} (C : Fin n → Fin s) (S : Finset (Fin n))
    (h : ¬ mediumMask C K S) :
    ∀ b, (S ∩ originalSet C b).card < K ∨ (originalSet C b \ S).card < K := by
  intro b
  by_cases hs : (S ∩ originalSet C b).card < K
  · exact Or.inl hs
  · right
    by_contra hc
    exact h ⟨b, by omega, by omega⟩

private lemma nonmedium_dichotomy {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hL : Monotone L) (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (S : Finset (Fin n)) (hS : convexMask S) (hm : ¬ mediumMask C K S) :
    (∀ b, (S ∩ originalSet C b).card < K) ∨
      ∀ b, (originalSet C b \ S).card < K := by
  classical
  by_cases hn : ∃ b, (originalSet C b \ S).card < K
  · obtain ⟨b, hb⟩ := hn
    exact Or.inr (all_nearfull_of_one L C hL hc hpieces S hS (not_medium_cases C S hm) b hb)
  · left
    intro b
    exact (not_medium_cases C S hm b).resolve_right (fun h => hn ⟨b, h⟩)

private def boundaryIndex (s K : ℕ) := Fin (2 * s) × Fin K × Fin K

@[instance_reducible] private def boundaryIndex_fintype (s K : ℕ) : Fintype (boundaryIndex s K) := inferInstanceAs
  (Fintype (Fin (2 * s) × Fin K × Fin K))

attribute [local instance] boundaryIndex_fintype

private def boundaryLeft {s K : ℕ} (hs : 0 < s) (j : boundaryIndex s K) : Fin s :=
  ⟨j.1.val % s, Nat.mod_lt _ hs⟩

private def boundaryRight {s K : ℕ} (hs : 0 < s) (j : boundaryIndex s K) : Fin s :=
  ⟨(j.1.val + 1) % s, Nat.mod_lt _ hs⟩

private def boundaryScope {s K : ℕ} (hs : 0 < s) (j : boundaryIndex s K) : Finset (Fin s) :=
  {boundaryLeft hs j, boundaryRight hs j}

private def boundaryActive {s K : ℕ} (j : boundaryIndex s K) : Prop :=
  j.1.val + 1 < 2 * s ∧ 0 < j.2.1.val ∧ 0 < j.2.2.val

@[instance_reducible] private def boundaryActive_decidable {s K : ℕ} (j : boundaryIndex s K) :
    Decidable (boundaryActive j) :=
  inferInstanceAs (Decidable (j.1.val + 1 < 2 * s ∧ 0 < j.2.1.val ∧ 0 < j.2.2.val))

attribute [local instance] boundaryActive_decidable

private lemma residue_two {s t : ℕ} (_hs : 0 < s) (ht : t < 2 * s) :
    t = t % s ∨ t = t % s + s := by
  by_cases h : t < s
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · have hts : t - s < s := by omega
    have he : t = s + (t - s) := by omega
    have hh : t % s = t - s := by
      calc t % s = (s + (t - s)) % s := congrArg (· % s) he
      _ = t - s := by simp [Nat.mod_eq_of_lt hts]
    rw [hh]
    omega

private lemma boundary_incident_count {s K : ℕ} (hs : 0 < s) (b : Fin s) :
    (Finset.univ.filter (fun j : boundaryIndex s K =>
      boundaryActive j ∧ b ∈ boundaryScope hs j)).card ≤ 4 * K ^ 2 := by
  classical
  let T : Finset ℕ := {b.val, b.val + s, b.val - 1, b.val + s - 1}
  let ts : Finset (Fin (2 * s)) := Finset.univ.filter (fun t => t.val ∈ T)
  have htcard : ts.card ≤ 4 := by
    have hmap : ts.card ≤ T.card := Finset.card_le_card_of_injOn Fin.val
      (fun t ht => (Finset.mem_filter.mp ht).2) Fin.val_injective.injOn
    have hT : T.card ≤ 4 := Finset.card_le_four
    exact hmap.trans hT
  have hsub : Finset.univ.filter (fun j : boundaryIndex s K =>
      boundaryActive j ∧ b ∈ boundaryScope hs j) ⊆
        ts ×ˢ ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin K))) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hb : b = boundaryLeft hs j ∨ b = boundaryRight hs j := by
      simpa [boundaryScope] using hj'.2
    have hT : j.1.val ∈ T := by
      rcases hb with hb | hb
      · have he : b.val = j.1.val % s := congrArg Fin.val hb
        have hh := residue_two hs j.1.isLt
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        omega
      · have he : b.val = (j.1.val + 1) % s := congrArg Fin.val hb
        have hh := residue_two hs hj'.1.1
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        omega
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hcard := Finset.card_le_card hsub
  have hp : (ts ×ˢ ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin K)))).card =
      ts.card * K ^ 2 := by simp [pow_two]
  change _ ≤ (ts ×ˢ ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin K)))).card at hcard
  rw [hp] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ htcard)

private lemma boundary_scope_has_fibers {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (_hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (j : boundaryIndex s K) (hj : boundaryActive j) :
    pieceSet L j.1.val ⊆ originalSet C (boundaryLeft (by omega) j) ∧
      pieceSet L (j.1.val + 1) ⊆ originalSet C (boundaryRight (by omega) j) ∧
      boundaryLeft (by omega) j ≠ boundaryRight (by omega) j := by
  have hp (t : ℕ) (ht : t < 2 * s) :
      pieceSet L t ⊆ originalSet C (⟨t % s, Nat.mod_lt _ (by omega)⟩ : Fin s) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (hc i _).mpr ?_⟩
    rw [(Finset.mem_filter.mp hi).2]
    exact residue_two (by omega) ht
  refine ⟨hp _ j.1.isLt, hp _ hj.1, ?_⟩
  intro h
  have hh : j.1.val % s = (j.1.val + 1) % s := congrArg Fin.val h
  have h1 := residue_two (by omega : 0 < s) j.1.isLt
  have h2 := residue_two (by omega : 0 < s) hj.1
  omega

private def boundaryEvent {n s K : ℕ} {G : Type*} [AddCommMonoid G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n → G) (j : boundaryIndex s K)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) : Prop :=
  boundaryActive j ∧ ∑ i ∈ boundaryMask L j.1.val j.2.1.val j.2.2.val,
    f (blockPermute C e i) = 0

private lemma boundary_local_probability {n s K R : ℕ} {G : Type*} [AddCommGroup G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hd : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (hsize : ∀ b, R ≤ Fintype.card {i : Fin n // C i = b})
    (hR : 0 < R) (hKR : 2 * K ≤ R)
    (b : Fin s) (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) :
    finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      ∃ j : boundaryIndex s K, b ∈ boundaryScope (by omega) j ∧
        boundaryEvent L C f j (Function.update e b a)) ≤ (4 * K ^ 2 : ℕ) / (R : ℝ) := by
  classical
  let J := Finset.univ.filter (fun j : boundaryIndex s K =>
    boundaryActive j ∧ b ∈ boundaryScope (by omega) j)
  have hJ : J.card ≤ 4 * K ^ 2 := boundary_incident_count (by omega) b
  have hpoint (j : boundaryIndex s K) (hj : j ∈ J) :
      finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
        boundaryEvent L C f j (Function.update e b a)) ≤ 1 / (R : ℝ) := by
    have hjA := (Finset.mem_filter.mp hj).2.1
    have hjb := (Finset.mem_filter.mp hj).2.2
    have hp := boundary_scope_has_fibers L C hc hs hpieces j hjA
    have hu : j.2.1.val ≤ (pieceSet L j.1.val).card :=
      j.2.1.isLt.le.trans (hpieces _ j.1.isLt)
    have hv : j.2.2.val ≤ (pieceSet L (j.1.val + 1)).card :=
      j.2.2.isLt.le.trans (hpieces _ hjA.1)
    have hk : (fiberPart C (boundaryMask L j.1.val j.2.1.val j.2.2.val) b).card = j.2.1.val ∨
        (fiberPart C (boundaryMask L j.1.val j.2.1.val j.2.2.val) b).card = j.2.2.val := by
      have hU := terminalPart_spec (pieceSet L j.1.val) j.2.1.val hu
      have hV := initialPart_spec (pieceSet L (j.1.val + 1)) j.2.2.val hv
      rcases (Finset.mem_insert.mp hjb) with hb | hb
      · subst b
        left
        rw [boundaryMask, fiberPart_union, fiberPart_of_other C _ _ _ (hV.1.1.trans hp.2.1)
          hp.2.2, Finset.union_empty, fiberPart_of_subset C _ _ (hU.1.1.trans hp.1), hU.2]
      · have hb := Finset.mem_singleton.mp hb
        subst b
        right
        rw [boundaryMask, fiberPart_union, fiberPart_of_other C _ _ _ (hU.1.1.trans hp.1)
          hp.2.2.symm, Finset.empty_union, fiberPart_of_subset C _ _ (hV.1.1.trans hp.2.1), hV.2]
    have hk1 : 1 ≤ (fiberPart C (boundaryMask L j.1.val j.2.1.val j.2.2.val) b).card := by
      have h1 : 0 < j.2.1.val := hjA.2.1
      have h2 : 0 < j.2.2.val := hjA.2.2
      rcases hk with hk | hk <;> omega
    have hkK : (fiberPart C (boundaryMask L j.1.val j.2.1.val j.2.2.val) b).card < K := by
      rcases hk with hk | hk <;> omega
    have hchoose : R ≤ (Fintype.card {i : Fin n // C i = b}).choose
        (fiberPart C (boundaryMask L j.1.val j.2.1.val j.2.2.val) b).card := by
      have hh := choose_le_choose_in_middle (n := Fintype.card {i : Fin n // C i = b}) hk1
        (by have := hsize b; omega)
      simp only [Nat.choose_one_right] at hh
      exact (hsize b).trans hh
    calc
      _ ≤ finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
          (∑ i ∈ boundaryMask L j.1.val j.2.1.val j.2.2.val,
            f (blockPermute C (Function.update e b a) i)) = 0) :=
        finiteProb_mono _ _ _ (fun _ _ h => h.2)
      _ ≤ _ := (sum_blockPermute_slice_probability C _ b f (hd b) e 0).trans
        (one_div_le_one_div_of_le (by exact_mod_cast hR) (by exact_mod_cast hchoose))
  have he : finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      ∃ j : boundaryIndex s K, b ∈ boundaryScope (by omega) j ∧
        boundaryEvent L C f j (Function.update e b a)) =
      finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
        ∃ j ∈ J, boundaryEvent L C f j (Function.update e b a)) := by
    apply finiteProb_congr
    intro a ha
    constructor
    · rintro ⟨j, hjb, hjE⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjE.1, hjb⟩, hjE⟩
    · rintro ⟨j, hj, hjE⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2.2, hjE⟩
  rw [he]
  calc
    _ ≤ ∑ j ∈ J, finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      boundaryEvent L C f j (Function.update e b a)) := finiteProb_union_le _ J _
    _ ≤ ∑ _j ∈ J, 1 / (R : ℝ) := Finset.sum_le_sum hpoint
    _ = (J.card : ℝ) / R := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hJ) (by positivity)

private def endScope {s : ℕ} (hs : 0 < s) (right : Bool) : Finset (Fin s) :=
  {if right then ⟨s - 1, by omega⟩ else ⟨0, hs⟩}

private noncomputable def endMask {n s : ℕ} (L : Fin n → ℕ) (right : Bool) (k : ℕ) : Finset (Fin n) :=
  if right then terminalPart (pieceSet L (2 * s - 1)) k else initialPart (pieceSet L 0) k

private def endEvent {n s K : ℕ} {G : Type*} [AddCommMonoid G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n → G) (T : Bool → Finset G)
    (right : Bool) (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) : Prop :=
  ∃ k ∈ Finset.Icc 1 K, (∑ i ∈ endMask (s := s) L right k, f (blockPermute C e i)) ∈ T right

private lemma endMask_spec {n s K : ℕ} (L : Fin n → ℕ) (C : Fin n → Fin s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s) (hs : 0 < s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card) (right : Bool) (k : ℕ) (hk : k ≤ K) :
    endMask (s := s) L right k ⊆ originalSet C
      (if right then ⟨s - 1, by omega⟩ else ⟨0, hs⟩) ∧
      (endMask (s := s) L right k).card = k := by
  cases right
  · have hp := (piece_subset_original L C hc (⟨0, hs⟩ : Fin s)).1
    have hh := initialPart_spec (pieceSet L 0) k (hk.trans (hpieces _ (by omega)))
    exact ⟨hh.1.1.trans hp, hh.2⟩
  · have hp := (piece_subset_original L C hc (⟨s - 1, by omega⟩ : Fin s)).2
    have he : s - 1 + s = 2 * s - 1 := by omega
    rw [he] at hp
    have hh := terminalPart_spec (pieceSet L (2 * s - 1)) k (hk.trans (hpieces _ (by omega)))
    exact ⟨hh.1.1.trans hp, hh.2⟩

private lemma endEvent_slice_bound {n s K : ℕ} {G : Type*} [AddCommGroup G] [Finite G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G) (T : Bool → Finset G)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s) (hs : 0 < s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (right : Bool) (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) :
    let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, hs⟩
    finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      endEvent (K := K) L C f T right (Function.update e b a)) ≤
      ∑ x ∈ T right, subsetWeight ((originalSet C b).map f) K x := by
  classical
  dsimp only
  let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, hs⟩
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 K, finiteProb Finset.univ
        (fun a : Equiv.Perm {i : Fin n // C i = b} =>
          (∑ i ∈ endMask (s := s) L right k, f (blockPermute C (Function.update e b a) i)) ∈ T right) :=
      finiteProb_union_le _ (Finset.Icc 1 K) _
    _ = ∑ k ∈ Finset.Icc 1 K, finiteProb (((originalSet C b).map f).powersetCard k)
        (fun U => U.sum id ∈ T right) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hh := endMask_spec L C hc hs hpieces right k (Finset.mem_Icc.mp hk).2
      rw [fiber_subset_sum_distribution C f _ b hh.1 (T right) e, hh.2]
    _ = _ := union_prefix_probability _ _ _

private lemma endEvent_dependence {n s K : ℕ} {G : Type*} [AddCommMonoid G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n → G) (T : Bool → Finset G)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s) (hs : 0 < s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (right : Bool) (e e' : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b})
    (he : ∀ b ∈ endScope hs right, e b = e' b) :
    endEvent (K := K) L C f T right e ↔ endEvent (K := K) L C f T right e' := by
  let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, hs⟩
  have heb : e b = e' b := he b (Finset.mem_singleton_self b)
  have hsum (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      (∑ i ∈ endMask (s := s) L right k, f (blockPermute C e i)) =
        ∑ i ∈ endMask (s := s) L right k, f (blockPermute C e' i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiC : C i = b := (Finset.mem_filter.mp
      ((endMask_spec L C hc hs hpieces right k (Finset.mem_Icc.mp hk).2).1 hi)).2
    have h1 := blockPermute_apply_fiber C e b (⟨i, hiC⟩ : {i : Fin n // C i = b})
    have h2 := blockPermute_apply_fiber C e' b (⟨i, hiC⟩ : {i : Fin n // C i = b})
    rw [h1, h2, heb]
  unfold endEvent
  constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
  · rwa [← hsum k hk]
  · rwa [hsum k hk]

private lemma boundaryEvent_dependence {n s K : ℕ} {G : Type*} [AddCommGroup G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n → G)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s) (hs : 2 ≤ s)
    (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (j : boundaryIndex s K) (e e' : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b})
    (he : ∀ b ∈ boundaryScope (by omega) j, e b = e' b) :
    boundaryEvent L C f j e ↔ boundaryEvent L C f j e' := by
  by_cases hj : boundaryActive j
  · have hp := boundary_scope_has_fibers L C hc hs hpieces j hj
    have hh := boundary_scope_dependence L C f j.1.val j.2.1.val j.2.2.val
      (boundaryLeft (by omega) j) (boundaryRight (by omega) j) hp.1 hp.2.1
      (j.2.1.isLt.le.trans (hpieces _ j.1.isLt))
      (j.2.2.isLt.le.trans (hpieces _ hj.1)) e e' he
    exact and_congr_right (fun _ => by rw [hh])
  · simp only [boundaryEvent, hj, false_and]

private def localScope {s K : ℕ} (hs : 0 < s) : boundaryIndex s K ⊕ Bool → Finset (Fin s) :=
  Sum.elim (boundaryScope hs) (endScope hs)

private def localEvent {n s K : ℕ} {G : Type*} [AddCommMonoid G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n → G) (T : Bool → Finset G) :
    boundaryIndex s K ⊕ Bool → (∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) → Prop :=
  Sum.elim (boundaryEvent L C f) (endEvent (K := K) L C f T)

private lemma total_local_bound {n s K R : ℕ} {G : Type*} [AddCommGroup G] [Finite G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G) (T : Bool → Finset G)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hK : 1 ≤ K) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hd : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (hsize : ∀ b, R ≤ Fintype.card {i : Fin n // C i = b}) (hR : 16 * K ^ 2 ≤ R)
    (hend : ∀ right : Bool,
      let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, by omega⟩
      (∑ x ∈ T right, subsetWeight ((originalSet C b).map f) K x) ≤ (1 : ℝ) / 10)
    (b : Fin s) (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b}) :
    finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      ∃ j : boundaryIndex s K ⊕ Bool, b ∈ localScope (by omega) j ∧
        localEvent L C f T j (Function.update e b a)) ≤ (1 : ℝ) / 2 := by
  classical
  let E₀ := fun a : Equiv.Perm {i : Fin n // C i = b} =>
    ∃ j : boundaryIndex s K, b ∈ boundaryScope (by omega) j ∧
      boundaryEvent L C f j (Function.update e b a)
  let E₁ := fun right a => b ∈ endScope (by omega) right ∧
    endEvent (K := K) L C f T right (Function.update e b a)
  have hbound : finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
      ∃ j : boundaryIndex s K ⊕ Bool, b ∈ localScope (by omega) j ∧
        localEvent L C f T j (Function.update e b a)) ≤
      finiteProb Finset.univ E₀ + ∑ right : Bool, finiteProb Finset.univ (E₁ right) := by
    have he : finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
        ∃ j : boundaryIndex s K ⊕ Bool, b ∈ localScope (by omega) j ∧
          localEvent L C f T j (Function.update e b a)) =
        finiteProb Finset.univ (fun a => ∃ j : Option Bool, (match j with | none => E₀ a | some r => E₁ r a)) := by
      apply finiteProb_congr
      intro a ha
      constructor
      · rintro ⟨j | right, hj⟩
        · exact ⟨none, j, hj⟩
        · exact ⟨some right, hj⟩
      · rintro ⟨_ | right, hj⟩
        · obtain ⟨j, hj⟩ := hj
          exact ⟨Sum.inl j, hj⟩
        · exact ⟨Sum.inr right, hj⟩
    rw [he]
    have hh := finiteProb_union_le Finset.univ (Finset.univ : Finset (Option Bool))
      (fun j a => match j with | none => E₀ a | some r => E₁ r a)
    simpa only [Finset.mem_univ, true_and, Fintype.sum_option] using hh
  have hbdy : finiteProb Finset.univ E₀ ≤ (1 : ℝ) / 4 := by
    have hh := boundary_local_probability L C f hc hs hpieces hd hsize
      (by nlinarith : 0 < R) (by nlinarith : 2 * K ≤ R) b e
    have hR' : (16 : ℝ) * (K : ℝ) ^ 2 ≤ R := by exact_mod_cast hR
    have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by nlinarith)
    refine hh.trans ?_
    apply (div_le_iff₀ hRp).mpr
    push_cast
    nlinarith
  have hends : ∀ right, finiteProb Finset.univ (E₁ right) ≤ (1 : ℝ) / 10 := by
    intro right
    by_cases hbin : b ∈ endScope (by omega) right
    · have hb : b = (if right then ⟨s - 1, by omega⟩ else ⟨0, by omega⟩ : Fin s) :=
        Finset.mem_singleton.mp hbin
      subst b
      exact (finiteProb_and_le _ _ _).trans
        ((endEvent_slice_bound L C f T hc (by omega) hpieces right e).trans (hend right))
    · have he : finiteProb Finset.univ (E₁ right) = 0 :=
        finiteProb_zero_of_none _ _ (fun a _ h => hbin h.1)
      rw [he]
      norm_num
  have hendsum := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) (fun r _ => hends r)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul] at hendsum
  linarith

private lemma block_ordering_avoid_medium {n s K R : ℕ} {G J : Type*}
    [AddCommGroup G] [Finite G] [Fintype J]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G) (T : Bool → Finset G)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hK : 1 ≤ K) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hd : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (hsize : ∀ b, R ≤ Fintype.card {i : Fin n // C i = b}) (hR : 16 * K ^ 2 ≤ R)
    (hend : ∀ right : Bool,
      let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, by omega⟩
      (∑ x ∈ T right, subsetWeight ((originalSet C b).map f) K x) ≤ (1 : ℝ) / 10)
    (mask : J → Finset (Fin n)) (target : J → G)
    (hcount : 2 * Fintype.card J < R.choose K) :
    ∃ e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b},
      (∀ j : boundaryIndex s K, ¬ boundaryEvent L C f j e) ∧
      (∀ right : Bool, ¬ endEvent (K := K) L C f T right e) ∧
      ∀ j, mediumMask C K (mask j) → (∑ i ∈ mask j, f (blockPermute C e i)) ≠ target j := by
  classical
  have hKR : K ≤ R := by nlinarith
  let E := localEvent (K := K) L C f T
  let F := fun j e => mediumMask C K (mask j) ∧
    (∑ i ∈ mask j, f (blockPermute C e i)) = target j
  have hdep : ∀ j e e', (∀ b ∈ localScope (by omega : 0 < s) j, e b = e' b) →
      (E j e ↔ E j e') := by
    intro j e e' he
    cases j with
    | inl j => exact boundaryEvent_dependence L C f hc hs hpieces j e e' he
    | inr right => exact endEvent_dependence L C f T hc (by omega) hpieces right e e' he
  have hne : ∀ j : boundaryIndex s K ⊕ Bool, (localScope (by omega : 0 < s) j).Nonempty := by
    intro j
    cases j <;> simp [localScope, boundaryScope, endScope]
  have hF : ∀ j, ∃ b : Fin s, ∀ e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b},
      finiteProb Finset.univ (fun a : Equiv.Perm {i : Fin n // C i = b} =>
        F j (Function.update e b a)) ≤ 1 / (R.choose K : ℝ) := by
    intro j
    by_cases hm : mediumMask C K (mask j)
    · obtain ⟨b, hb⟩ := hm
      refine ⟨b, fun e => ?_⟩
      exact (finiteProb_and_le _ _ _).trans (sum_medium_probability C f hd hsize hKR
        (mask j) b hb e (target j))
    · refine ⟨⟨0, by omega⟩, fun e => ?_⟩
      rw [finiteProb_zero_of_none _ _ (fun _ _ h => hm h.1)]
      positivity
  have hsmall : 2 * ∑ _j : J, (1 : ℝ) / R.choose K < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcpos : (0 : ℝ) < R.choose K := by exact_mod_cast (Nat.choose_pos hKR)
    have hh : (2 : ℝ) * Fintype.card J < R.choose K := by exact_mod_cast hcount
    rw [mul_one_div, ← mul_div_assoc, div_lt_one hcpos]
    exact hh
  obtain ⟨e, he, hf⟩ := local_and_global_avoidance (localScope (by omega : 0 < s)) E hne hdep
    (total_local_bound L C f T hc hs hK hpieces hd hsize hR hend) F
    (fun _ => 1 / (R.choose K : ℝ)) (fun _ => by positivity) hF hsmall
  refine ⟨e, fun j => he (Sum.inl j), fun right => he (Sum.inr right), ?_⟩
  intro j hm heq
  exact hf j ⟨hm, heq⟩

private lemma internal_nonmedium_nonzero {n s K : ℕ} {G : Type*} [AddCommGroup G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hd : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (delta : G) (hdelta : (∑ i, f i) = delta)
    (hedges : AddDissociated (insert delta
      (Set.range (fun i : {i : Fin n // C i = ⟨0, by omega⟩} => f i) ∪
       Set.range (fun i : {i : Fin n // C i = ⟨s - 1, by omega⟩} => f i))))
    (hdnot : ∀ i, C i = ⟨0, by omega⟩ ∨ C i = ⟨s - 1, by omega⟩ → f i ≠ delta)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b})
    (hbdy : ∀ j : boundaryIndex s K, ¬ boundaryEvent L C f j e)
    (S : Finset (Fin n)) (hSn : S.Nonempty) (hS : convexMask S) (hm : ¬ mediumMask C K S) :
    (∑ i ∈ S, f (blockPermute C e i)) ≠ 0 := by
  classical
  rcases nonmedium_dichotomy L C hL hc hpieces S hS hm with hsmall | hnear
  · rcases small_two_pieces_parts L C hL hbound hc hpieces S hSn hS hsmall with
      ⟨b, hb⟩ | ⟨t, u, v, ht, hu, huK, hv, hvK, hmask⟩
    · exact single_original_sum_nonzero C f b (hd b) e S hSn hb
    · intro hz
      let j : boundaryIndex s K := (⟨t, by omega⟩, ⟨u, huK⟩, ⟨v, hvK⟩)
      apply hbdy j
      refine ⟨⟨ht, hu, hv⟩, ?_⟩
      change (∑ i ∈ terminalPart (pieceSet L t) u ∪ initialPart (pieceSet L (t + 1)) v,
        f (blockPermute C e i)) = 0
      rwa [← hmask]
  · have he := convex_nearfull_complement_edges (by omega : 0 < s) L C hL hbound hc hpieces S hS hnear
    apply complement_sum_nonzero C f ⟨0, by omega⟩ ⟨s - 1, by omega⟩ delta hdelta hedges hdnot e S
    have hfirst := (piece_subset_original L C hc (⟨0, by omega⟩ : Fin s)).1
    have hlast := (piece_subset_original L C hc (⟨s - 1, by omega⟩ : Fin s)).2
    have hidx : s - 1 + s = 2 * s - 1 := by omega
    rw [hidx] at hlast
    exact he.trans (Finset.union_subset_union hfirst hlast)

private def edgeForbidden {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (delta : G) (right : Bool) : Finset G :=
  if right then Y ∪ X.image (fun x => delta - x) else X ∪ Y.image (fun y => delta - y)

private lemma core_prefix_nonmedium_avoid {n s K : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G) (X Y : Finset G) (delta : G)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hdelta : (∑ i, f i) = delta)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b})
    (hend : ∀ right : Bool, ¬ endEvent (K := K) L C f (edgeForbidden X Y delta) right e)
    (k : ℕ) (hk : 0 < k) (hkn : k < n) (hm : ¬ mediumMask C K (slotPrefix k)) :
    (∑ i ∈ slotPrefix k, f (blockPermute C e i)) ∉ X := by
  have hconv : convexMask (slotPrefix (n := n) k) := by
    intro x hx y hy z hxz hzy
    exact (mem_slotPrefix z).mpr ((show z.val ≤ y.val from hzy).trans_lt ((mem_slotPrefix y).mp hy))
  rcases nonmedium_dichotomy L C hL hc hpieces (slotPrefix k) hconv hm with hsmall | hnear
  · have hp := prefix_small_first_piece L C hL hc (by omega) (hpieces _ (by omega))
      (slotPrefix k) slotPrefix_lower hsmall
    have hcard : (slotPrefix (n := n) k).card = k := card_slotPrefix hkn.le
    intro hz
    apply hend false
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, ?_⟩
    change (∑ i ∈ initialPart (pieceSet L 0) k, f (blockPermute C e i)) ∈
      X ∪ Y.image (fun y => delta - y)
    rw [hcard] at hp
    rw [← hp.1]
    exact Finset.mem_union_left _ hz
  · let S := Finset.univ \ slotPrefix (n := n) k
    have hup : upperIn Finset.univ S := complement_lower_upper _ slotPrefix_lower
    have hsml : ∀ b, (S ∩ originalSet C b).card < K := complement_nearfull_is_small C _ hnear
    have hp := suffix_small_last_piece L C hL hbound hc (by omega)
      (hpieces _ (by omega)) S hup hsml
    have hSc : S.card = n - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, card_slotPrefix hkn.le]
    have hsum : (∑ i ∈ S, f (blockPermute C e i)) =
        delta - (∑ i ∈ slotPrefix k, f (blockPermute C e i)) := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), sum_reindex_permutation f, hdelta]
    intro hz
    apply hend true
    refine ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change (∑ i ∈ terminalPart (pieceSet L (2 * s - 1)) (n - k), f (blockPermute C e i)) ∈
      Y ∪ X.image (fun x => delta - x)
    rw [hSc] at hp
    rw [← hp.1, hsum]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hz, rfl⟩)

private lemma core_suffix_nonmedium_avoid {n s K : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G) (X Y : Finset G) (delta : G)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hdelta : (∑ i, f i) = delta)
    (e : ∀ b : Fin s, Equiv.Perm {i : Fin n // C i = b})
    (hend : ∀ right : Bool, ¬ endEvent (K := K) L C f (edgeForbidden X Y delta) right e)
    (k : ℕ) (hk : 0 < k) (hkn : k < n) (hm : ¬ mediumMask C K (intervalMask n k n)) :
    (∑ i ∈ intervalMask n k n, f (blockPermute C e i)) ∉ Y := by
  rcases nonmedium_dichotomy L C hL hc hpieces (intervalMask n k n) (intervalMask_convex n k n) hm with
    hsmall | hnear
  · have hp := suffix_small_last_piece L C hL hbound hc (by omega) (hpieces _ (by omega))
      (intervalMask n k n) interval_end_upper hsmall
    have hcard : (intervalMask n k n).card = n - k := by
      rw [intervalMask, Finset.card_sdiff_of_subset (slotPrefix_mono hkn.le),
        card_slotPrefix le_rfl, card_slotPrefix hkn.le]
    intro hz
    apply hend true
    refine ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change (∑ i ∈ terminalPart (pieceSet L (2 * s - 1)) (n - k), f (blockPermute C e i)) ∈
      Y ∪ X.image (fun x => delta - x)
    rw [hcard] at hp
    rw [← hp.1]
    exact Finset.mem_union_left _ hz
  · let S := Finset.univ \ intervalMask n k n
    have hlo : lowerIn Finset.univ S := complement_upper_lower _ interval_end_upper
    have hsml : ∀ b, (S ∩ originalSet C b).card < K := complement_nearfull_is_small C _ hnear
    have hp := prefix_small_first_piece L C hL hc (by omega) (hpieces _ (by omega)) S hlo hsml
    have hSe : S = slotPrefix k := by
      ext i
      simp [S, intervalMask, slotPrefix]
    have hSc : S.card = k := by rw [hSe, card_slotPrefix hkn.le]
    have hsum : (∑ i ∈ S, f (blockPermute C e i)) =
        delta - (∑ i ∈ intervalMask n k n, f (blockPermute C e i)) := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), sum_reindex_permutation f, hdelta]
    intro hz
    apply hend false
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, ?_⟩
    change (∑ i ∈ initialPart (pieceSet L 0) k, f (blockPermute C e i)) ∈
      X ∪ Y.image (fun y => delta - y)
    rw [hSc] at hp
    rw [← hp.1, hsum]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hz, rfl⟩)

private lemma core_complete_ordering {n s K R : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (L : Fin n → ℕ) (C : Fin n → Fin s) (f : Fin n ↪ G) (X Y : Finset G) (delta : G)
    (hL : Monotone L) (hbound : ∀ i, L i < 2 * s)
    (hc : ∀ i b, C i = b ↔ L i = b.val ∨ L i = b.val + s)
    (hs : 2 ≤ s) (hK : 1 ≤ K) (hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card)
    (hd : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)))
    (hsize : ∀ b, R ≤ Fintype.card {i : Fin n // C i = b}) (hR : 16 * K ^ 2 ≤ R)
    (hdelta : (∑ i, f i) = delta)
    (hedges : AddDissociated (insert delta
      (Set.range (fun i : {i : Fin n // C i = ⟨0, by omega⟩} => f i) ∪
       Set.range (fun i : {i : Fin n // C i = ⟨s - 1, by omega⟩} => f i))))
    (hdnot : ∀ i, C i = ⟨0, by omega⟩ ∨ C i = ⟨s - 1, by omega⟩ → f i ≠ delta)
    (hend : ∀ right : Bool,
      let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, by omega⟩
      (∑ x ∈ edgeForbidden X Y delta right, subsetWeight ((originalSet C b).map f) K x) ≤ (1 : ℝ) / 10)
    (hcount : 2 * ((n + 1) ^ 2 + (n + 1) * (X.card + Y.card)) < R.choose K) :
    ∃ g : Fin n → G, Function.Injective g ∧ (Finset.univ.image g = Finset.univ.map f) ∧
      (∑ i, g i) = delta ∧
      (∀ i j : ℕ, i < j → j ≤ n → (∑ k ∈ intervalMask n i j, g k) ≠ 0) ∧
      (∀ k : ℕ, 0 < k → k < n → (∑ i ∈ slotPrefix k, g i) ∉ X) ∧
      (∀ k : ℕ, 0 < k → k < n → (∑ i ∈ intervalMask n k n, g i) ∉ Y) := by
  classical
  let J := (Fin (n + 1) × Fin (n + 1)) ⊕ ((Fin (n + 1) × X) ⊕ (Fin (n + 1) × Y))
  let mask : J → Finset (Fin n) := fun j => match j with
    | .inl (i, j) => intervalMask n i.val j.val
    | .inr (.inl (j, _)) => slotPrefix j.val
    | .inr (.inr (i, _)) => intervalMask n i.val n
  let target : J → G := fun j => match j with
    | .inl _ => 0
    | .inr (.inl (_, x)) => x.val
    | .inr (.inr (_, x)) => x.val
  have hJ : 2 * Fintype.card J < R.choose K := by
    simpa [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      pow_two, Nat.mul_add, Nat.add_assoc] using hcount
  obtain ⟨e, he, heT, hmedium⟩ := block_ordering_avoid_medium L C f (edgeForbidden X Y delta)
    hc hs hK hpieces hd hsize hR hend mask target hJ
  let g := fun i : Fin n => f (blockPermute C e i)
  refine ⟨g, f.injective.comp (blockPermute C e).injective, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨blockPermute C e i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨(blockPermute C e).symm i, by simpa [g] using hi⟩
  · exact (sum_reindex_permutation f (blockPermute C e)).trans hdelta
  · intro i j hij hj
    by_cases hm : mediumMask C K (intervalMask n i j)
    · exact hmedium (.inl (⟨i, by omega⟩, ⟨j, by omega⟩)) hm
    · have hn : (intervalMask n i j).Nonempty := by
        refine ⟨⟨i, by omega⟩, ?_⟩
        rw [intervalMask_mem]
        exact ⟨le_rfl, hij⟩
      exact internal_nonmedium_nonzero L C f hL hbound hc hs hpieces hd delta hdelta hedges hdnot e he
        _ hn (intervalMask_convex n i j) hm
  · intro k hk hkn hx
    by_cases hm : mediumMask C K (slotPrefix k)
    · exact hmedium (.inr (.inl (⟨k, by omega⟩, ⟨_, hx⟩))) hm rfl
    · exact core_prefix_nonmedium_avoid L C f X Y delta hL hbound hc hs hpieces hdelta e heT k hk hkn hm hx
  · intro k hk hkn hx
    by_cases hm : mediumMask C K (intervalMask n k n)
    · exact hmedium (.inr (.inr (⟨k, by omega⟩, ⟨_, hx⟩))) hm rfl
    · exact core_suffix_nonmedium_avoid L C f X Y delta hL hbound hc hs hpieces hdelta e heT k hk hkn hm hx

private lemma integer_cast_nonzero_of_abs_lt (p : ℕ) (z : ℤ) (hz : |z| < p) (hne : z ≠ 0) :
    (z : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  have hp : 0 < (p : ℤ) := (abs_nonneg z).trans_lt hz
  have hle : (p : ℤ) ≤ |z| := Int.le_abs_of_dvd hne hd
  omega

private lemma integer_cast_eq_zero_iff_of_abs_lt (p : ℕ) (z : ℤ) (hz : |z| < p) :
    (z : ZMod p) = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hn
    exact integer_cast_nonzero_of_abs_lt p z hz hn h
  · rintro rfl
    simp

private lemma positive_prefix_strict (l : List ℤ) (hl : ∀ x ∈ l, 0 < x) {i j : ℕ}
    (hij : i < j) (hj : j ≤ l.length) : (l.take i).sum < (l.take j).sum := by
  have hpos : ∀ x ∈ l.take j, 0 < x := fun x hx => hl x (List.mem_of_mem_take hx)
  have hi : i < (l.take j).length := by rw [List.length_take, Nat.min_eq_left hj]; exact hij
  have hh := positive_take_sum_lt (l.take j) hpos hi
  simpa only [List.take_take, Nat.min_eq_left hij.le] using hh

private lemma positive_prefix_cast_injective (p : ℕ) (l : List ℤ) (hl : ∀ x ∈ l, 0 < x)
    (hsum : l.sum < p) {i j : ℕ} (hi : i ≤ l.length) (hj : j ≤ l.length)
    (he : ((l.take i).sum : ZMod p) = ((l.take j).sum : ZMod p)) : i = j := by
  have h0 (k : ℕ) : 0 ≤ (l.take k).sum := positive_sum_nonneg (l.take k)
    (fun x hx => hl x (List.mem_of_mem_take hx))
  have hlt (k : ℕ) : (l.take k).sum < p := (positive_take_sum_le l hl k).trans_lt hsum
  have hz : |(l.take i).sum - (l.take j).sum| < p := by
    rw [abs_lt]
    constructor <;> have := h0 i <;> have := h0 j <;> have := hlt i <;> have := hlt j <;> omega
  have hdiff : (((l.take i).sum - (l.take j).sum : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, he, sub_self]
  have heq := (integer_cast_eq_zero_iff_of_abs_lt p _ hz).mp hdiff
  rcases lt_trichotomy i j with h | h | h
  · have := positive_prefix_strict l hl h hj
    omega
  · exact h
  · have := positive_prefix_strict l hl h hi
    omega

private lemma sum_take_reverse (l : List ℤ) (k : ℕ) (hk : k ≤ l.length) :
    (l.reverse.take k).sum = l.sum - (l.take (l.length - k)).sum := by
  have he : l.reverse.take k = (l.drop (l.length - k)).reverse := by
    simpa only [Nat.sub_sub_self hk] using (List.reverse_drop (l := l) (i := l.length - k)).symm
  rw [he, List.sum_reverse]
  have h := List.sum_take_add_sum_drop l (l.length - k)
  omega

private lemma sum_take_map_intCast (p : ℕ) (l : List ℤ) (k : ℕ) :
    (((l.map (fun x : ℤ => (x : ZMod p))).take k).sum) = ((l.take k).sum : ZMod p) := by
  rw [← List.map_take]
  exact (map_list_sum (Int.castAddHom (ZMod p)) (l.take k)).symm

private lemma sum_take_map_neg_cast (p : ℕ) (l : List ℤ) (k : ℕ) :
    (((l.map (fun x : ℤ => -(x : ZMod p))).take k).sum) = -((l.take k).sum : ZMod p) := by
  rw [← List.map_take]
  have he : (l.take k).map (fun x : ℤ => -(x : ZMod p)) =
      ((l.take k).map (fun x : ℤ => (x : ZMod p))).map Neg.neg := by simp only [List.map_map]; rfl
  rw [he, ← List.sum_neg]
  congr 1
  exact (map_list_sum (Int.castAddHom (ZMod p)) (l.take k)).symm

private def initialSumsMod (p : ℕ) (l : List ℤ) : Finset (ZMod p) :=
  (Finset.range (l.length + 1)).image (fun k => ((l.take k).sum : ZMod p))

private lemma mem_initialSumsMod {p : ℕ} (l : List ℤ) (k : ℕ) (hk : k ≤ l.length) :
    ((l.take k).sum : ZMod p) ∈ initialSumsMod p l := by
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

private lemma initialSumsMod_card (p : ℕ) (l : List ℤ) : (initialSumsMod p l).card ≤ l.length + 1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

private def weakCross (d : ℤ) (l r : List ℤ) : Prop :=
  ∀ k ≤ l.length, ∀ j ≤ r.length, 0 < k + j →
    d + (l.take k).sum - (r.take j).sum = 0 → k = l.length ∧ j = r.length

private lemma crossValid_weak {d : ℤ} {l r : List ℤ} (h : crossValid d l r) : weakCross d l r :=
  fun k hk j hj _ => h k hk j hj

private lemma signed_cross_nonzero_mod (p : ℕ) (d : ℤ) (l r : List ℤ)
    (hpos : ∀ x ∈ l, 0 < x) (hneg : ∀ x ∈ r, 0 < x)
    (hsmall : |d| + l.sum + r.sum < p) (hc : weakCross d l r)
    (k j : ℕ) (hk : k ≤ l.length) (hj : j ≤ r.length)
    (hnonempty : 0 < k + j) (hproper : k ≠ l.length ∨ j ≠ r.length) :
    (d : ZMod p) + ((l.take k).sum : ZMod p) - ((r.take j).sum : ZMod p) ≠ 0 := by
  have hl0 := positive_sum_nonneg (l.take k) (fun x hx => hpos x (List.mem_of_mem_take hx))
  have hr0 := positive_sum_nonneg (r.take j) (fun x hx => hneg x (List.mem_of_mem_take hx))
  have h1 := positive_take_sum_le l hpos k
  have h2 := positive_take_sum_le r hneg j
  have hnz : d + (l.take k).sum - (r.take j).sum ≠ 0 := by
    intro h
    have he := hc k hk j hj hnonempty h
    exact hproper.elim (fun hn => hn he.1) (fun hn => hn he.2)
  have ha : |d + (l.take k).sum - (r.take j).sum| < p := by
    have hh := abs_sub (d + (l.take k).sum) (r.take j).sum
    have hh' := abs_add_le d (l.take k).sum
    rw [abs_of_nonneg hr0] at hh
    rw [abs_of_nonneg hl0] at hh'
    omega
  have h := integer_cast_nonzero_of_abs_lt p _ ha hnz
  simpa only [Int.cast_sub, Int.cast_add] using h

private lemma concatenate_valid (p : ℕ) (d : ℤ) (l r : List ℤ) (core : List (ZMod p))
    (hpos : ∀ x ∈ l, 0 < x) (hneg : ∀ x ∈ r, 0 < x)
    (hsmall : |d| + l.sum + r.sum < p) (hc : weakCross d l r)
    (hcSum : core.sum = (d : ZMod p))
    (hcore : ∀ i j : ℕ, i < j → j ≤ core.length →
      (core.take j).sum - (core.take i).sum ≠ 0)
    (hleft : ∀ k : ℕ, 0 < k → k < core.length →
      (core.take k).sum ∉ (initialSumsMod p l).image (fun x => -x))
    (hright : ∀ k : ℕ, 0 < k → k < core.length →
      core.sum - (core.take k).sum ∉ initialSumsMod p r) :
    (((l.reverse.map (fun x : ℤ => (x : ZMod p))) ++ core ++
      r.map (fun x : ℤ => -(x : ZMod p))).scanl (fun x y => x + y) 0).tail.Nodup := by
  let a := (l.reverse.map (fun x : ℤ => (x : ZMod p))) ++ core ++ r.map (fun x : ℤ => -(x : ZMod p))
  have hl0 := positive_sum_nonneg l hpos
  have hr0 := positive_sum_nonneg r hneg
  have hlp : l.sum < p := by have := abs_nonneg d; omega
  have hrp : r.sum < p := by have := abs_nonneg d; omega
  have htake_left (i : ℕ) (hi : i ≤ l.length) :
      (a.take i).sum = (l.sum : ZMod p) - ((l.take (l.length - i)).sum : ZMod p) := by
    dsimp [a]
    rw [List.take_append_of_le_length (by simp only [List.length_append, List.length_map, List.length_reverse]; omega),
      List.take_append_of_le_length (by simpa using hi), sum_take_map_intCast,
      sum_take_reverse l i hi, Int.cast_sub]
  have htake_mid (i : ℕ) (hi : l.length ≤ i) (hj : i ≤ l.length + core.length) :
      (a.take i).sum = (l.sum : ZMod p) + (core.take (i - l.length)).sum := by
    dsimp [a]
    rw [List.take_append_of_le_length (by simpa using hj), List.take_append]
    simp only [List.length_map, List.length_reverse]
    rw [List.take_of_length_le (by simpa using hi), List.sum_append]
    have he : (l.reverse.map (fun x : ℤ => (x : ZMod p))).sum = (l.sum : ZMod p) := by
      calc
        _ = (l.reverse.sum : ZMod p) := (map_list_sum (Int.castAddHom (ZMod p)) l.reverse).symm
        _ = _ := by rw [List.sum_reverse]
    rw [he]
  have htake_right (i : ℕ) (hi : l.length + core.length ≤ i) :
      (a.take i).sum = (l.sum : ZMod p) + (d : ZMod p) -
        ((r.take (i - (l.length + core.length))).sum : ZMod p) := by
    dsimp [a]
    rw [List.take_append]
    simp only [List.length_append, List.length_map, List.length_reverse]
    rw [List.take_of_length_le (by simpa using hi), List.sum_append, List.sum_append,
      sum_take_map_neg_cast]
    have he : (l.reverse.map (fun x : ℤ => (x : ZMod p))).sum = (l.sum : ZMod p) := by
      calc
        _ = (l.reverse.sum : ZMod p) := (map_list_sum (Int.castAddHom (ZMod p)) l.reverse).symm
        _ = _ := by rw [List.sum_reverse]
    rw [he, hcSum]
    exact (sub_eq_add_neg _ _).symm
  apply valid_list_of_nonzero_intervals
  intro i j hi hij hj heq
  have hj' : j ≤ l.length + core.length + r.length := by simpa [a, Nat.add_assoc] using hj
  have he : (a.take j).sum = (a.take i).sum := sub_eq_zero.mp heq
  by_cases hjL : j ≤ l.length
  · rw [htake_left j hjL, htake_left i (by omega)] at he
    have hpref := positive_prefix_cast_injective p l hpos hlp
      (Nat.sub_le l.length j) (Nat.sub_le l.length i) (sub_right_injective he)
    omega
  by_cases hiR : l.length + core.length ≤ i
  · rw [htake_right j (by omega), htake_right i hiR] at he
    have hpref := positive_prefix_cast_injective p r hneg hrp
      (show j - (l.length + core.length) ≤ r.length by omega)
      (show i - (l.length + core.length) ≤ r.length by omega) (sub_right_injective he)
    omega
  by_cases hiL : i < l.length
  · by_cases hjR : l.length + core.length ≤ j
    · rw [htake_left i hiL.le, htake_right j hjR] at he
      have hn := signed_cross_nonzero_mod p d l r hpos hneg hsmall hc
        (l.length - i) (j - (l.length + core.length)) (Nat.sub_le _ _)
        (by omega) (by omega) (Or.inl (by omega))
      apply hn
      linear_combination he
    · rw [htake_left i hiL.le, htake_mid j (by omega) (by omega)] at he
      have hmem : (core.take (j - l.length)).sum ∈ (initialSumsMod p l).image (fun x => -x) := by
        refine Finset.mem_image.mpr ⟨_, mem_initialSumsMod l (l.length - i) (Nat.sub_le _ _), ?_⟩
        linear_combination -he
      exact hleft _ (by omega) (by omega) hmem
  · by_cases hjR : l.length + core.length < j
    · rw [htake_mid i (by omega) (by omega), htake_right j (by omega)] at he
      have hmem : core.sum - (core.take (i - l.length)).sum ∈ initialSumsMod p r := by
        have hh : core.sum - (core.take (i - l.length)).sum =
            ((r.take (j - (l.length + core.length))).sum : ZMod p) := by
          rw [hcSum]
          linear_combination he
        rw [hh]
        exact mem_initialSumsMod r _ (by omega)
      by_cases hiE : i = l.length
      · subst i
        rw [Nat.sub_self, List.take_zero, List.sum_nil, sub_zero, hcSum] at hmem
        have hn := signed_cross_nonzero_mod p d l r hpos hneg hsmall hc 0
          (j - (l.length + core.length)) (by omega) (by omega) (by omega) (Or.inl (by omega))
        apply hn
        simp only [Nat.sub_self, List.take_zero, List.sum_nil, Int.cast_zero, add_zero] at he ⊢
        linear_combination he
      · exact hright _ (by omega) (by omega) hmem
    · rw [htake_mid i (by omega) (by omega), htake_mid j (by omega) (by omega)] at he
      exact hcore _ _ (by omega) (by omega) (sub_eq_zero.mpr (add_left_cancel he))

private lemma weakCross_append_left (a : ℤ) (l r : List ℤ)
    (_ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) (hr : ∀ x ∈ r, 0 < x)
    (hc : weakCross 0 l r) (ht : l.sum - r.sum ≠ 0 ∨ l = [] ∧ r = [])
    (hs : 0 ≤ l.sum + a - r.sum) : weakCross 0 (l ++ [a]) r := by
  intro k hk j hj hkj hz
  by_cases hkl : k ≤ l.length
  · rw [List.take_append_of_le_length hkl] at hz
    obtain ⟨rfl, rfl⟩ := hc k hkl j hj hkj hz
    simp only [List.take_length, zero_add] at hz
    rcases ht with ht | ⟨rfl, rfl⟩
    · exact (ht hz).elim
    · simp at hkj
  · have he : k = (l ++ [a]).length := by simp at hk ⊢; omega
    subst k
    simp only [List.take_length, List.sum_append, List.sum_singleton, zero_add] at hz
    have heq : j = r.length := by
      by_contra hne
      have hlt := positive_take_sum_lt r hr (lt_of_le_of_ne hj hne)
      omega
    exact ⟨rfl, heq⟩

private lemma weakCross_swap (l r : List ℤ) (h : weakCross 0 l r) : weakCross 0 r l := by
  intro j hj k hk hkj hz
  have hh := h k hk j hj (by omega) (by simp only [zero_add] at hz ⊢; omega)
  exact ⟨hh.2, hh.1⟩

private lemma positive_plain_ordering (P Q : Finset ℤ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x) :
    ∃ l r : List ℤ, l.Nodup ∧ l.toFinset = P ∧ r.Nodup ∧ r.toFinset = Q ∧ weakCross 0 l r := by
  classical
  generalize hsize : P.card + Q.card = n
  induction n using Nat.strong_induction_on generalizing P Q with
  | ind n ih =>
    have choose_left (P Q : Finset ℤ) (hPn : P.Nonempty)
        (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
        (hs : 0 ≤ P.sum id - Q.sum id) (hn : P.card + Q.card = n) :
        ∃ l r : List ℤ, l.Nodup ∧ l.toFinset = P ∧ r.Nodup ∧ r.toFinset = Q ∧ weakCross 0 l r := by
      by_cases hcase : P.card = 1 ∧ Q = ∅
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcase.1
        subst P
        refine ⟨[a], [], by simp, by simp, by simp, hcase.2.symm, ?_⟩
        intro k hk j hj hkj hz
        simp only [List.length_nil] at hj
        have hj0 : j = 0 := by omega
        have hk1 : k = 1 := by simp only [List.length_singleton] at hk; omega
        exact ⟨hk1, hj0⟩
      · have hC : (P.erase (0 + P.sum id - Q.sum id)).Nonempty := by
          by_cases hQn : Q.Nonempty
          · have hsum := positive_finset_sum_pos Q hQ hQn
            exact left_allowable_nonempty P Q 0 hPn (by omega)
          · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQn
            have hPc : 1 < P.card := by
              have hpos := hPn.card_pos
              by_contra hh
              exact hcase ⟨by omega, hQe⟩
            apply Finset.card_pos.mp
            have hh : P.card - 1 ≤ (P.erase (0 + P.sum id - Q.sum id)).card :=
              Finset.pred_card_le_card_erase
            omega
        obtain ⟨a, ha⟩ := hC
        have haP := Finset.mem_of_mem_erase ha
        have hs' : (P.erase a).card + Q.card < n := by
          have := Finset.card_erase_lt_of_mem haP
          omega
        obtain ⟨l, r, hln, hl, hrn, hr, hc⟩ := ih _ hs' (P.erase a) Q
          (fun x hx => hP x (Finset.mem_of_mem_erase hx)) hQ rfl
        have hls := list_sum_of_toFinset hln hl
        have hrs := list_sum_of_toFinset hrn hr
        have hps : (P.erase a).sum id = P.sum id - a := Finset.sum_erase_eq_sub haP
        have ht : l.sum - r.sum ≠ 0 := by
          have hne := (Finset.mem_erase.mp ha).1
          rw [hls, hrs, hps]
          simp only [zero_add] at hne
          omega
        have ho := append_singleton_ordering P a haP l hln hl
        refine ⟨l ++ [a], r, ho.1, ho.2, hrn, hr, ?_⟩
        apply weakCross_append_left a l r (hP a haP) (list_pos_of_toFinset hl
          (fun x hx => hP x (Finset.mem_of_mem_erase hx))) (list_pos_of_toFinset hr hQ)
          hc (Or.inl ht)
        rw [hls, hrs, hps]
        omega
    by_cases hPn : P.Nonempty
    · by_cases hs : 0 ≤ P.sum id - Q.sum id
      · exact choose_left P Q hPn hP hQ hs hsize
      · have hQn : Q.Nonempty := by
          by_contra h
          have he := Finset.not_nonempty_iff_eq_empty.mp h
          have hsum := positive_finset_sum_nonneg P hP
          simp only [he, Finset.sum_empty, sub_zero] at hs
          omega
        obtain ⟨r, l, hrn, hr, hln, hl, hc⟩ := choose_left Q P hQn hQ hP (by omega) (by omega)
        exact ⟨l, r, hln, hl, hrn, hr, weakCross_swap r l hc⟩
    · have hPe := Finset.not_nonempty_iff_eq_empty.mp hPn
      subst P
      by_cases hQn : Q.Nonempty
      · have hsum := positive_finset_sum_nonneg Q hQ
        obtain ⟨r, l, hrn, hr, hln, hl, hc⟩ := choose_left Q ∅ hQn hQ hP (by simpa using hsum)
          (by simpa [Nat.add_comm] using hsize)
        exact ⟨l, r, hln, hl, hrn, hr, weakCross_swap r l hc⟩
      · have hQe := Finset.not_nonempty_iff_eq_empty.mp hQn
        subst Q
        exact ⟨[], [], by simp, by simp, by simp, by simp,
          fun k hk j hj hkj hz => by simp only [List.length_nil] at *; omega⟩

private def blockUnion {G : Type*} [DecidableEq G] (blocks : List (Finset G)) : Finset G :=
  blocks.toFinset.biUnion id

private def blockSum {G : Type*} [AddCommMonoid G] (blocks : List (Finset G)) : G :=
  (blocks.map (fun D => D.sum id)).sum

private lemma blockUnion_nil {G : Type*} [DecidableEq G] : blockUnion ([] : List (Finset G)) = ∅ := by
  simp [blockUnion]

private lemma blockUnion_cons {G : Type*} [DecidableEq G] (D : Finset G) (blocks : List (Finset G)) :
    blockUnion (D :: blocks) = D ∪ blockUnion blocks := by simp [blockUnion]

private lemma blockUnion_append {G : Type*} [DecidableEq G] (B C : List (Finset G)) :
    blockUnion (B ++ C) = blockUnion B ∪ blockUnion C := by
  ext x
  simp [blockUnion, Finset.mem_biUnion, or_and_right, exists_or]

private lemma mem_blockUnion {G : Type*} [DecidableEq G] (blocks : List (Finset G)) (x : G) :
    x ∈ blockUnion blocks ↔ ∃ D ∈ blocks, x ∈ D := by simp [blockUnion]

private lemma block_subset_union {G : Type*} [DecidableEq G] {blocks : List (Finset G)}
    {D : Finset G} (hD : D ∈ blocks) : D ⊆ blockUnion blocks :=
  fun x hx => (mem_blockUnion blocks x).mpr ⟨D, hD, hx⟩

private lemma disjoint_blockUnion {G : Type*} [DecidableEq G] {blocks : List (Finset G)} {A : Finset G}
    (h : ∀ D ∈ blocks, Disjoint A D) : Disjoint A (blockUnion blocks) := by
  apply Finset.disjoint_left.mpr
  intro x hxA hx
  obtain ⟨D, hD, hxD⟩ := (mem_blockUnion blocks x).mp hx
  exact Finset.disjoint_left.mp (h D hD) hxA hxD

private lemma blockUnion_sum {G : Type*} [DecidableEq G] [AddCommMonoid G] (blocks : List (Finset G))
    (h : blocks.Pairwise Disjoint) : (blockUnion blocks).sum id = blockSum blocks := by
  induction blocks with
  | nil => simp [blockUnion, blockSum]
  | cons D blocks ih =>
    have hh := List.pairwise_cons.mp h
    rw [blockUnion_cons, Finset.sum_union (disjoint_blockUnion hh.1), ih hh.2]
    simp [blockSum]

private lemma pairwise_disjoint_get {G : Type*} (blocks : List (Finset G))
    (h : blocks.Pairwise Disjoint) {i j : Fin blocks.length} (hij : i ≠ j) :
    Disjoint (blocks.get i) (blocks.get j) := by
  classical
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact h.rel_get_of_lt hij
  · exact (h.rel_get_of_lt hji).symm

private lemma indexed_block_injective {s : ℕ} {G : Type*}
    (D : Fin s → Finset G) (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    Function.Injective (fun a : Σ i : Fin s, Fin (D i).card =>
      ((D a.1).equivFin.symm a.2 : G)) := by
  classical
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  change ((D i).equivFin.symm a : G) = ((D j).equivFin.symm b : G) at he
  have hij : i = j := by
    by_contra hne
    have ha := ((D i).equivFin.symm a).property
    have hb := ((D j).equivFin.symm b).property
    exact Finset.disjoint_left.mp (hd i j hne) ha (he.symm ▸ hb)
  subst j
  have hab : a = b := (D i).equivFin.symm.injective (Subtype.ext he)
  subst b
  rfl

private def layoutKey {s : ℕ} {G : Type*} (D : Fin s → Finset G) (a : Σ i : Fin s, Fin (D i).card) :
    ℕ ×ₗ ℕ := toLex (if a.2.val < (D a.1).card / 2 then a.1.val else a.1.val + s, a.2.val)

private lemma layoutKey_injective {s : ℕ} {G : Type*} (D : Fin s → Finset G) :
    Function.Injective (layoutKey D) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h1 := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).1) he
  have h2 := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) he
  change a.val = b.val at h2
  dsimp [layoutKey] at h1
  split_ifs at h1 <;> have hi := i.isLt <;> have hj := j.isLt
  all_goals
    have hij : i = j := Fin.ext (by omega)
    subst j
    have hab : a = b := Fin.ext h2
    subst b
    rfl

private noncomputable def layoutEnum {s : ℕ} {G : Type*} (D : Fin s → Finset G) :
    Fin (Fintype.card (Σ i : Fin s, Fin (D i).card)) ≃ (Σ i : Fin s, Fin (D i).card) := by
  let S := Finset.univ.image (layoutKey D)
  have hc : S.card = Fintype.card (Σ i : Fin s, Fin (D i).card) := by
    rw [Finset.card_image_of_injective _ (layoutKey_injective D), Finset.card_univ]
  let inv : S ≃ (Σ i : Fin s, Fin (D i).card) :=
    (Equiv.ofBijective (fun a : Σ i : Fin s, Fin (D i).card =>
      (⟨layoutKey D a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩ : S))
      ⟨fun a b h => layoutKey_injective D (congrArg Subtype.val h), by
        rintro ⟨x, hx⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨a, rfl⟩⟩).symm
  exact (S.orderIsoOfFin hc).toEquiv.trans inv

private noncomputable def blockValue {s : ℕ} {G : Type*} (D : Fin s → Finset G)
    (a : Σ b : Fin s, Fin (D b).card) : G := ((D a.1).equivFin.symm a.2 : G)

private lemma blockValue_mem {s : ℕ} {G : Type*} (D : Fin s → Finset G)
    (a : Σ b : Fin s, Fin (D b).card) : blockValue D a ∈ D a.1 :=
  ((D a.1).equivFin.symm a.2).property

private lemma blockValue_enum_symm {s : ℕ} {G : Type*} (D : Fin s → Finset G)
    (b : Fin s) (k : Fin (D b).card) :
    blockValue D (layoutEnum D ((layoutEnum D).symm ⟨b, k⟩)) = ((D b).equivFin.symm k : G) := by
  rw [Equiv.apply_symm_apply]
  rfl

private def fiberEquivInv {s n : ℕ} (m : Fin s → ℕ) (e : Fin n ≃ (Σ b : Fin s, Fin (m b)))
    (b : Fin s) (i : Fin (m b)) : {j : Fin n // (e j).1 = b} :=
  ⟨e.symm ⟨b, i⟩, by simp⟩

private lemma fiberEquivInv_bijective {s n : ℕ} (m : Fin s → ℕ) (e : Fin n ≃ (Σ b : Fin s, Fin (m b)))
    (b : Fin s) : Function.Bijective (fiberEquivInv m e b) := by
  constructor
  · intro a a' he
    have hh := congrArg (fun j : {j : Fin n // (e j).1 = b} => e j.val) he
    simp only [fiberEquivInv, Equiv.apply_symm_apply, Sigma.mk.injEq, heq_eq_eq] at hh
    exact hh.2
  · rintro ⟨i, hi⟩
    generalize h : e i = z
    obtain ⟨j, k⟩ := z
    have hj : j = b := by simpa only [h] using hi
    subst j
    refine ⟨k, Subtype.ext ?_⟩
    exact e.symm_apply_eq.mpr h.symm

private noncomputable def layoutFiberEquiv {s n : ℕ} (m : Fin s → ℕ)
    (e : Fin n ≃ (Σ b : Fin s, Fin (m b))) (b : Fin s) :
    Fin (m b) ≃ {j : Fin n // (e j).1 = b} :=
  Equiv.ofBijective (fiberEquivInv m e b) (fiberEquivInv_bijective m e b)

private lemma layoutEnum_monotone {s : ℕ} {G : Type*} (D : Fin s → Finset G) :
    Monotone (fun i => (ofLex (layoutKey D (layoutEnum D i))).1) := by
  classical
  let S := Finset.univ.image (layoutKey D)
  have hc : S.card = Fintype.card (Σ i : Fin s, Fin (D i).card) := by
    rw [Finset.card_image_of_injective _ (layoutKey_injective D), Finset.card_univ]
  let e := S.orderIsoOfFin hc
  let F := fun a : Σ b : Fin s, Fin (D b).card =>
    (⟨layoutKey D a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩ : S)
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      exact layoutKey_injective D (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a, rfl⟩
  have heq (i) : layoutKey D (layoutEnum D i) = (e i).val := by
    change (F ((Equiv.ofBijective F hF).symm (e i))).val = (e i).val
    exact congrArg Subtype.val ((Equiv.ofBijective F hF).apply_symm_apply (e i))
  intro i j hij
  dsimp only
  rw [heq i, heq j]
  have he : (e i).val ≤ (e j).val := e.monotone hij
  rcases Prod.Lex.le_iff.mp he with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

private lemma layoutEnum_label {s : ℕ} {G : Type*} (D : Fin s → Finset G)
    (i : Fin (Fintype.card (Σ b : Fin s, Fin (D b).card))) (b : Fin s) :
    (layoutEnum D i).1 = b ↔
      (ofLex (layoutKey D (layoutEnum D i))).1 = b.val ∨
      (ofLex (layoutKey D (layoutEnum D i))).1 = b.val + s := by
  generalize he : layoutEnum D i = a
  obtain ⟨c, k⟩ := a
  dsimp [layoutKey]
  split_ifs <;> constructor
  all_goals
    intro h
    first
    | subst c; simp
    | apply Fin.ext; have hc := c.isLt; have hb := b.isLt; omega

private lemma layoutEnum_label_bound {s : ℕ} {G : Type*} (D : Fin s → Finset G)
    (i : Fin (Fintype.card (Σ b : Fin s, Fin (D b).card))) :
    (ofLex (layoutKey D (layoutEnum D i))).1 < 2 * s := by
  generalize he : layoutEnum D i = a
  obtain ⟨c, k⟩ := a
  dsimp [layoutKey]
  split_ifs <;> have h := c.isLt <;> omega

private lemma layoutEnum_fiber_card {s : ℕ} {G : Type*} (D : Fin s → Finset G) (b : Fin s) :
    Fintype.card {i // (layoutEnum D i).1 = b} = (D b).card := by
  have he := Fintype.card_congr (layoutFiberEquiv (fun b => (D b).card) (layoutEnum D) b)
  simpa only [Fintype.card_fin] using he.symm

private lemma layoutEnum_piece_card {s : ℕ} {G : Type*} (D : Fin s → Finset G) (b : Fin s) :
    (pieceSet (fun i => (ofLex (layoutKey D (layoutEnum D i))).1) b.val).card = (D b).card / 2 ∧
      (pieceSet (fun i => (ofLex (layoutKey D (layoutEnum D i))).1) (b.val + s)).card =
        (D b).card - (D b).card / 2 := by
  classical
  let e := layoutEnum D
  let L := fun i => (ofLex (layoutKey D (e i))).1
  let g : Fin (D b).card ↪ Fin (Fintype.card (Σ c : Fin s, Fin (D c).card)) :=
    ⟨fun k => e.symm ⟨b, k⟩, fun a a' h => by
      have hh := congrArg e h
      simp only [Equiv.apply_symm_apply, Sigma.mk.injEq, heq_eq_eq] at hh
      exact hh.2⟩
  have hfirst : pieceSet L b.val = (slotPrefix ((D b).card / 2)).map g := by
    ext i
    constructor
    · intro hi
      have hil : L i = b.val := (Finset.mem_filter.mp hi).2
      have hic : (e i).1 = b := (layoutEnum_label D i b).mpr (Or.inl hil)
      dsimp only [L] at hil
      generalize hei : e i = a at hic hil
      obtain ⟨c, k⟩ := a
      dsimp at hic
      subst c
      have hik : k.val < (D b).card / 2 := by
        change (ofLex (layoutKey D ⟨b, k⟩)).1 = b.val at hil
        dsimp [layoutKey] at hil
        split_ifs at hil with h
        · exact h
        · have := b.isLt; omega
      refine Finset.mem_map.mpr ⟨k, (mem_slotPrefix k).mpr hik, ?_⟩
      exact e.symm_apply_eq.mpr hei.symm
    · rintro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      have hk' := (mem_slotPrefix k).mp hk
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (ofLex (layoutKey D (e (e.symm ⟨b, k⟩)))).1 = b.val
      rw [Equiv.apply_symm_apply]
      simp [layoutKey, hk']
  have hsecond : pieceSet L (b.val + s) = (Finset.univ \ slotPrefix ((D b).card / 2)).map g := by
    ext i
    constructor
    · intro hi
      have hil : L i = b.val + s := (Finset.mem_filter.mp hi).2
      have hic : (e i).1 = b := (layoutEnum_label D i b).mpr (Or.inr hil)
      dsimp only [L] at hil
      generalize hei : e i = a at hic hil
      obtain ⟨c, k⟩ := a
      dsimp at hic
      subst c
      have hik : ¬ k.val < (D b).card / 2 := by
        change (ofLex (layoutKey D ⟨b, k⟩)).1 = b.val + s at hil
        dsimp [layoutKey] at hil
        split_ifs at hil with h
        · have := b.isLt; omega
        · exact h
      refine Finset.mem_map.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [mem_slotPrefix] using hik
      · exact e.symm_apply_eq.mpr hei.symm
    · rintro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      have hk' : ¬ k.val < (D b).card / 2 := by simpa only [mem_slotPrefix] using (Finset.mem_sdiff.mp hk).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (ofLex (layoutKey D (e (e.symm ⟨b, k⟩)))).1 = b.val + s
      rw [Equiv.apply_symm_apply]
      simp [layoutKey, hk']
  constructor
  · rw [hfirst, Finset.card_map, card_slotPrefix (Nat.div_le_self _ _)]
  · rw [hsecond, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, card_slotPrefix (Nat.div_le_self _ _)]

private lemma layoutEnum_fiber_image {s : ℕ} {G : Type*}
    (D : Fin s → Finset G) (b : Fin s) :
    Set.range (fun i : {i // (layoutEnum D i).1 = b} => blockValue D (layoutEnum D i)) = (D b : Set G) := by
  classical
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    change blockValue D (layoutEnum D i) ∈ D b
    have h := blockValue_mem D (layoutEnum D i)
    rwa [i.property] at h
  · intro hx
    let k := (D b).equivFin ⟨x, hx⟩
    let i := (layoutEnum D).symm ⟨b, k⟩
    have hi : (layoutEnum D i).1 = b := by simp [i]
    refine ⟨⟨i, hi⟩, ?_⟩
    change blockValue D (layoutEnum D ((layoutEnum D).symm ⟨b, k⟩)) = x
    rw [blockValue_enum_symm]
    simp [k]

private lemma layoutEnum_union_image {s : ℕ} {G : Type*} [DecidableEq G]
    (D : Fin s → Finset G) :
    (Finset.univ.image (fun i => blockValue D (layoutEnum D i))) = Finset.univ.biUnion D := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(layoutEnum D i).1, blockValue_mem D (layoutEnum D i)⟩
  · rintro ⟨b, hb⟩
    let k := (D b).equivFin ⟨x, hb⟩
    refine ⟨(layoutEnum D).symm ⟨b, k⟩, ?_⟩
    rw [blockValue_enum_symm]
    simp [k]

private lemma layoutEnum_total {s : ℕ} {G : Type*} [AddCommMonoid G]
    (D : Fin s → Finset G) :
    (∑ i, blockValue D (layoutEnum D i)) =
      ∑ b, (D b).sum id := by
  classical
  rw [(layoutEnum D).sum_comp (blockValue D)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b hb
  have he := (D b).equivFin.symm.sum_comp (fun x : D b => (x : G))
  exact he.trans (indexed_interval_sum (D b) id).symm

private lemma indexed_core_ordering {s K R : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (D : Fin s → Finset G) (X Y : Finset G) (delta : G)
    (hs : 2 ≤ s) (hK : 1 ≤ K) (hR : 16 * K ^ 2 ≤ R)
    (hD : ∀ b, AddDissociated (D b : Set G))
    (hdis : ∀ b c, b ≠ c → Disjoint (D b) (D c)) (hsize : ∀ b, R ≤ (D b).card)
    (hsum : (∑ b, (D b).sum id) = delta)
    (hedge : AddDissociated (insert delta
      ((D ⟨0, by omega⟩ : Set G) ∪ (D ⟨s - 1, by omega⟩ : Set G))))
    (hnot : delta ∉ D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩)
    (hcost : ∀ right : Bool,
      let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, by omega⟩
      (∑ x ∈ edgeForbidden X Y delta right, subsetWeight (D b) K x) ≤ (1 : ℝ) / 10)
    (hcount : 2 * ((∑ b, (D b).card) + 1) ^ 2 +
      2 * ((∑ b, (D b).card) + 1) * (X.card + Y.card) < R.choose K) :
    ∃ core : List G, core.Nodup ∧ core.toFinset = Finset.univ.biUnion D ∧ core.sum = delta ∧
      core.length = ∑ b, (D b).card ∧
      (∀ i j : ℕ, i < j → j ≤ core.length → (core.take j).sum - (core.take i).sum ≠ 0) ∧
      (∀ k : ℕ, 0 < k → k < core.length → (core.take k).sum ∉ X) ∧
      (∀ k : ℕ, 0 < k → k < core.length → core.sum - (core.take k).sum ∉ Y) := by
  classical
  let n := Fintype.card (Σ b : Fin s, Fin (D b).card)
  let C : Fin n → Fin s := fun i => (layoutEnum D i).1
  let L : Fin n → ℕ := fun i => (ofLex (layoutKey D (layoutEnum D i))).1
  let f : Fin n ↪ G := ⟨fun i => blockValue D (layoutEnum D i),
    (indexed_block_injective D hdis).comp (layoutEnum D).injective⟩
  have hn : n = ∑ b, (D b).card := by simp [n, Fintype.card_sigma]
  have hCs : ∀ b, Fintype.card {i : Fin n // C i = b} = (D b).card := layoutEnum_fiber_card D
  have himage : ∀ b, (originalSet C b).map f = D b := by
    intro b
    apply Finset.coe_injective
    have hrange := layoutEnum_fiber_image D b
    rw [← hrange]
    ext x
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, originalSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
  have hpieces : ∀ t < 2 * s, K ≤ (pieceSet L t).card := by
    intro t ht
    have hs0 : 0 < s := by omega
    let b : Fin s := ⟨t % s, Nat.mod_lt _ hs0⟩
    have hbsize := hsize b
    have hKr : 2 * K ≤ R := by nlinarith
    have hp := layoutEnum_piece_card D b
    rcases residue_two hs0 ht with h | h
    · change t = b.val at h
      rw [h, hp.1]
      omega
    · change t = b.val + s at h
      rw [h, hp.2]
      omega
  have hdc : ∀ b, AddDissociated (Set.range (fun i : {i : Fin n // C i = b} => f i)) := by
    intro b
    change AddDissociated (Set.range (fun i : {i : Fin n // (layoutEnum D i).1 = b} =>
      blockValue D (layoutEnum D i)))
    rw [layoutEnum_fiber_image]
    exact hD b
  have hec : AddDissociated (insert delta
      (Set.range (fun i : {i : Fin n // C i = ⟨0, by omega⟩} => f i) ∪
       Set.range (fun i : {i : Fin n // C i = ⟨s - 1, by omega⟩} => f i))) := by
    change AddDissociated (insert delta
      (Set.range (fun i : {i : Fin n // (layoutEnum D i).1 = ⟨0, by omega⟩} => blockValue D (layoutEnum D i)) ∪
       Set.range (fun i : {i : Fin n // (layoutEnum D i).1 = ⟨s - 1, by omega⟩} => blockValue D (layoutEnum D i))))
    rw [layoutEnum_fiber_image, layoutEnum_fiber_image]
    exact hedge
  have hnc : ∀ i, C i = ⟨0, by omega⟩ ∨ C i = ⟨s - 1, by omega⟩ → f i ≠ delta := by
    intro i hi he
    have hm := blockValue_mem D (layoutEnum D i)
    have he' : blockValue D (layoutEnum D i) = delta := he
    rw [he'] at hm
    change delta ∈ D (C i) at hm
    apply hnot
    rcases hi with hi | hi
    · exact Finset.mem_union_left _ (by simpa only [hi] using hm)
    · exact Finset.mem_union_right _ (by simpa only [hi] using hm)
  have hcost' : ∀ right : Bool,
      let b : Fin s := if right then ⟨s - 1, by omega⟩ else ⟨0, by omega⟩
      (∑ x ∈ edgeForbidden X Y delta right, subsetWeight ((originalSet C b).map f) K x) ≤ (1 : ℝ) / 10 := by
    intro right
    dsimp only
    rw [himage]
    exact hcost right
  obtain ⟨g, hginj, hgu, hgs, hgi, hgl, hgr⟩ := core_complete_ordering L C f X Y delta
    (layoutEnum_monotone D) (layoutEnum_label_bound D) (layoutEnum_label D) hs hK hpieces hdc
    (fun b => (hsize b).trans_eq (hCs b).symm) hR ((layoutEnum_total D).trans hsum) hec hnc hcost'
    (by rw [hn]; nlinarith [hcount])
  refine ⟨List.ofFn g, List.nodup_ofFn.mpr hginj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : (List.ofFn g).toFinset = Finset.univ.image g := by ext x; simp [List.mem_ofFn]
    rw [he, hgu, Finset.map_eq_image]
    exact layoutEnum_union_image D
  · simpa only [List.sum_ofFn] using hgs
  · simpa only [List.length_ofFn] using hn
  · intro i j hij hj
    have hj' : j ≤ n := by simpa only [List.length_ofFn] using hj
    rw [sum_ofFn_take g j hj', sum_ofFn_take g i (by omega),
      ← Finset.sum_sdiff_eq_sub (slotPrefix_mono hij.le)]
    exact hgi i j hij hj'
  · intro k hk hkn
    rw [sum_ofFn_take g k (by simpa using hkn.le)]
    exact hgl k hk (by simpa using hkn)
  · intro k hk hkn
    rw [List.sum_ofFn, sum_ofFn_take g k (by simpa using hkn.le)]
    have he : (∑ i ∈ intervalMask n k n, g i) = (∑ i, g i) - ∑ i ∈ slotPrefix k, g i := by
      rw [intervalMask, Finset.sum_sdiff_eq_sub (slotPrefix_mono (by simpa using hkn.le))]
      have hu : slotPrefix (n := n) n = Finset.univ := by ext i; simp [slotPrefix]
      rw [hu]
    rw [← he]
    exact hgr k hk (by simpa using hkn)

private lemma sum_weights_image_le {G : Type*} [DecidableEq G] (S : Finset G) (f : G → G) (w : G → ℝ)
    (hw : ∀ x, 0 ≤ w x) : (∑ x ∈ S.image f, w x) ≤ ∑ x ∈ S, w (f x) :=
  Finset.sum_image_le_of_nonneg (fun x _ => hw x)

private lemma sum_weights_union_le {G : Type*} [DecidableEq G] (S T : Finset G) (w : G → ℝ)
    (hw : ∀ x, 0 ≤ w x) : (∑ x ∈ S ∪ T, w x) ≤ (∑ x ∈ S, w x) + ∑ x ∈ T, w x := by
  have hh := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  have hn : 0 ≤ ∑ x ∈ S ∩ T, w x := Finset.sum_nonneg (fun x _ => hw x)
  linarith

private lemma edge_weights_le {p : ℕ} (l r : List ℤ) (D _F : Finset (ZMod p)) (K : ℕ) (delta : ZMod p) :
    (∑ x ∈ edgeForbidden ((initialSumsMod p l).image Neg.neg) (initialSumsMod p r) delta false,
      subsetWeight D K x) ≤
        prefixCost (fun z => subsetWeight D K (-(z : ZMod p))) l + subsetWeight D K (-(l.sum : ZMod p)) +
        prefixCost (fun z => subsetWeight D K (delta - (z : ZMod p))) r +
          subsetWeight D K (delta - (r.sum : ZMod p)) := by
  classical
  have h1 := sum_weights_image_le (initialSumsMod p l) Neg.neg (subsetWeight D K) (subsetWeight_nonneg D K)
  have h2 := sum_weights_image_le (initialSumsMod p r) (fun x => delta - x) (subsetWeight D K)
    (subsetWeight_nonneg D K)
  have hc1 := sum_prefix_weights_le_cost l (fun x => subsetWeight D K (-x)) (fun x => subsetWeight_nonneg D K _)
  have hc2 := sum_prefix_weights_le_cost r (fun x => subsetWeight D K (delta - x)) (fun x => subsetWeight_nonneg D K _)
  have hu : (∑ x ∈ (initialSumsMod p l).image Neg.neg ∪ (initialSumsMod p r).image (fun x => delta - x),
      subsetWeight D K x) ≤
      (∑ x ∈ (initialSumsMod p l).image Neg.neg, subsetWeight D K x) +
        ∑ x ∈ (initialSumsMod p r).image (fun x => delta - x), subsetWeight D K x := by
    exact sum_weights_union_le _ _ _ (subsetWeight_nonneg D K)
  change (∑ x ∈ (initialSumsMod p l).image Neg.neg ∪ (initialSumsMod p r).image (fun x => delta - x),
    subsetWeight D K x) ≤ _
  dsimp only [initialSumsMod] at h1 h2 hu ⊢
  linarith

private lemma edge_weights_right_le {p : ℕ} (l r : List ℤ) (F : Finset (ZMod p)) (K : ℕ) (delta : ZMod p) :
    (∑ x ∈ edgeForbidden ((initialSumsMod p l).image Neg.neg) (initialSumsMod p r) delta true,
      subsetWeight F K x) ≤
        prefixCost (fun z => subsetWeight F K (z : ZMod p)) r + subsetWeight F K (r.sum : ZMod p) +
        prefixCost (fun z => subsetWeight F K (delta + (z : ZMod p))) l +
          subsetWeight F K (delta + (l.sum : ZMod p)) := by
  classical
  have h1 := sum_prefix_weights_le_cost r (subsetWeight F K) (subsetWeight_nonneg F K)
  have h2 := sum_prefix_weights_le_cost l (fun x => subsetWeight F K (delta + x))
    (fun x => subsetWeight_nonneg F K _)
  have him : ((initialSumsMod p l).image Neg.neg).image (fun x => delta - x) =
      (initialSumsMod p l).image (fun x => delta + x) := by
    rw [Finset.image_image]
    congr 1
    funext x
    exact sub_neg_eq_add _ _
  change (∑ x ∈ initialSumsMod p r ∪ ((initialSumsMod p l).image Neg.neg).image (fun x => delta - x),
    subsetWeight F K x) ≤ _
  rw [him]
  have h3 := sum_weights_image_le (initialSumsMod p l) (fun x => delta + x) (subsetWeight F K)
    (subsetWeight_nonneg F K)
  have hu : (∑ x ∈ initialSumsMod p r ∪ (initialSumsMod p l).image (fun x => delta + x), subsetWeight F K x) ≤
      (∑ x ∈ initialSumsMod p r, subsetWeight F K x) +
        ∑ x ∈ (initialSumsMod p l).image (fun x => delta + x), subsetWeight F K x :=
    sum_weights_union_le _ _ _ (subsetWeight_nonneg F K)
  dsimp only [initialSumsMod] at h3 hu ⊢
  linarith

private lemma prefixCost_add (u v : ℤ → ℝ) (l : List ℤ) :
    prefixCost (fun x => u x + v x) l = prefixCost u l + prefixCost v l := by
  simp [prefixCost, Finset.sum_add_distrib]

private lemma prefixCost_nonneg (w : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x) (l : List ℤ) :
    0 ≤ prefixCost w l := Finset.sum_nonneg (fun _ _ => hw _)

private lemma weighted_ends_cost_halved (P Q : Finset ℤ) (d : ℤ)
    (SP SQ : Finset ℤ) (wP wQ : ℤ → ℝ) (K r : ℕ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
    (hd : 0 < d) (hdQ : d ∉ Q) (hdSum : P.Nonempty → d ≠ Q.sum id)
    (hK : 1 ≤ K) (hr : 100000000 * K ^ 2 ≤ r)
    (hwP : ∀ x, 0 ≤ wP x ∧ wP x ≤ 4 / r) (hwQ : ∀ x, 0 ≤ wQ x ∧ wQ x ≤ 4 / r)
    (hsP : ∀ x ∉ SP, wP x = 0) (hsQ : ∀ x ∉ SQ, wQ x = 0)
    (hmP : (∑ x ∈ SP, wP x) ≤ 2 * K) (hmQ : (∑ x ∈ SQ, wQ x) ≤ 2 * K) :
    ∃ l q : List ℤ, l.Nodup ∧ l.toFinset = P ∧ q.Nodup ∧ q.toFinset = Q ∧
      crossValid d l q ∧ prefixCost wP l + wP l.sum ≤ (1 : ℝ) / 20 ∧
      prefixCost wQ q + wQ q.sum ≤ (1 : ℝ) / 20 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hrr : (100000000 : ℝ) * (K : ℝ) ^ 2 ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by nlinarith
  obtain ⟨l, q, hln, hl, hqn, hq, hcross, hlc, hqc⟩ :=
    ordered_positive_ends P Q d SP SQ wP wQ (100 * K) (4 / r) hP hQ hd hdQ hdSum
      (by positivity) (by positivity) hwP hwQ hsP hsQ
  have cost (S : Finset ℤ) (w : ℤ → ℝ) (T : Finset ℤ) (l : List ℤ)
      (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 4 / r) (hm : (∑ x ∈ S, w x) ≤ 2 * K)
      (hc : prefixCost w l ≤ massBelow S w (T.sum id) / (100 * K) +
        skipBudget (100 * K) T.card * (4 / r)) :
      prefixCost w l + w l.sum ≤ (1 : ℝ) / 20 := by
    have hm' : massBelow S w (T.sum id) ≤ 2 * K := by
      refine le_trans ?_ hm
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro x hx _
      exact (hw x).1
    have hb := skipBudget_le (100 * K) T.card
    have hpw := (hw l.sum).2
    have hmass : massBelow S w (T.sum id) / (100 * K) ≤ (1 : ℝ) / 50 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 100 * K)).mpr
      nlinarith
    have hbound : (5 + (100 * (K : ℝ)) ^ 2) * (4 / r) + 4 / r ≤ (3 : ℝ) / 100 := by
      apply (le_of_mul_le_mul_right _ hrpos)
      field_simp
      nlinarith [sq_nonneg (K : ℝ)]
    have hb' := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 4 / r)
    linarith
  exact ⟨l, q, hln, hl, hqn, hq, hcross, cost SP wP P l hwP hmP hlc,
    cost SQ wQ Q q hwQ hmQ hqc⟩

private lemma sum_pullback_signed {p : ℕ} [NeZero p] (S : Finset ℤ) (D F : Finset (ZMod p)) (K : ℕ) (d : ZMod p)
    (hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) S) :
    (∑ z ∈ S, (fun z : ℤ => subsetWeight D K (-(z : ZMod p)) + subsetWeight F K (d + (z : ZMod p))) z) ≤ 2 * K := by
  have h1 := (finite_weight_pullback S (fun z : ℤ => -(z : ZMod p))
    (by intro x hx y hy he; exact hinj hx hy (neg_injective he))
    (subsetWeight D K) (subsetWeight_nonneg D K)).trans (subsetWeight_total D K)
  have h2 := (finite_weight_pullback S (fun z : ℤ => d + (z : ZMod p))
    (by intro x hx y hy he; exact hinj hx hy (add_left_cancel he))
    (subsetWeight F K) (subsetWeight_nonneg F K)).trans (subsetWeight_total F K)
  rw [Finset.sum_add_distrib]
  linarith

private lemma sum_pullback_signed_right {p : ℕ} [NeZero p] (S : Finset ℤ) (D F : Finset (ZMod p)) (K : ℕ) (d : ZMod p)
    (hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) S) :
    (∑ z ∈ S, (fun z : ℤ => subsetWeight F K (z : ZMod p) + subsetWeight D K (d - (z : ZMod p))) z) ≤ 2 * K := by
  have h1 := (finite_weight_pullback S (fun z : ℤ => (z : ZMod p)) hinj
    (subsetWeight F K) (subsetWeight_nonneg F K)).trans (subsetWeight_total F K)
  have h2 := (finite_weight_pullback S (fun z : ℤ => d - (z : ZMod p))
    (by intro x hx y hy he; exact hinj hx hy (sub_right_injective he))
    (subsetWeight D K) (subsetWeight_nonneg D K)).trans (subsetWeight_total D K)
  rw [Finset.sum_add_distrib]
  linarith

private lemma positive_ends_for_blocks (p : ℕ) [Fact p.Prime] (P Q : Finset ℤ) (d : ℤ)
    (D F : Finset (ZMod p)) (K R : ℕ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
    (hd : 0 < d) (hdQ : d ∉ Q) (hdSum : P.Nonempty → d ≠ Q.sum id)
    (hsmall : |d| + P.sum id + Q.sum id < p)
    (hD : AddDissociated (D : Set (ZMod p))) (hF : AddDissociated (F : Set (ZMod p)))
    (hDs : R ≤ D.card) (hFs : R ≤ F.card) (hK : 1 ≤ K) (hR : 100000000 * K ^ 2 ≤ R) :
    ∃ l r : List ℤ, l.Nodup ∧ l.toFinset = P ∧ r.Nodup ∧ r.toFinset = Q ∧ crossValid d l r ∧
      (∑ x ∈ edgeForbidden ((initialSumsMod p l).image Neg.neg) (initialSumsMod p r) (d : ZMod p) false,
        subsetWeight D K x) ≤ (1 : ℝ) / 10 ∧
      (∑ x ∈ edgeForbidden ((initialSumsMod p l).image Neg.neg) (initialSumsMod p r) (d : ZMod p) true,
        subsetWeight F K x) ≤ (1 : ℝ) / 10 := by
  classical
  let S := Finset.Icc (0 : ℤ) (p - 1)
  let wP := fun z : ℤ => if z ∈ S then
    subsetWeight D K (-(z : ZMod p)) + subsetWeight F K ((d : ZMod p) + (z : ZMod p)) else 0
  let wQ := fun z : ℤ => if z ∈ S then
    subsetWeight F K (z : ZMod p) + subsetWeight D K ((d : ZMod p) - (z : ZMod p)) else 0
  have hRp : 0 < R := by nlinarith
  have hKD : 4 * K ≤ D.card := by nlinarith
  have hKF : 4 * K ≤ F.card := by nlinarith
  have boundD (x : ZMod p) : subsetWeight D K x ≤ 2 / R :=
    (subsetWeight_le D hD K hK hKD x).trans (div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast hRp) (by exact_mod_cast hDs))
  have boundF (x : ZMod p) : subsetWeight F K x ≤ 2 / R :=
    (subsetWeight_le F hF K hK hKF x).trans (div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast hRp) (by exact_mod_cast hFs))
  have hwP (x : ℤ) : 0 ≤ wP x ∧ wP x ≤ 4 / R := by
    dsimp [wP]
    split_ifs
    · exact ⟨add_nonneg (subsetWeight_nonneg D K _) (subsetWeight_nonneg F K _), by
        have h1 := boundD (-(x : ZMod p)); have h2 := boundF ((d : ZMod p) + (x : ZMod p))
        calc
          _ ≤ 2 / (R : ℝ) + 2 / R := add_le_add h1 h2
          _ = _ := by ring⟩
    · exact ⟨le_rfl, by positivity⟩
  have hwQ (x : ℤ) : 0 ≤ wQ x ∧ wQ x ≤ 4 / R := by
    dsimp [wQ]
    split_ifs
    · exact ⟨add_nonneg (subsetWeight_nonneg F K _) (subsetWeight_nonneg D K _), by
        have h1 := boundF (x : ZMod p); have h2 := boundD ((d : ZMod p) - (x : ZMod p))
        calc
          _ ≤ 2 / (R : ℝ) + 2 / R := add_le_add h1 h2
          _ = _ := by ring⟩
    · exact ⟨le_rfl, by positivity⟩
  have hSi : Set.InjOn (fun z : ℤ => (z : ZMod p)) S := by
    intro x hx y hy h
    obtain ⟨hx0, hxp⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy0, hyp⟩ := Finset.mem_Icc.mp hy
    have he := (ZMod.intCast_eq_intCast_iff' x y p).mp h
    rwa [Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hy0 (by omega)] at he
  have hmP : (∑ z ∈ S, wP z) ≤ 2 * K := by
    have hh := sum_pullback_signed S D F K (d : ZMod p) hSi
    simpa only [wP, Finset.sum_ite_mem, Finset.inter_self] using hh
  have hmQ : (∑ z ∈ S, wQ z) ≤ 2 * K := by
    have hh := sum_pullback_signed_right S D F K (d : ZMod p) hSi
    simpa only [wQ, Finset.sum_ite_mem, Finset.inter_self] using hh
  obtain ⟨l, r, hln, hl, hrn, hr, hcross, hcl, hcr⟩ := weighted_ends_cost_halved P Q d S S wP wQ K R
    hP hQ hd hdQ hdSum hK hR hwP hwQ (by intro z hz; simp [wP, hz])
      (by intro z hz; simp [wQ, hz]) hmP hmQ
  have hls := list_sum_of_toFinset hln hl
  have hrs := list_sum_of_toFinset hrn hr
  have hlpos := list_pos_of_toFinset hl hP
  have hrpos := list_pos_of_toFinset hr hQ
  have hlsmall : l.sum < p := by
    have h0 := positive_finset_sum_nonneg Q hQ
    have ha := abs_nonneg d
    omega
  have hrsmall : r.sum < p := by
    have h0 := positive_finset_sum_nonneg P hP
    have ha := abs_nonneg d
    omega
  have hmem (l : List ℤ) (hl : ∀ x ∈ l, 0 < x) (hlp : l.sum < p) (k : ℕ) :
      (l.take k).sum ∈ S := by
    have hlo := positive_sum_nonneg (l.take k) (fun x hx => hl x (List.mem_of_mem_take hx))
    have hup := positive_take_sum_le l hl k
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hwp : prefixCost wP l + wP l.sum =
      prefixCost (fun z => subsetWeight D K (-(z : ZMod p)) +
        subsetWeight F K ((d : ZMod p) + (z : ZMod p))) l +
      (subsetWeight D K (-(l.sum : ZMod p)) + subsetWeight F K ((d : ZMod p) + (l.sum : ZMod p))) := by
    have htotal : l.sum ∈ S := by simpa using hmem l hlpos hlsmall l.length
    rw [show wP l.sum = _ from ite_eq_left htotal]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact ite_eq_left (hmem l hlpos hlsmall k)
  have hwq : prefixCost wQ r + wQ r.sum =
      prefixCost (fun z => subsetWeight F K (z : ZMod p) +
        subsetWeight D K ((d : ZMod p) - (z : ZMod p))) r +
      (subsetWeight F K (r.sum : ZMod p) + subsetWeight D K ((d : ZMod p) - (r.sum : ZMod p))) := by
    have htotal : r.sum ∈ S := by simpa using hmem r hrpos hrsmall r.length
    rw [show wQ r.sum = _ from ite_eq_left htotal]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact ite_eq_left (hmem r hrpos hrsmall k)
  rw [hwp, prefixCost_add] at hcl
  rw [hwq, prefixCost_add] at hcr
  have hcn1 := prefixCost_nonneg (fun z => subsetWeight D K (-(z : ZMod p)))
    (fun z => subsetWeight_nonneg D K _) l
  have hcn2 := prefixCost_nonneg (fun z => subsetWeight F K ((d : ZMod p) + (z : ZMod p)))
    (fun z => subsetWeight_nonneg F K _) l
  have hcn3 := prefixCost_nonneg (fun z => subsetWeight F K (z : ZMod p))
    (fun z => subsetWeight_nonneg F K _) r
  have hcn4 := prefixCost_nonneg (fun z => subsetWeight D K ((d : ZMod p) - (z : ZMod p)))
    (fun z => subsetWeight_nonneg D K _) r
  refine ⟨l, r, hln, hl, hrn, hr, hcross, ?_, ?_⟩
  · have hh := edge_weights_le l r D F K (d : ZMod p)
    have hn1 := subsetWeight_nonneg F K ((d : ZMod p) + (l.sum : ZMod p))
    have hn2 := subsetWeight_nonneg F K (r.sum : ZMod p)
    linarith
  · have hh := edge_weights_right_le l r F K (d : ZMod p)
    have hn1 := subsetWeight_nonneg D K (-(l.sum : ZMod p))
    have hn2 := subsetWeight_nonneg D K ((d : ZMod p) - (r.sum : ZMod p))
    linarith

private def HasOrdering {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ (l.scanl (fun x y => x + y) 0).tail.Nodup

private lemma list_map_toFinset {G H : Type*} [DecidableEq G] [DecidableEq H] (l : List G) (f : G → H) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

private lemma scanl_addHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (l : List G) (a : G) :
    (l.map f).scanl (fun x y => x + y) (f a) = (l.scanl (fun x y => x + y) a).map f := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.scanl_cons, ← map_add, ih]

private lemma HasOrdering.map {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] {A : Finset G} (hA : HasOrdering A) (f : G →+ H)
    (hf : Function.Injective f) : HasOrdering (A.image f) := by
  obtain ⟨l, hln, hl, hvalid⟩ := hA
  refine ⟨l.map f, hln.map hf, ?_, ?_⟩
  · rw [list_map_toFinset, hl]
  · rw [← f.map_zero, scanl_addHom, ← List.map_tail]
    exact hvalid.map hf

private lemma HasOrdering.of_addEquiv {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (A : Finset G) (e : G ≃+ H)
    (hA : HasOrdering (A.image e)) : HasOrdering A := by
  have h := hA.map e.symm.toAddMonoidHom e.symm.injective
  have he : (A.image e).image e.symm = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, h⟩
      have he : a = x := by simpa only [AddEquiv.symm_apply_apply] using h
      exact he ▸ ha
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  change HasOrdering ((A.image e).image e.symm) at h
  rw [he] at h
  exact h

private noncomputable def scaleEquiv (p : ℕ) [Fact p.Prime] (u : ZMod p) (hu : u ≠ 0) : ZMod p ≃+ ZMod p where
  toFun x := u * x
  invFun x := u⁻¹ * x
  left_inv x := by
    change u⁻¹ * (u * x) = x
    calc
      _ = (u⁻¹ * u) * x := (mul_assoc _ _ _).symm
      _ = 1 * x := congrArg (· * x) (inv_mul_cancel₀ hu)
      _ = x := one_mul x
  right_inv x := by
    change u * (u⁻¹ * x) = x
    calc
      _ = (u * u⁻¹) * x := (mul_assoc _ _ _).symm
      _ = 1 * x := congrArg (· * x) (mul_inv_cancel₀ hu)
      _ = x := one_mul x
  map_add' x y := mul_add _ _ _

private lemma addDissociated_map {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq H] (D : Finset G) (e : G ≃+ H)
    (hD : AddDissociated (D : Set G)) : AddDissociated (↑(D.image e) : Set H) := by
  classical
  have he : e ⁻¹' (↑(D.image e) : Set H) = (D : Set G) := by
    ext x
    simp
  rw [← e.addDissociated_preimage, he]
  exact hD

private def posImage (p : ℕ) (P : Finset ℤ) : Finset (ZMod p) := P.image (fun x : ℤ => (x : ZMod p))

private def negImage (p : ℕ) (Q : Finset ℤ) : Finset (ZMod p) := Q.image (fun x : ℤ => -(x : ZMod p))

private structure SignedConfig (p : ℕ) (A : Finset (ZMod p)) (R : ℕ) where
  P : Finset ℤ
  Q : Finset ℤ
  d : ℤ
  blocks : List (Finset (ZMod p))
  positive : ∀ x ∈ P, 0 < x
  negative : ∀ x ∈ Q, 0 < x
  small : |d| + P.sum id + Q.sum id < p
  block_size : ∀ D ∈ blocks, R ≤ D.card ∧ AddDissociated (D : Set (ZMod p))
  pairwise : blocks.Pairwise Disjoint
  apart : Disjoint (posImage p P ∪ negImage p Q) (blockUnion blocks)
  cover : (posImage p P ∪ negImage p Q) ∪ blockUnion blocks = A
  total : blockSum blocks = (d : ZMod p)

private lemma positive_image_injective (p : ℕ) (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x)
    (hPs : P.sum id < p) : Set.InjOn (fun x : ℤ => (x : ZMod p)) P := by
  have hsingle (x : ℤ) (hx : x ∈ P) : 0 ≤ x ∧ x < p := by
    refine ⟨(hP x hx).le, ?_⟩
    have hh : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun z hz => (hP z hz).le) hx
    exact hh.trans_lt hPs
  intro x hx y hy he
  have h := (ZMod.intCast_eq_intCast_iff' x y p).mp he
  rw [Int.emod_eq_of_lt (hsingle x hx).1 (hsingle x hx).2,
    Int.emod_eq_of_lt (hsingle y hy).1 (hsingle y hy).2] at h
  exact h

private lemma signed_images_disjoint (p : ℕ) (P Q : Finset ℤ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x) (hPQ : P.sum id + Q.sum id < p) :
    Disjoint (posImage p P) (negImage p Q) := by
  apply Finset.disjoint_left.mpr
  intro z hzP hzQ
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzP
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hzQ
  have hx0 := hP x hx
  have hy0 := hQ y hy
  have hxle : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun z hz => (hP z hz).le) hx
  have hyle : y ≤ Q.sum id := Finset.single_le_sum (f := id) (fun z hz => (hQ z hz).le) hy
  have hn := integer_cast_nonzero_of_abs_lt p (x + y)
    (by rw [abs_of_pos (by omega : 0 < x + y)]; omega) (by omega)
  apply hn
  rw [Int.cast_add, ← he, neg_add_cancel]

private lemma signed_images_card (p : ℕ) (P Q : Finset ℤ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x) (hPQ : P.sum id + Q.sum id < p) :
    (posImage p P ∪ negImage p Q).card = P.card + Q.card := by
  have hP0 := positive_finset_sum_nonneg P hP
  have hQ0 := positive_finset_sum_nonneg Q hQ
  have hPi := positive_image_injective p P hP (by omega)
  have hQi := positive_image_injective p Q hQ (by omega)
  rw [Finset.card_union_of_disjoint (signed_images_disjoint p P Q hP hQ hPQ)]
  rw [posImage, negImage, Finset.card_image_of_injOn hPi,
    Finset.card_image_of_injOn (fun x hx y hy he => hQi hx hy (neg_injective he))]

private lemma blockUnion_card {G : Type*} [DecidableEq G] (blocks : List (Finset G))
    (h : blocks.Pairwise Disjoint) : (blockUnion blocks).card = (blocks.map Finset.card).sum := by
  induction blocks with
  | nil => simp [blockUnion]
  | cons D blocks ih =>
    have hpair := List.pairwise_cons.mp h
    rw [blockUnion_cons, Finset.card_union_of_disjoint (disjoint_blockUnion hpair.1)]
    simp only [List.map_cons, List.sum_cons]
    rw [ih hpair.2]

private lemma SignedConfig.card {p R : ℕ} {A : Finset (ZMod p)} (c : SignedConfig p A R) :
    A.card = c.P.card + c.Q.card + (c.blocks.map Finset.card).sum := by
  calc A.card = ((posImage p c.P ∪ negImage p c.Q) ∪ blockUnion c.blocks).card :=
      congrArg Finset.card c.cover.symm
  _ = _ := by
    rw [Finset.card_union_of_disjoint c.apart,
      signed_images_card p c.P c.Q c.positive c.negative
        (by have := c.small; have := abs_nonneg c.d; omega), blockUnion_card c.blocks c.pairwise]

private lemma signed_concatenation_ordering (p : ℕ) (P Q : Finset ℤ) (blocks : List (Finset (ZMod p)))
    (_d : ℤ) (A : Finset (ZMod p)) (R : ℕ) (cfg : SignedConfig p A R)
    (hP : cfg.P = P) (hQ : cfg.Q = Q) (hB : cfg.blocks = blocks)
    (l r : List ℤ) (core : List (ZMod p))
    (hln : l.Nodup) (hl : l.toFinset = P) (hrn : r.Nodup) (hr : r.toFinset = Q)
    (hcore : core.Nodup) (hcset : core.toFinset = blockUnion blocks)
    (hvalid : (((l.reverse.map (fun x : ℤ => (x : ZMod p))) ++ core ++
      r.map (fun x : ℤ => -(x : ZMod p))).scanl (fun x y => x + y) 0).tail.Nodup) : HasOrdering A := by
  classical
  let a := (l.reverse.map (fun x : ℤ => (x : ZMod p))) ++ core ++ r.map (fun x : ℤ => -(x : ZMod p))
  have hp : ∀ x ∈ P, 0 < x := hP ▸ cfg.positive
  have hq : ∀ x ∈ Q, 0 < x := hQ ▸ cfg.negative
  have hsmall : P.sum id + Q.sum id < p := by
    have hh := cfg.small
    rw [hP, hQ] at hh
    have := abs_nonneg cfg.d
    omega
  have hPi := positive_image_injective p P hp
    (by have hq0 := positive_finset_sum_nonneg Q hq; omega)
  have hQi := positive_image_injective p Q hq
    (by have hp0 := positive_finset_sum_nonneg P hp; omega)
  have hlset : (l.reverse.map (fun x : ℤ => (x : ZMod p))).toFinset = posImage p P := by
    rw [list_map_toFinset, List.toFinset_reverse, hl]
    rfl
  have hrset : (r.map (fun x : ℤ => -(x : ZMod p))).toFinset = negImage p Q := by
    rw [list_map_toFinset, hr]
    rfl
  have hld : (l.reverse.map (fun x : ℤ => (x : ZMod p))).Nodup := by
    apply (List.nodup_reverse.mpr hln).map_on
    intro x hx y hy he
    exact hPi (by rw [← hl]; simpa using hx) (by rw [← hl]; simpa using hy) he
  have hrd : (r.map (fun x : ℤ => -(x : ZMod p))).Nodup := by
    apply hrn.map_on
    intro x hx y hy he
    exact hQi (by rw [← hr]; exact List.mem_toFinset.mpr hx)
      (by rw [← hr]; exact List.mem_toFinset.mpr hy) (neg_injective he)
  have hsep : Disjoint (posImage p P ∪ negImage p Q) (blockUnion blocks) := by
    simpa only [hP, hQ, hB] using cfg.apart
  have hPN := signed_images_disjoint p P Q hp hq hsmall
  refine ⟨a, ?_, ?_, hvalid⟩
  · apply List.Nodup.append
    · apply List.Nodup.append hld hcore
      intro x hx hx'
      have hxP : x ∈ posImage p P := hlset ▸ List.mem_toFinset.mpr hx
      have hxC : x ∈ blockUnion blocks := hcset ▸ List.mem_toFinset.mpr hx'
      exact Finset.disjoint_left.mp hsep (Finset.mem_union_left _ hxP) hxC
    · exact hrd
    · intro x hx hx'
      have hxQ : x ∈ negImage p Q := hrset ▸ List.mem_toFinset.mpr hx'
      rcases List.mem_append.mp hx with hx | hx
      · have hxP : x ∈ posImage p P := hlset ▸ List.mem_toFinset.mpr hx
        exact Finset.disjoint_left.mp hPN hxP hxQ
      · have hxC : x ∈ blockUnion blocks := hcset ▸ List.mem_toFinset.mpr hx
        exact Finset.disjoint_left.mp hsep (Finset.mem_union_right _ hxQ) hxC
  · have he : (posImage p P ∪ negImage p Q) ∪ blockUnion blocks = A := by
      simpa only [hP, hQ, hB] using cfg.cover
    simp only [a, List.toFinset_append, hlset, hrset, hcset]
    rw [← he]
    ac_rfl

private lemma SignedConfig.empty_ordering {p R : ℕ} {A : Finset (ZMod p)} (c : SignedConfig p A R)
    (h : c.blocks = []) : HasOrdering A := by
  obtain ⟨l, r, hln, hl, hrn, hr, hc⟩ := positive_plain_ordering c.P c.Q c.positive c.negative
  have hsmall : |(0 : ℤ)| + l.sum + r.sum < p := by
    rw [list_sum_of_toFinset hln hl, list_sum_of_toFinset hrn hr, abs_zero, zero_add]
    have hh := c.small
    have ha := abs_nonneg c.d
    omega
  have hv := concatenate_valid p 0 l r [] (list_pos_of_toFinset hl c.positive)
    (list_pos_of_toFinset hr c.negative) hsmall hc (by simp)
    (by intro i j hij hj; simp only [List.length_nil] at hj; omega)
    (by intro k hk hkn; simp at hkn) (by intro k hk hkn; simp at hkn)
  exact signed_concatenation_ordering p c.P c.Q [] 0 A R c rfl rfl h l r [] hln hl hrn hr
    (by simp) (by simp [blockUnion]) hv

private lemma list_indexed_union {G : Type*} [DecidableEq G] (blocks : List (Finset G)) :
    Finset.univ.biUnion (fun i : Fin blocks.length => blocks.get i) = blockUnion blocks := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockUnion]
  constructor
  · rintro ⟨i, hx⟩
    exact ⟨blocks.get i, List.get_mem _ _, hx⟩
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    exact ⟨i, hi ▸ hx⟩

private lemma list_indexed_sum {G : Type*} [AddCommMonoid G] (blocks : List (Finset G)) :
    (∑ i : Fin blocks.length, (blocks.get i).sum id) = blockSum blocks := by
  have he := List.map_ofFn (f := blocks.get) (g := fun D : Finset G => D.sum id)
  rw [List.ofFn_get] at he
  dsimp only [Function.comp_def] at he
  rw [← List.sum_ofFn, ← he]
  rfl

private lemma list_indexed_card_sum {G : Type*} (blocks : List (Finset G)) :
    (∑ i : Fin blocks.length, (blocks.get i).card) = (blocks.map Finset.card).sum := by
  have he := List.map_ofFn (f := blocks.get) (g := Finset.card)
  rw [List.ofFn_get] at he
  dsimp only [Function.comp_def] at he
  rw [← List.sum_ofFn, ← he]

private lemma SignedConfig.with_edges_ordering {p R K : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (c : SignedConfig p A R) (hlen : 2 ≤ c.blocks.length) (hd : 0 < c.d)
    (hdQ : c.d ∉ c.Q) (hds : c.P.Nonempty → c.d ≠ c.Q.sum id)
    (hK : 1 ≤ K) (hR : 100000000 * K ^ 2 ≤ R)
    (hedge : AddDissociated (insert (c.d : ZMod p)
      ((c.blocks.get ⟨0, by omega⟩ : Set (ZMod p)) ∪
       (c.blocks.get ⟨c.blocks.length - 1, by omega⟩ : Set (ZMod p)))))
    (hnot : (c.d : ZMod p) ∉ c.blocks.get ⟨0, by omega⟩ ∪
      c.blocks.get ⟨c.blocks.length - 1, by omega⟩)
    (hcount : 8 * (A.card + 2) ^ 2 < R.choose K) : HasOrdering A := by
  classical
  let D := fun i : Fin c.blocks.length => c.blocks.get i
  let b₀ : Fin c.blocks.length := ⟨0, by omega⟩
  let b₁ : Fin c.blocks.length := ⟨c.blocks.length - 1, by omega⟩
  have hdiss (b : Fin c.blocks.length) : AddDissociated (D b : Set (ZMod p)) :=
    (c.block_size _ (List.get_mem _ b)).2
  have hsize (b : Fin c.blocks.length) : R ≤ (D b).card := (c.block_size _ (List.get_mem _ b)).1
  obtain ⟨l, r, hln, hl, hrn, hr, hcross, hcostL, hcostR⟩ := positive_ends_for_blocks p c.P c.Q c.d
    (D b₀) (D b₁) K R c.positive c.negative hd hdQ hds c.small (hdiss b₀) (hdiss b₁)
    (hsize b₀) (hsize b₁) hK hR
  let X := (initialSumsMod p l).image Neg.neg
  let Y := initialSumsMod p r
  have hcost : ∀ right : Bool,
      let b : Fin c.blocks.length := if right then b₁ else b₀
      (∑ x ∈ edgeForbidden X Y (c.d : ZMod p) right, subsetWeight (D b) K x) ≤ (1 : ℝ) / 10 := by
    intro right
    cases right
    · exact hcostL
    · exact hcostR
  have hcard := c.card
  have hls := list_length_of_toFinset hln hl
  have hrs := list_length_of_toFinset hrn hr
  have hXs : X.card ≤ l.length + 1 := Finset.card_image_le.trans (initialSumsMod_card p l)
  have hYs : Y.card ≤ r.length + 1 := initialSumsMod_card p r
  have hcount' : 2 * ((∑ b, (D b).card) + 1) ^ 2 +
      2 * ((∑ b, (D b).card) + 1) * (X.card + Y.card) < R.choose K := by
    rw [list_indexed_card_sum]
    have hnon : 0 ≤ (c.blocks.map Finset.card).sum := Nat.zero_le _
    nlinarith [hcount]
  obtain ⟨core, hcn, hcset, hcsum, hclen, hci, hcl, hcr⟩ := indexed_core_ordering D X Y (c.d : ZMod p)
    hlen hK (by nlinarith) hdiss (fun b d hbd => pairwise_disjoint_get c.blocks c.pairwise hbd)
    hsize ((list_indexed_sum c.blocks).trans c.total) hedge hnot hcost hcount'
  have hsmall : |c.d| + l.sum + r.sum < p := by
    rw [list_sum_of_toFinset hln hl, list_sum_of_toFinset hrn hr]
    exact c.small
  have hv := concatenate_valid p c.d l r core (list_pos_of_toFinset hl c.positive)
    (list_pos_of_toFinset hr c.negative) hsmall (crossValid_weak hcross) hcsum hci hcl hcr
  have hcset' : core.toFinset = blockUnion c.blocks := hcset.trans (list_indexed_union c.blocks)
  exact signed_concatenation_ordering p c.P c.Q c.blocks c.d A R c rfl rfl rfl
    l r core hln hl hrn hr hcn hcset' hv

private lemma image_neg_pos (p : ℕ) (P : Finset ℤ) :
    (posImage p P).image (fun x => -x) = negImage p P := by
  rw [posImage, negImage, Finset.image_image]
  rfl

private lemma image_neg_neg (p : ℕ) (P : Finset ℤ) :
    (negImage p P).image (fun x => -x) = posImage p P := by
  ext x
  simp only [posImage, negImage, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, he⟩
    exact ⟨z, hz, by simpa only [neg_neg] using he⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-(z : ZMod p), ⟨z, hz, rfl⟩, neg_neg _⟩

private lemma blockUnion_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (blocks : List (Finset G)) :
    blockUnion (blocks.map (fun D => D.image Neg.neg)) = (blockUnion blocks).image Neg.neg := by
  ext x
  constructor
  · intro h
    obtain ⟨D, hD, hx⟩ := (mem_blockUnion _ _).mp h
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y, (mem_blockUnion blocks y).mpr ⟨B, hB, hy⟩, he⟩
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    obtain ⟨B, hB, hyB⟩ := (mem_blockUnion blocks y).mp hy
    exact (mem_blockUnion _ _).mpr ⟨B.image Neg.neg, List.mem_map.mpr ⟨B, hB, rfl⟩,
      Finset.mem_image.mpr ⟨y, hyB, he⟩⟩

private lemma blockSum_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (blocks : List (Finset G)) :
    blockSum (blocks.map (fun D => D.image Neg.neg)) = -blockSum blocks := by
  have hi (D : Finset G) : (D.image Neg.neg).sum id = -(D.sum id) := by
    rw [Finset.sum_image neg_injective.injOn]
    exact Finset.sum_neg_distrib (f := id) (s := D)
  simp only [blockSum, List.map_map, Function.comp_def, hi]
  have hh := (List.sum_neg (blocks.map (fun D => D.sum id))).symm
  simpa only [List.map_map, Function.comp_def] using hh

private noncomputable def SignedConfig.negate {p R : ℕ} {A : Finset (ZMod p)} (c : SignedConfig p A R) :
    SignedConfig p (A.image Neg.neg) R where
  P := c.Q
  Q := c.P
  d := -c.d
  blocks := c.blocks.map (fun D => D.image Neg.neg)
  positive := c.negative
  negative := c.positive
  small := by rw [abs_neg]; have hh := c.small; omega
  block_size := by
    intro D hD
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    refine ⟨?_, addDissociated_map B (AddEquiv.neg _) (c.block_size B hB).2⟩
    rw [Finset.card_image_of_injective _ neg_injective]
    exact (c.block_size B hB).1
  pairwise := by
    apply List.Pairwise.map _ _ c.pairwise
    intro B D hBD
    apply Finset.disjoint_left.mpr
    intro z hzB hzD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzB
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hzD
    exact Finset.disjoint_left.mp hBD hx ((neg_injective he) ▸ hy)
  apart := by
    rw [blockUnion_neg]
    have he : posImage p c.Q ∪ negImage p c.P =
        (posImage p c.P ∪ negImage p c.Q).image Neg.neg := by
      rw [Finset.image_union, image_neg_pos, image_neg_neg, Finset.union_comm]
    rw [he]
    apply Finset.disjoint_left.mpr
    intro z hz hzb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hzb
    exact Finset.disjoint_left.mp c.apart hx ((neg_injective he) ▸ hy)
  cover := by
    rw [blockUnion_neg]
    have he : posImage p c.Q ∪ negImage p c.P =
        (posImage p c.P ∪ negImage p c.Q).image Neg.neg := by
      rw [Finset.image_union, image_neg_pos, image_neg_neg, Finset.union_comm]
    rw [he, ← Finset.image_union]
    exact congrArg (fun S => S.image Neg.neg) c.cover
  total := by rw [blockSum_neg, c.total, Int.cast_neg]

private lemma SignedConfig.absorb {p R : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (c : SignedConfig p A R) (H : Finset (ZMod p)) (rest : List (Finset (ZMod p)))
    (hblocks : c.blocks = H :: rest) (Bp Bq : Finset ℤ) (hBp : Bp ⊆ c.P) (hBq : Bq ⊆ c.Q)
    (M : ℕ) (hM : 0 < M) (hMR : M ≤ R)
    (hHsize : 2 ^ (Bp.card + Bq.card) * M ≤ H.card) :
    ∃ c' : SignedConfig p A M,
      c'.P = c.P \ Bp ∧ c'.Q = c.Q \ Bq ∧ c'.d = c.d + Bp.sum id - Bq.sum id ∧ c'.blocks ≠ [] := by
  classical
  have hsumsmall : c.P.sum id + c.Q.sum id < p := by
    have hh := c.small; have ha := abs_nonneg c.d; omega
  have hP0 := positive_finset_sum_nonneg c.P c.positive
  have hQ0 := positive_finset_sum_nonneg c.Q c.negative
  have hPi := positive_image_injective p c.P c.positive (by omega)
  have hQi := positive_image_injective p c.Q c.negative (by omega)
  have hBpi := hPi.mono hBp
  have hBqi := hQi.mono hBq
  let B := posImage p Bp ∪ negImage p Bq
  have hBsub : B ⊆ posImage p c.P ∪ negImage p c.Q :=
    Finset.union_subset_union (Finset.image_subset_image hBp) (Finset.image_subset_image hBq)
  have hHd : AddDissociated (H : Set (ZMod p)) := (c.block_size H (by rw [hblocks]; simp)).2
  have hHB : Disjoint H B :=
    (c.apart.mono hBsub (block_subset_union (by rw [hblocks]; simp))).symm
  have hB0 : 0 ∉ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      have hxP := hBp hx
      have hx0 := c.positive x hxP
      have hxle : x ≤ c.P.sum id := Finset.single_le_sum (f := id)
        (fun z hz => (c.positive z hz).le) hxP
      exact integer_cast_nonzero_of_abs_lt p x (by rw [abs_of_pos hx0]; omega) hx0.ne' he
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      have hxQ := hBq hx
      have hx0 := c.negative x hxQ
      have hxle : x ≤ c.Q.sum id := Finset.single_le_sum (f := id)
        (fun z hz => (c.negative z hz).le) hxQ
      apply integer_cast_nonzero_of_abs_lt p x (by rw [abs_of_pos hx0]; omega) hx0.ne'
      exact neg_eq_zero.mp he
  have hBc : B.card = Bp.card + Bq.card := signed_images_card p Bp Bq
    (fun x hx => c.positive x (hBp hx)) (fun x hx => c.negative x (hBq hx)) (by
      have h1 : Bp.sum id ≤ c.P.sum id := Finset.sum_le_sum_of_subset_of_nonneg hBp
        (fun x hx _ => (c.positive x hx).le)
      have h2 : Bq.sum id ≤ c.Q.sum id := Finset.sum_le_sum_of_subset_of_nonneg hBq
        (fun x hx _ => (c.negative x hx).le)
      omega)
  obtain ⟨new, hnewn, hnewp, hnewD, hnewu⟩ := absorb_into_blocks H B hHd hHB hB0 M hM (by rwa [hBc])
  change blockUnion new = H ∪ B at hnewu
  have hpair := List.pairwise_cons.mp (hblocks ▸ c.pairwise)
  have hrestsep : Disjoint B (blockUnion rest) :=
    c.apart.mono hBsub (by rw [hblocks, blockUnion_cons]; exact Finset.subset_union_right)
  have hHp : Disjoint H (blockUnion rest) := disjoint_blockUnion hpair.1
  have hnewrest : Disjoint (blockUnion new) (blockUnion rest) := by
    rw [hnewu]
    exact Finset.disjoint_union_left.mpr ⟨hHp, hrestsep⟩
  have hnewpair : (new ++ rest).Pairwise Disjoint := by
    apply List.pairwise_append.mpr
    refine ⟨hnewp, hpair.2, ?_⟩
    intro U hU V hV
    exact hnewrest.mono (block_subset_union hU) (block_subset_union hV)
  let P' := c.P \ Bp
  let Q' := c.Q \ Bq
  let d' := c.d + Bp.sum id - Bq.sum id
  let E := posImage p c.P ∪ negImage p c.Q
  let E' := posImage p P' ∪ negImage p Q'
  have hEE : E' ∪ B = E := by
    dsimp [E', E, B, P', Q', posImage, negImage]
    have hP : (c.P \ Bp).image (fun z : ℤ => (z : ZMod p)) ∪ Bp.image (fun z : ℤ => (z : ZMod p)) =
        c.P.image (fun z : ℤ => (z : ZMod p)) := by rw [← Finset.image_union, Finset.sdiff_union_of_subset hBp]
    have hQ : (c.Q \ Bq).image (fun z : ℤ => -(z : ZMod p)) ∪ Bq.image (fun z : ℤ => -(z : ZMod p)) =
        c.Q.image (fun z : ℤ => -(z : ZMod p)) := by rw [← Finset.image_union, Finset.sdiff_union_of_subset hBq]
    calc
      _ = ((c.P \ Bp).image (fun z : ℤ => (z : ZMod p)) ∪ Bp.image (fun z : ℤ => (z : ZMod p))) ∪
        ((c.Q \ Bq).image (fun z : ℤ => -(z : ZMod p)) ∪ Bq.image (fun z : ℤ => -(z : ZMod p))) := by ac_rfl
      _ = _ := by rw [hP, hQ]
  have hE' : E' ⊆ E := by rw [← hEE]; exact Finset.subset_union_left
  have hEB : Disjoint E' B := by
    have hPN := signed_images_disjoint p c.P c.Q c.positive c.negative hsumsmall
    have h1 : Disjoint (posImage p P') (posImage p Bp) := by
      dsimp only [posImage, P']
      rw [Finset.image_sdiff_of_injOn hPi hBp]
      exact Finset.sdiff_disjoint
    have h2 : Disjoint (negImage p Q') (negImage p Bq) := by
      dsimp only [negImage, Q']
      rw [Finset.image_sdiff_of_injOn
        (fun x hx y hy he => hQi hx hy (neg_injective he)) hBq]
      exact Finset.sdiff_disjoint
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨h1, hPN.mono
        (Finset.image_subset_image Finset.sdiff_subset) (Finset.image_subset_image hBq)⟩,
       Finset.disjoint_union_right.mpr ⟨hPN.symm.mono
        (Finset.image_subset_image Finset.sdiff_subset) (Finset.image_subset_image hBp), h2⟩⟩
  have hcunion : blockUnion (new ++ rest) = blockUnion c.blocks ∪ B := by
    rw [blockUnion_append, hnewu, hblocks, blockUnion_cons]
    ac_rfl
  have hEcore : Disjoint E' (blockUnion (new ++ rest)) := by
    rw [hcunion]
    exact Finset.disjoint_union_right.mpr ⟨c.apart.mono_left hE', hEB⟩
  have hcover : E' ∪ blockUnion (new ++ rest) = A := by
    rw [hcunion]
    calc
      E' ∪ (blockUnion c.blocks ∪ B) = (E' ∪ B) ∪ blockUnion c.blocks := by ac_rfl
      _ = A := by rw [hEE]; exact c.cover
  have hsmall : |d'| + P'.sum id + Q'.sum id < p :=
    (sum_abs_removed c.P c.Q Bp Bq hBp hBq c.positive c.negative c.d).trans_lt c.small
  have hBsum : B.sum id = ((Bp.sum id - Bq.sum id : ℤ) : ZMod p) := by
    have hdis := (signed_images_disjoint p c.P c.Q c.positive c.negative hsumsmall).mono
      (Finset.image_subset_image hBp) (Finset.image_subset_image hBq)
    dsimp only [B, posImage, negImage]
    rw [Finset.sum_union hdis, Finset.sum_image hBpi,
      Finset.sum_image (fun x hx y hy he => hBqi hx hy (neg_injective he))]
    simp only [id_eq, Int.cast_sub]
    rw [Finset.sum_neg_distrib, ← Int.cast_sum, ← Int.cast_sum]
    exact (sub_eq_add_neg _ _).symm
  have htotal : blockSum (new ++ rest) = (d' : ZMod p) := by
    have hdis : Disjoint (blockUnion c.blocks) B := (c.apart.mono_left hBsub).symm
    rw [← blockUnion_sum _ hnewpair, hcunion, Finset.sum_union hdis,
      blockUnion_sum _ c.pairwise, c.total, hBsum]
    dsimp [d']
    push_cast
    abel
  let c' : SignedConfig p A M :=
    { P := P', Q := Q', d := d', blocks := new ++ rest
      positive := fun x hx => c.positive x (Finset.mem_sdiff.mp hx).1
      negative := fun x hx => c.negative x (Finset.mem_sdiff.mp hx).1
      small := hsmall
      block_size := by
        intro D hD
        rcases List.mem_append.mp hD with hD | hD
        · exact hnewD D hD
        · have hh := c.block_size D (by rw [hblocks]; exact List.mem_cons_of_mem H hD)
          exact ⟨hMR.trans hh.1, hh.2⟩
      pairwise := hnewpair
      apart := hEcore
      cover := hcover
      total := htotal }
  refine ⟨c', rfl, rfl, rfl, ?_⟩
  intro h
  have hh : new = [] := (List.append_eq_nil_iff.mp h).1
  exact hnewn hh

private lemma SignedConfig.refine_edges {p R M : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (c : SignedConfig p A R) (hblocks : c.blocks ≠ []) (hd : c.d ≠ 0)
    (hM : 0 < M) (hRM : 8 * M + 1 ≤ R) :
    ∃ c' : SignedConfig p A M, c'.P = c.P ∧ c'.Q = c.Q ∧ c'.d = c.d ∧
      ∃ hlen : 2 ≤ c'.blocks.length,
      AddDissociated (insert (c'.d : ZMod p)
        ((c'.blocks.get ⟨0, by omega⟩ : Set (ZMod p)) ∪
         (c'.blocks.get ⟨c'.blocks.length - 1, by omega⟩ : Set (ZMod p)))) ∧
      (c'.d : ZMod p) ∉ c'.blocks.get ⟨0, by omega⟩ ∪
        c'.blocks.get ⟨c'.blocks.length - 1, by omega⟩ := by
  classical
  obtain ⟨H, rest, hb⟩ := List.exists_cons_of_ne_nil hblocks
  have hHd := (c.block_size H (by rw [hb]; simp)).2
  have hHs := (c.block_size H (by rw [hb]; simp)).1
  have hdp : (c.d : ZMod p) ≠ 0 := integer_cast_nonzero_of_abs_lt p c.d
    (by
      have hp := positive_finset_sum_nonneg c.P c.positive
      have hq := positive_finset_sum_nonneg c.Q c.negative
      have hh := c.small
      omega) hd
  obtain ⟨F, B, L, hunion, hFB, hFL, hBL, hFc, hLc, hBc, hedge, hnot⟩ :=
    end_blocks H hHd (c.d : ZMod p) hdp M hM (hRM.trans hHs)
  let new := F :: B :: (rest ++ [L])
  have hFH : F ⊆ H := by rw [← hunion]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hBH : B ⊆ H := by rw [← hunion]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hLH : L ⊆ H := by rw [← hunion]; exact Finset.subset_union_right
  have hpair := List.pairwise_cons.mp (hb ▸ c.pairwise)
  have hrest : Disjoint H (blockUnion rest) := disjoint_blockUnion hpair.1
  have hnp : new.Pairwise Disjoint := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hFB
      · rcases List.mem_append.mp hD with hD | hD
        · exact (hpair.1 D hD).mono_left hFH
        · have : D = L := by simpa using hD
          subst D
          exact hFL
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ?_⟩
      · intro D hD
        rcases List.mem_append.mp hD with hD | hD
        · exact (hpair.1 D hD).mono_left hBH
        · have : D = L := by simpa using hD
          subst D
          exact hBL
      · apply List.pairwise_append.mpr
        exact ⟨hpair.2, by simp, fun D hD E hE => by
          have : E = L := by simpa using hE
          subst E
          exact ((hpair.1 D hD).mono_left hLH).symm⟩
  have hnu : blockUnion new = blockUnion c.blocks := by
    simp only [new, blockUnion_cons, blockUnion_append, blockUnion_nil, Finset.union_empty]
    rw [hb, blockUnion_cons]
    calc F ∪ (B ∪ (blockUnion rest ∪ L)) = ((F ∪ B) ∪ L) ∪ blockUnion rest := by ac_rfl
    _ = _ := by rw [hunion]
  let c' : SignedConfig p A M :=
    { P := c.P, Q := c.Q, d := c.d, blocks := new
      positive := c.positive, negative := c.negative, small := c.small
      block_size := by
        intro D hD
        rcases List.mem_cons.mp hD with rfl | hD
        · exact ⟨hFc.ge, AddDissociated.subset hFH hHd⟩
        · rcases List.mem_cons.mp hD with rfl | hD
          · exact ⟨hBc, AddDissociated.subset hBH hHd⟩
          · rcases List.mem_append.mp hD with hD | hD
            · have hh := c.block_size D (by rw [hb]; exact List.mem_cons_of_mem H hD)
              exact ⟨(show M ≤ R by omega).trans hh.1, hh.2⟩
            · have : D = L := by simpa using hD
              subst D
              exact ⟨hLc.ge, AddDissociated.subset hLH hHd⟩
      pairwise := hnp
      apart := by rw [hnu]; exact c.apart
      cover := by rw [hnu]; exact c.cover
      total := by rw [← blockUnion_sum _ hnp, hnu, blockUnion_sum _ c.pairwise]; exact c.total }
  have hlen : 2 ≤ c'.blocks.length := by simp [c', new]
  have hfirst : c'.blocks.get ⟨0, by omega⟩ = F := rfl
  have hlast : c'.blocks.get ⟨c'.blocks.length - 1, by omega⟩ = L := by
    change new.get ⟨new.length - 1, by simp [new]⟩ = L
    change new[new.length - 1]'(by simp [new]) = L
    have hh := List.getLast_eq_getElem (show new ≠ [] by simp [new])
    rw [← hh]
    simp [new]
  refine ⟨c', rfl, rfl, rfl, hlen, ?_, ?_⟩
  · rw [hfirst, hlast]
    simpa only [Finset.coe_insert, Finset.coe_union] using hedge
  · rw [hfirst, hlast]
    exact hnot

private lemma SignedConfig.nondegenerate_ordering {p R K : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (c : SignedConfig p A (16 * R)) (hblocks : c.blocks ≠ [])
    (hd : c.d ≠ 0) (hdP : -c.d ∉ c.P) (hdQ : c.d ∉ c.Q)
    (hdsP : c.Q.Nonempty → c.d ≠ -c.P.sum id) (hdsQ : c.P.Nonempty → c.d ≠ c.Q.sum id)
    (hK : 1 ≤ K) (hR : 100000000 * K ^ 2 ≤ R)
    (hcount : 8 * (A.card + 2) ^ 2 < R.choose K) : HasOrdering A := by
  have hRp : 0 < R := by nlinarith
  have hgap : 8 * R + 1 ≤ 16 * R := by omega
  have go {B : Finset (ZMod p)} (c : SignedConfig p B (16 * R))
      (hb : c.blocks ≠ []) (hd : 0 < c.d) (hdQ : c.d ∉ c.Q)
      (hds : c.P.Nonempty → c.d ≠ c.Q.sum id)
      (hcount : 8 * (B.card + 2) ^ 2 < R.choose K) : HasOrdering B := by
    obtain ⟨c', hP, hQ, hd', hlen, hedge, hnot⟩ := c.refine_edges hb hd.ne' hRp hgap
    apply c'.with_edges_ordering hlen (by rwa [hd']) (by rwa [hd', hQ])
      (by intro h; rw [hd', hQ]; exact hds (hP ▸ h)) hK hR hedge hnot hcount
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hnblocks : c.negate.blocks ≠ [] := by
      change c.blocks.map (fun D => D.image Neg.neg) ≠ []
      simpa using hblocks
    have hcard : (A.image Neg.neg).card = A.card := Finset.card_image_of_injective _ neg_injective
    have hn := go c.negate hnblocks (by change 0 < -c.d; omega) (by exact hdP)
      (by intro h; change -c.d ≠ c.P.sum id; intro he; exact hdsP h (by omega))
      (by rwa [hcard])
    exact HasOrdering.of_addEquiv A (AddEquiv.neg _) hn
  · exact go c hblocks hpos hdQ hdsQ hcount

private lemma SignedConfig.large_ends_ordering {p R K : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (c : SignedConfig p A (65536 * R)) (hblocks : c.blocks ≠ [])
    (hlarge : 40 ≤ c.P.card + c.Q.card)
    (hK : 1 ≤ K) (hR : 100000000 * K ^ 2 ≤ R)
    (hcount : 8 * (A.card + 2) ^ 2 < R.choose K) : HasOrdering A := by
  have go {B : Finset (ZMod p)} (c : SignedConfig p B (65536 * R))
      (hb : c.blocks ≠ []) (hP : 20 ≤ c.P.card) (hPQ : c.Q.card ≤ c.P.card)
      (hcount : 8 * (B.card + 2) ^ 2 < R.choose K) : HasOrdering B := by
    obtain ⟨Bp, hBp, Bq, hBq, hBpc, hBqc, hrest⟩ :=
      signed_adjustment c.P c.Q c.d c.positive c.negative hP hPQ
    obtain ⟨H, rest, hblocks⟩ := List.exists_cons_of_ne_nil hb
    have hH := (c.block_size H (by rw [hblocks]; simp)).1
    have hexp : 2 ^ (Bp.card + Bq.card) ≤ 2048 := by
      have hbc : Bp.card + Bq.card ≤ 11 := by omega
      exact (Nat.pow_le_pow_right (by omega : 0 < 2) hbc).trans (by norm_num)
    have hRp : 0 < R := by nlinarith
    obtain ⟨c', hP', hQ', hd', hb'⟩ := c.absorb H rest hblocks Bp Bq hBp hBq (16 * R)
      (by omega) (by omega) (by nlinarith [Nat.mul_le_mul_right (16 * R) hexp])
    dsimp only at hrest
    have hPne := hrest.1
    have hdz := hrest.2.1
    have hdPn := hrest.2.2.1
    have hdQn := hrest.2.2.2.1
    have hdsP := hrest.2.2.2.2.1
    have hdsQ := hrest.2.2.2.2.2
    apply c'.nondegenerate_ordering hb' (by rwa [hd']) (by rwa [hd', hP'])
      (by rwa [hd', hQ']) (by intro h; rw [hd', hP']; exact hdsP (hQ' ▸ h))
      (by intro _; rwa [hd', hQ']) hK hR hcount
  by_cases hPQ : c.Q.card ≤ c.P.card
  · exact go c hblocks (by omega) hPQ hcount
  · have hnblocks : c.negate.blocks ≠ [] := by
      change c.blocks.map (fun D => D.image Neg.neg) ≠ []
      simpa using hblocks
    have hcard : (A.image Neg.neg).card = A.card := Finset.card_image_of_injective _ neg_injective
    have hn := go c.negate hnblocks (by change 20 ≤ c.Q.card; omega)
      (by change c.P.card ≤ c.Q.card; omega) (by rwa [hcard])
    exact HasOrdering.of_addEquiv A (AddEquiv.neg _) hn

private lemma signed_parts {p : ℕ} (E : Finset (ZMod p)) (v : E → ℤ)
    (hv : ∀ a : E, (v a : ZMod p) = (a : ZMod p)) (hE0 : 0 ∉ E) :
    ∃ P Q : Finset ℤ, (∀ x ∈ P, 0 < x) ∧ (∀ x ∈ Q, 0 < x) ∧
      posImage p P ∪ negImage p Q = E ∧ P.card + Q.card = E.card ∧
      P.sum id + Q.sum id = ∑ a : E, |v a| := by
  classical
  let U := Finset.univ.filter (fun a : E => 0 < v a)
  let V := Finset.univ.filter (fun a : E => v a < 0)
  let P := U.image v
  let Q := V.image (fun a => -v a)
  have hv0 (a : E) : v a ≠ 0 := by
    intro h
    apply hE0
    have ha : (a : ZMod p) = 0 := by rw [← hv a, h, Int.cast_zero]
    exact ha ▸ a.property
  have hvi : Function.Injective v := by
    intro a b h
    apply Subtype.ext
    rw [← hv a, ← hv b, h]
  have hPn : ∀ x ∈ P, 0 < x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  have hQn : ∀ x ∈ Q, 0 < x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact neg_pos.mpr (Finset.mem_filter.mp ha).2
  have hUV : U ∪ V = Finset.univ := by
    ext a
    simp only [Finset.mem_union, U, V, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_or_gt_of_ne (hv0 a) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hdis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  refine ⟨P, Q, hPn, hQn, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        rw [hv a] at hzx
        exact hzx ▸ a.property
      · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        rw [Int.cast_neg, neg_neg, hv a] at hzx
        exact hzx ▸ a.property
    · intro hx
      let a : E := ⟨x, hx⟩
      rcases lt_or_gt_of_ne (hv0 a) with h | h
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨-v a, Finset.mem_image.mpr ⟨a, by simp [V, h], rfl⟩, ?_⟩
        rw [Int.cast_neg, neg_neg, hv a]
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨v a, Finset.mem_image.mpr ⟨a, by simp [U, h], rfl⟩, hv a⟩
  · rw [Finset.card_image_of_injective _ hvi,
      Finset.card_image_of_injective _ (show Function.Injective (fun a : E => -v a) from
        fun a b h => hvi (neg_injective h)), ← Finset.card_union_of_disjoint hdis,
      hUV, Finset.card_univ, Fintype.card_coe]
  · rw [Finset.sum_image hvi.injOn, Finset.sum_image (show Set.InjOn (fun a : E => -v a) V from
      fun a _ b _ h => hvi (neg_injective h))]
    have h1 : (∑ a ∈ U, id (v a)) = ∑ a ∈ U, |v a| := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (abs_of_pos (Finset.mem_filter.mp ha).2).symm
    have h2 : (∑ a ∈ V, id (-v a)) = ∑ a ∈ V, |v a| := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (abs_of_neg (Finset.mem_filter.mp ha).2).symm
    rw [h1, h2, ← Finset.sum_union hdis, hUV]

private lemma transport_signed_parts (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)) (u : ZMod p) (hu : u ≠ 0)
    (v : E → ℤ) (hv : ∀ a : E, (v a : ZMod p) = u * (a : ZMod p)) (hE0 : 0 ∉ E) :
    ∃ P Q : Finset ℤ, (∀ x ∈ P, 0 < x) ∧ (∀ x ∈ Q, 0 < x) ∧
      posImage p P ∪ negImage p Q = E.image (scaleEquiv p u hu) ∧ P.card + Q.card = E.card ∧
      P.sum id + Q.sum id = ∑ a : E, |v a| := by
  classical
  let e := scaleEquiv p u hu
  let E' := E.image e
  let e' : E ≃ E' :=
    { toFun := fun a => ⟨e a, Finset.mem_image.mpr ⟨a, a.property, rfl⟩⟩
      invFun := fun a => ⟨e.symm a, by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp a.property
        simpa only [← he, AddEquiv.symm_apply_apply] using hx⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply a) }
  let v' := fun a : E' => v (e'.symm a)
  have hv' : ∀ a : E', (v' a : ZMod p) = (a : ZMod p) := by
    intro a
    rw [hv]
    change e (e.symm (a : ZMod p)) = (a : ZMod p)
    exact e.apply_symm_apply _
  have hE'0 : 0 ∉ E' := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    apply hE0
    have hx0 : x = 0 := e.injective (he.trans e.map_zero.symm)
    exact hx0 ▸ hx
  obtain ⟨P, Q, hP, hQ, hcover, hcard, hsum⟩ := signed_parts E' v' hv' hE'0
  refine ⟨P, Q, hP, hQ, hcover, ?_, ?_⟩
  · rw [hcard, Finset.card_image_of_injective _ e.injective]
  · rw [hsum]
    exact e'.symm.sum_comp (fun a : E => |v a|)

private lemma blockUnion_image {G H : Type*} [DecidableEq G] [DecidableEq H]
    (blocks : List (Finset G)) (f : G → H) :
    blockUnion (blocks.map (fun D => D.image f)) = (blockUnion blocks).image f := by
  ext x
  constructor
  · intro h
    obtain ⟨D, hD, hx⟩ := (mem_blockUnion _ _).mp h
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y, (mem_blockUnion _ _).mpr ⟨B, hB, hy⟩, he⟩
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    obtain ⟨B, hB, hyB⟩ := (mem_blockUnion _ _).mp hy
    exact (mem_blockUnion _ _).mpr ⟨B.image f, List.mem_map.mpr ⟨B, hB, rfl⟩,
      Finset.mem_image.mpr ⟨y, hyB, he⟩⟩

private lemma blockSum_image {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] [DecidableEq H]
    (blocks : List (Finset G)) (f : G →+ H) (hf : Function.Injective f) :
    blockSum (blocks.map (fun D => D.image f)) = f (blockSum blocks) := by
  classical
  have hh (D : Finset G) : (D.image f).sum id = f (D.sum id) := by
    rw [Finset.sum_image hf.injOn]
    exact (map_sum f _ _).symm
  simp only [blockSum, List.map_map, Function.comp_def, hh]
  have hl := (map_list_sum f (blocks.map (fun D => D.sum id))).symm
  simpa only [List.map_map, Function.comp_def] using hl

private lemma rectified_configuration (p : ℕ) [Fact p.Prime] (A E : Finset (ZMod p))
    (blocks : List (Finset (ZMod p))) (R : ℕ) (hA0 : 0 ∉ A)
    (hcover : E ∪ blockUnion blocks = A) (hdis : Disjoint E (blockUnion blocks))
    (hpair : blocks.Pairwise Disjoint)
    (hblocks : ∀ D ∈ blocks, R ≤ D.card ∧ AddDissociated (D : Set (ZMod p)))
    (u : ZMod p) (hu : u ≠ 0) (v : ↥(insert (blockSum blocks) E) → ℤ)
    (hv : ∀ a, (v a : ZMod p) = u * (a : ZMod p))
    (hvb : ∀ a, 100 * (E.card + 1) * |v a| < p) :
    ∃ c : SignedConfig p (A.image (scaleEquiv p u hu)) R,
      c.P.card + c.Q.card = E.card ∧ (c.blocks = [] ↔ blocks = []) := by
  classical
  let e := scaleEquiv p u hu
  let vE := fun a : E => v ⟨a, Finset.mem_insert_of_mem a.property⟩
  let d := v ⟨blockSum blocks, Finset.mem_insert_self _ _⟩
  have hE0 : 0 ∉ E := fun h => hA0 (hcover ▸ Finset.mem_union_left _ h)
  obtain ⟨P, Q, hP, hQ, hPQ, hPQc, hPQs⟩ := transport_signed_parts p E u hu vE (fun a => hv _) hE0
  let new := blocks.map (fun D => D.image e)
  have hnewp : new.Pairwise Disjoint := by
    apply List.Pairwise.map _ _ hpair
    intro D F hDF
    apply Finset.disjoint_left.mpr
    intro z hzD hzF
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzD
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hzF
    exact Finset.disjoint_left.mp hDF hx (e.injective he ▸ hy)
  have hnu : blockUnion new = (blockUnion blocks).image e := blockUnion_image blocks e
  have hsmall : |d| + P.sum id + Q.sum id < p := by
    have hd := hvb ⟨blockSum blocks, Finset.mem_insert_self _ _⟩
    have hsum : 100 * (E.card + 1) * (∑ a : E, |vE a|) ≤ E.card * p := by
      have hpoint (a : E) : 100 * ((E.card : ℤ) + 1) * |vE a| ≤ p := (hvb _).le
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun a _ => hpoint a)
      rw [← Finset.mul_sum] at hh
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hh
    rw [add_assoc, hPQs]
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hdp : 100 * ((E.card : ℤ) + 1) * |d| < p := hd
    nlinarith
  have hApart : Disjoint (posImage p P ∪ negImage p Q) (blockUnion new) := by
    rw [hPQ, hnu]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz'
    exact Finset.disjoint_left.mp hdis hx (e.injective he ▸ hy)
  have hCover : (posImage p P ∪ negImage p Q) ∪ blockUnion new = A.image e := by
    rw [hPQ, hnu, ← Finset.image_union, hcover]
  have htotal : blockSum new = (d : ZMod p) := by
    have hh := blockSum_image blocks e.toAddMonoidHom e.injective
    exact hh.trans (hv ⟨blockSum blocks, Finset.mem_insert_self _ _⟩).symm
  let c : SignedConfig p (A.image e) R :=
    { P := P, Q := Q, d := d, blocks := new, positive := hP, negative := hQ,
      small := hsmall, pairwise := hnewp, apart := hApart, cover := hCover, total := htotal
      block_size := by
        intro D hD
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
        refine ⟨?_, addDissociated_map B e (hblocks B hB).2⟩
        rw [Finset.card_image_of_injective _ e.injective]
        exact (hblocks B hB).1 }
  exact ⟨c, hPQc, by simp [c, new]⟩

private lemma quantitative_ordering (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA0 : 0 ∉ A)
    (K R : ℕ) (hK : 1 ≤ K) (hR : 100000000 * K ^ 2 ≤ R)
    (hcount : 8 * (A.card + 2) ^ 2 < R.choose K)
    (hp : (1000 * (A.card + 1) * (2 * (65536 * R))) ^ (2 * (65536 * R) + 1) < p) :
    HasOrdering A := by
  classical
  have hRp : 0 < R := by nlinarith
  obtain ⟨E, hEA, blocks, hblocks, hpair, hdis, hcover, hres, hEcard⟩ :=
    dissociated_decomposition A (65536 * R) (by omega)
  have hcover' : E ∪ blockUnion blocks = A := hcover
  have hdis' : Disjoint E (blockUnion blocks) := disjoint_blockUnion hdis
  obtain ⟨u, hu, v, hv, hvb⟩ := small_dimension_rectifiable p A E hEA (blockSum blocks)
    (2 * (65536 * R)) (by omega) hres hp
  obtain ⟨c, hcard, hnil⟩ := rectified_configuration p A E blocks (65536 * R) hA0 hcover' hdis' hpair
    (fun D hD => ⟨(hblocks D hD).2.1.ge, (hblocks D hD).2.2⟩) u hu v hv hvb
  have hc : HasOrdering (A.image (scaleEquiv p u hu)) := by
    by_cases hb : c.blocks = []
    · exact c.empty_ordering hb
    · apply c.large_ends_ordering hb
      · rw [hcard]
        have he := hEcard (fun h => hb (hnil.mpr h))
        omega
      · exact hK
      · exact hR
      · rw [Finset.card_image_of_injective _ (scaleEquiv p u hu).injective]
        exact hcount
  exact HasOrdering.of_addEquiv A (scaleEquiv p u hu) hc

private lemma parameter_count_bound (c x : ℝ) (hc : 0 < c) (hx : 1 ≤ x) (n K : ℕ)
    (hn : (n : ℝ) ≤ Real.exp (c * x))
    (hK : 200 + 100 * c * x ≤ (K : ℝ)) : 8 * (n + 2) ^ 2 < 2 ^ K := by
  have hx0 : 0 ≤ x := by linarith
  have he : 1 ≤ Real.exp (c * x) := Real.one_le_exp_iff.mpr (mul_nonneg hc.le hx0)
  have hn2 : (n : ℝ) + 2 ≤ 3 * Real.exp (c * x) := by linarith
  have hh : (8 : ℝ) * ((n : ℝ) + 2) ^ 2 ≤ 72 * Real.exp (2 * (c * x)) := by
    have heq : Real.exp (2 * (c * x)) = Real.exp (c * x) ^ 2 := by
      rw [show 2 * (c * x) = c * x + c * x by ring, Real.exp_add, pow_two]
    rw [heq]
    nlinarith [sq_nonneg ((3 * Real.exp (c * x)) - ((n : ℝ) + 2))]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hlog72 : Real.log 72 ≤ 71 := by
    have hh := Real.log_le_sub_one_of_pos (x := (72 : ℝ)) (by norm_num)
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hlog : Real.log (72 * Real.exp (2 * (c * x))) < (K : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog2 hK0
    nlinarith [mul_nonneg hc.le hx0]
  have hp : (72 : ℝ) * Real.exp (2 * (c * x)) < (2 : ℝ) ^ K :=
    (Real.lt_pow_iff_log_lt (by positivity) (by norm_num)).mpr hlog
  exact_mod_cast hh.trans_lt hp

private lemma parameter_rectification_bound (n K : ℕ) (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c)
    (hn : (n : ℝ) ≤ Real.exp (c * x)) (hK : (K : ℝ) ≤ (201 + 100 * c) * x)
    (hxlarge : 30000000000000 * (201 + 100 * c) ^ 2 *
      (20000000000000000 * (201 + 100 * c) ^ 2 + c + 3) < x) :
    (((1000 * (n + 1) * (2 * (65536 * (100000000 * K ^ 2))))) ^
      (2 * (65536 * (100000000 * K ^ 2)) + 1) : ℝ) < Real.exp (x ^ 4) := by
  let H : ℝ := 201 + 100 * c
  let B : ℝ := 20000000000000000 * H ^ 2
  let E : ℝ := 30000000000000 * H ^ 2
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hx0 : 0 < x := by linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK2 : (K : ℝ) ^ 2 ≤ H ^ 2 * x ^ 2 := by
    have hh : (K : ℝ) ≤ H * x := hK
    nlinarith [sq_nonneg (H * x - K)]
  have hn1 : (n : ℝ) + 1 ≤ 2 * Real.exp (c * x) := by
    have hh : 1 ≤ Real.exp (c * x) := Real.one_le_exp_iff.mpr (by positivity)
    linarith
  have hn1log : Real.log ((n : ℝ) + 1) ≤ c * x + 1 := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 1) hn1
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hh
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let r : ℕ := 100000000 * K ^ 2
  let b : ℝ := 1000 * ((n : ℝ) + 1) * (2 * (65536 * (100000000 * (K : ℝ) ^ 2)))
  let e : ℕ := 2 * (65536 * r) + 1
  have hbase : b ≤ B * x ^ 2 * ((n : ℝ) + 1) := by
    dsimp [b, B, r]
    have hn0 : 0 ≤ (n : ℝ) + 1 := by positivity
    have hh := mul_le_mul_of_nonneg_right hK2 hn0
    nlinarith [sq_nonneg H, sq_nonneg x]
  have he : (e : ℝ) ≤ E * x ^ 2 := by
    dsimp [e, E, r]
    push_cast
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hH2 : 1 ≤ H ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hH2 (by positivity : (0 : ℝ) ≤ x ^ 2)]
  by_cases hb0 : b = 0
  · change b ^ e < Real.exp (x ^ 4)
    rw [hb0, zero_pow (by dsimp [e]; omega)]
    exact Real.exp_pos _
  have hbpos : 0 < b := lt_of_le_of_ne (by dsimp [b]; positivity) (Ne.symm hb0)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hlogb : Real.log b ≤ B + 2 * x + c * x + 1 := by
    have hh := Real.log_le_log hbpos hbase
    rw [Real.log_mul (ne_of_gt (mul_pos hBpos (sq_pos_of_pos hx0))) (by positivity),
      Real.log_mul hBpos.ne' (ne_of_gt (sq_pos_of_pos hx0)), Real.log_pow] at hh
    have hlogB := Real.log_le_self hBpos.le
    have hlogx := Real.log_le_self hx0.le
    calc
      Real.log b ≤ Real.log B + 2 * Real.log x + Real.log ((n : ℝ) + 1) := by simpa using hh
      _ ≤ B + 2 * x + (c * x + 1) := add_le_add
        (add_le_add hlogB (mul_le_mul_of_nonneg_left hlogx (by norm_num))) hn1log
      _ = _ := by ring
  have hlogb' : Real.log b ≤ (B + c + 3) * x := by
    have hB0 := hBpos.le
    nlinarith
  have hlarge' : E * (B + c + 3) < x := hxlarge
  have hexp : (e : ℝ) * Real.log b < x ^ 4 := by
    have hu : 0 ≤ (B + c + 3) * x := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlogb' (Nat.cast_nonneg e)
    have hmul' := mul_le_mul_of_nonneg_right he hu
    have hx3 : 0 < x ^ 3 := by positivity
    have hl := mul_lt_mul_of_pos_right hlarge' hx3
    nlinarith
  change b ^ e < Real.exp (x ^ 4)
  apply (Real.log_lt_log_iff (pow_pos hbpos e) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  exact hexp

private lemma parameters_for_large_prime (c : ℝ) (hc : 0 < c) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
      ∀ n : ℕ, (n : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4)) →
        ∃ K R : ℕ, 1 ≤ K ∧ 100000000 * K ^ 2 ≤ R ∧
          8 * (n + 2) ^ 2 < R.choose K ∧
          (1000 * (n + 1) * (2 * (65536 * R))) ^ (2 * (65536 * R) + 1) < p := by
  let M : ℝ := 30000000000000 * (201 + 100 * c) ^ 2 *
    (20000000000000000 * (201 + 100 * c) ^ 2 + c + 3)
  have ht : Filter.Tendsto (fun p : ℕ => (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hev : ∀ᶠ p : ℕ in Filter.atTop,
      max 1 M < (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4) :=
    ht.eventually (Filter.eventually_gt_atTop (max 1 M))
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨p₀, ?_⟩
  intro p hp hprime n hn
  let x := (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4)
  have hx : 1 ≤ x := le_of_lt ((le_max_left 1 M).trans_lt (hp₀ p hp))
  have hxM : M < x := (le_max_right 1 M).trans_lt (hp₀ p hp)
  let K := Nat.ceil (200 + 100 * c * x)
  let R := 100000000 * K ^ 2
  have hx0 : 0 ≤ x := by linarith
  have hceil : 200 + 100 * c * x ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : 1 ≤ K := by
    apply Nat.one_le_ceil_iff.mpr
    positivity
  have hKupper : (K : ℝ) ≤ (201 + 100 * c) * x := by
    have hh : (K : ℝ) < (200 + 100 * c * x) + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hcount : 8 * (n + 2) ^ 2 < R.choose K := by
    have hh := parameter_count_bound c x hc hx n K hn hceil
    have h2K : 2 * K ≤ R := by dsimp [R]; nlinarith
    exact hh.trans_le (choose_ge_two_power R K h2K)
  have hpre := parameter_rectification_bound n K x c hx hc hn hKupper hxM
  have hlognonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  have hxpow : x ^ (4 : ℕ) = Real.log (p : ℝ) := by
    dsimp [x]
    have hh := Real.rpow_inv_natCast_pow hlognonneg (by norm_num : (4 : ℕ) ≠ 0)
    simpa only [one_div, Nat.cast_ofNat] using hh
  rw [hxpow, Real.exp_log (by exact_mod_cast hprime.pos)] at hpre
  refine ⟨K, R, hKpos, le_rfl, hcount, ?_⟩
  change (1000 * (n + 1) * (2 * (65536 * (100000000 * K ^ 2)))) ^
    (2 * (65536 * (100000000 * K ^ 2)) + 1) < p
  exact_mod_cast hpre

/-- For every positive real `c`, there is a threshold such that for every prime `p` at or
above that threshold, a finite subset of `ZMod p` avoiding zero and of size at most
`exp (c * (log p) ^ (1 / 4))` has an ordering with pairwise distinct nonempty partial sums.

The empty prefix is omitted, so the total sum may be zero.

This is Theorem 1.2 of Benjamin Bedert and Noah Kravitz, *Graham's rearrangement conjecture
beyond the rectification barrier* (arXiv:2409.07403v2), using the existing formalization
of their prime-field theorem. -/
public theorem _root_.ZMod.exists_valid_ordering (c : ℝ) (hc : 0 < c) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
      ∀ A : Finset (ZMod p), 0 ∉ A →
        (A.card : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4)) →
        ∃ a : List (ZMod p), a.Nodup ∧ a.toFinset = A ∧
          (a.scanl (fun x y : ZMod p => x + y) 0).tail.Nodup := by
  obtain ⟨p₀, hp₀⟩ := parameters_for_large_prime c hc
  refine ⟨p₀, ?_⟩
  intro p hp hprime A hA0 hAsize
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨K, R, hK, hR, hcount, hrect⟩ := hp₀ p hp hprime A.card hAsize
  exact quantitative_ordering p A hA0 K R hK hR hcount hrect

end ValidOrdering
