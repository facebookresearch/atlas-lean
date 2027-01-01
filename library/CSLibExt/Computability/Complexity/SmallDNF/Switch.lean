/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SmallDNF.Compression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A common restriction for a layer of gates

Choose a fixed number of free coordinates. Each long branch recovers a large subset
of them. Count the remaining coordinates by a binomial coefficient, and average over
the choices of free coordinates. Only the exceptional restrictions need singleton terms.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.SmallDNF

open Finset Cslib.Logic.LegacyPL.ResK

variable {n w k b m L : ℕ} {S A U : Finset (Fin n)} {x z : Fin n → Bool}
  {f : (Fin n → Bool) → Bool}

private lemma cover_split (ha : A ⊆ S) (cost : (Fin n → Bool) → ℕ)
    (h : ∀ z ∈ cube A x, Cover f (cube (S \ A) z) (cost z)) :
    Cover f (cube S x) (∑ z ∈ cube A x, cost z) := by
  classical
  unfold Cover at h
  choose! F hc hl he using h
  refine ⟨(cube A x).biUnion F, card_biUnion_le.trans (sum_le_sum hc), ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, ht⟩ := mem_biUnion.mp ht
    exact hl z hz t ht
  · intro a
    rw [cube_split ha]
    constructor
    · rintro ⟨t, ht, hs⟩
      obtain ⟨z, hz, ht⟩ := mem_biUnion.mp ht
      obtain ⟨hm, hv⟩ := (he z hz a).mp ⟨t, ht, hs⟩
      exact ⟨⟨z, hz, hm⟩, hv⟩
    · rintro ⟨⟨z, hz, hm⟩, hv⟩
      obtain ⟨t, ht, hs⟩ := (he z hz a).mpr ⟨hm, hv⟩
      exact ⟨t, mem_biUnion.mpr ⟨z, hz, ht⟩, hs⟩

private lemma cover_uniform (ha : A ⊆ S) (h : ∀ z ∈ cube A x, Cover f (cube (S \ A) z) L) :
    Cover f (cube S x) (2 ^ #A * L) := by
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, card_cube] using cover_split ha (fun _ => L) h

/-- Suppose `b ≤ #S` and every `b`-dimensional subcube of `cube S x` admits a DNF cover
of the true points of `f` with at most `L` terms. Then `2 ^ (#S - b) * L` terms suffice
for the true points in `cube S x`. -/
lemma cover_dimension (hb : b ≤ #S)
    (h : ∀ T : Finset (Fin n), ∀ y, #T = b → cube T y ⊆ cube S x → Cover f (cube T y) L) :
    Cover f (cube S x) (2 ^ (#S - b) * L) := by
  obtain ⟨A, ha, hA⟩ := exists_subset_card_eq (show #S - b ≤ #S by omega)
  rw [← hA]
  apply cover_uniform ha
  intro y hy
  exact h _ _ (by rw [card_sdiff_of_subset ha, hA]; omega)
    (cube_subset sdiff_subset (cube_subset ha self_mem_cube hy))

/-- For any Boolean function `f`, its true points in `cube S x` have a DNF cover with
at most `2 ^ #S` terms. -/
lemma cover_table (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) :
    Cover f (cube S x) (2 ^ #S) := by
  rw [← mul_one (2 ^ #S)]
  apply cover_uniform (Subset.refl S)
  intro z _
  apply cover_constant
  intro y hy
  have he : y = z := funext fun i => mem_cube.mp hy i (by simp)
  rw [he]

private lemma ratio {N m q d : ℕ} (hd : m * d + m ≤ N) (hq : q ≤ m) :
    N.choose (m - q) * d ^ q ≤ N.choose m := by
  induction q with
  | zero => simp
  | succ q ih =>
    let t := m - (q + 1)
    have ht : t + 1 = m - q := by unfold t; omega
    have hs : N.choose t * d ≤ N.choose (m - q) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
      rw [← ht, Nat.choose_succ_right_eq, mul_assoc]
      apply Nat.mul_le_mul_left
      rw [mul_comm d]
      exact (Nat.mul_le_mul_right d (show t.succ ≤ m by omega)).trans (by omega)
    rw [pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hs).trans (ih (by omega))

private lemma price {N q : ℕ} (hn : N = 2 ^ 32 * w * m) (hw : 0 < w)
    (hm : m = 2 * b) (hq : b ≤ q) (hqm : q ≤ m) :
    (m + 1) * (2 ^ m * (128 * w) ^ q * N.choose (m - q)) * 2 ^ (m + b) ≤ N.choose m := by
  have hd : m * (2 ^ 31 * w) + m ≤ N := by
    rw [hn, mul_comm m, show 2 ^ 32 * w * m = (2 ^ 31 * w) * m + (2 ^ 31 * w) * m by ring]
    apply Nat.add_le_add_left
    exact Nat.le_mul_of_pos_left _ (by positivity)
  apply le_trans _ (ratio hd hqm)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show m + 1 ≤ 2 ^ m from Nat.lt_two_pow_self)))
  rw [show (128 : ℕ) = 2 ^ 7 by decide, mul_pow (2 ^ 7), mul_pow (2 ^ 31), ← pow_mul,
    ← pow_mul]
  calc
    _ = N.choose (m - q) * (2 ^ (m + m + 7 * q + (m + b)) * w ^ q) := by
      simp only [pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma large_path (F : ℕ → Fin (2 ^ k) → (Fin n → Bool) → Bool)
    (G : ∀ j i, Guide (cube U x) (F j i) w)
    (finish : ∀ T y, #T = b → cube T y ⊆ cube U x →
      (∀ j < m, ∀ i, Easy (cube T y) (F j i) k) → Cover f (cube T y) L)
    {S : Finset (Fin n)} {z : Fin n → Bool} (h : ℕ) (hm : h ≤ m) (hs : cube S z ⊆ cube U x)
    (done : ∀ j < m, h ≤ j → ∀ i, Easy (cube S z) (F j i) k)
    (fail : ¬ Cover f (cube S z) (2 ^ (#S - b) * L)) :
    ∃ A ⊆ S, #S ≤ b + #A ∧ ∃ y ∈ cube S z, Path (fun j i => (G j i).read) h y A := by
  by_cases hsmall : #S ≤ b
  · exact ⟨∅, empty_subset _, by simpa, z, self_mem_cube, .nil _ _⟩
  cases h with
  | zero =>
    exfalso
    apply fail
    apply cover_dimension (by omega)
    intro T y ht hy
    exact finish T y ht (hy.trans hs) fun j hj i => (done j hj (Nat.zero_le _) i).mono hy
  | succ h =>
    by_cases ready : ∀ i, Easy (cube S z) (F h i) k
    · have earlier : ∀ j < m, h ≤ j → ∀ i, Easy (cube S z) (F j i) k := by
        intro j hj hj'
        rcases hj'.eq_or_lt with rfl | hlt
        · exact ready
        · exact done j hj hlt
      obtain ⟨A, ha, hc, y, hy, hp⟩ := large_path F G finish h (by omega) hs earlier fail
      exact ⟨A, ha, hc, y, hy, .skip hp⟩
    push Not at ready
    obtain ⟨i, hi⟩ := ready
    obtain ⟨J, hj, hkj, hbatch⟩ := (G h i).batch hs hi
    have hjc := card_le_card hj
    by_cases short : #(S \ J) ≤ b
    · obtain ⟨y, hy, hb⟩ := hbatch z self_mem_cube
      rw [card_sdiff_of_subset hj] at short
      refine ⟨J, hj, by omega, y, cube_subset hj self_mem_cube hy, ?_⟩
      simpa using Path.hit (read := fun j i => (G j i).read) (h := h) i hkj hb
        (cube_symm hy) (.nil _ _) (by simp)
    have bad : ∃ v ∈ cube J z, ¬ Cover f (cube (S \ J) v) (2 ^ (#(S \ J) - b) * L) := by
      by_contra! good
      apply fail
      have he := cover_uniform hj good
      rwa [← mul_assoc, ← pow_add, show #J + (#(S \ J) - b) = #S - b by
        rw [card_sdiff_of_subset hj] at short ⊢; omega] at he
    obtain ⟨v, hv, hfail⟩ := bad
    have hsub : cube (S \ J) v ⊆ cube S z :=
      cube_subset sdiff_subset (cube_subset hj self_mem_cube hv)
    obtain ⟨A, ha, hc, u, hu, hp⟩ := large_path F G finish (h + 1) hm (hsub.trans hs)
      (fun j hj hl t => (done j hj hl t).mono hsub) hfail
    obtain ⟨y, hy, hb⟩ := hbatch u (hsub hu)
    have hd : Disjoint J A := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (ha h₂)).2 h₁
    refine ⟨J ∪ A, union_subset hj (ha.trans sdiff_subset), ?_, y,
      cube_subset hj (hsub hu) hy, .hit i hkj hb (cube_symm hy) hp hd⟩
    rw [card_union_of_disjoint hd]
    rw [card_sdiff_of_subset hj] at hc
    omega
termination_by (#S, h)
decreasing_by
  · omega
  · rw [card_sdiff_of_subset hj]
    omega

private noncomputable def records (U : Finset (Fin n)) (x y : Fin n → Bool) (m q : ℕ)
    (D : (Fin n → Bool) → Finset (Fin n) → Prop) :=
  (outputs D q y).biUnion fun A => (U.powersetCard (m - q)).image fun T =>
    (A ∪ T, fun i => if i ∈ A ∪ T then x i else y i)

private lemma count_records {D : (Fin n → Bool) → Finset (Fin n) → Prop}
    (hd : ∀ q y, #(outputs D q y) ≤ 2 ^ m * (128 * w) ^ q)
    (hu : #U = 2 ^ 32 * w * m) (hw : 0 < w) (hm : m = 2 * b) (x : Fin n → Bool) :
    #((cube U x).biUnion fun y => ((range (m + 1)).filter (b ≤ ·)).biUnion fun q =>
      records U x y m q D) * 2 ^ (m + b) ≤ 2 ^ #U * (#U).choose m := by
  let Q := (range (m + 1)).filter (b ≤ ·)
  have hq : #Q ≤ m + 1 := (card_filter_le _ _).trans (by rw [card_range])
  have bound (y : Fin n → Bool) (q) (hq' : q ∈ Q) :
      (m + 1) * #(records U x y m q D) * 2 ^ (m + b) ≤ (#U).choose m := by
    obtain ⟨hr, hb⟩ := mem_filter.mp hq'
    apply le_trans _ (price hu hw hm hb (Nat.le_of_lt_succ (mem_range.mp hr)))
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.mul_le_mul_right _ (hd q y))
    apply card_biUnion_le_card_mul
    exact fun _ _ => card_image_le.trans (card_powersetCard _ _).le
  rw [← card_cube U x]
  apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((#U).choose m) ?_).trans (by simp)
  intro y _
  apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
  rw [← mul_assoc, mul_sum, sum_mul]
  exact (sum_le_sum (bound y)).trans (by simpa [Q] using Nat.mul_le_mul_right ((#U).choose m) hq)

private lemma average {D : (Fin n → Bool) → Finset (Fin n) → Prop}
    (hd : ∀ q y, #(outputs D q y) ≤ 2 ^ m * (128 * w) ^ q)
    (hu : #U = 2 ^ 32 * w * m) (hw : 0 < w) (hm : m = 2 * b) (x : Fin n → Bool)
    (bad : ∀ S ∈ U.powersetCard m, ∀ z ∈ cube (U \ S) x, ¬ Cover f (cube S z) L →
      ∃ A ⊆ S, #S ≤ b + #A ∧ ∃ y ∈ cube S z, D y A) :
    ∃ S ∈ U.powersetCard m, ∃ B : Finset (Fin n → Bool),
      #B ≤ 2 ^ (#U - (m + b)) ∧ ∀ z ∈ cube (U \ S) x, z ∉ B → Cover f (cube S z) L := by
  let P := (cube U x).biUnion fun y => ((range (m + 1)).filter (b ≤ ·)).biUnion fun q =>
    records U x y m q D
  have hN : m + b ≤ #U := by
    rw [hu]
    have hw' : 2 ≤ 2 ^ 32 * w := by
      exact le_trans (by decide : 2 ≤ 2 ^ 32) (Nat.le_mul_of_pos_right _ hw)
    have := Nat.mul_le_mul_right m hw'
    omega
  have cost : #P ≤ #(U.powersetCard m) * 2 ^ (#U - (m + b)) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ (m + b))
    rw [card_powersetCard, mul_assoc, ← pow_add, Nat.sub_add_cancel hN, mul_comm ((#U).choose m)]
    exact count_records hd hu hw hm x
  have hex : (U.powersetCard m).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨S, hs, hc⟩ := exists_card_fiber_le_of_card_le_mul (f := Prod.fst) hex cost
  refine ⟨S, hs, (P.filter fun p => p.1 = S).image Prod.snd, card_image_le.trans hc, ?_⟩
  intro z hz hnot
  by_contra hn
  obtain ⟨A, ha, hq, y, hy, hp⟩ := bad S hs z hz hn
  obtain ⟨hsu, hsm⟩ := mem_powersetCard.mp hs
  have hym : y ∈ cube U x := cube_subset hsu (cube_subset sdiff_subset self_mem_cube hz) hy
  have hle := card_le_card ha
  apply hnot
  refine mem_image.mpr ⟨(S, z), mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
  refine mem_biUnion.mpr ⟨y, hym, mem_biUnion.mpr ⟨#A,
    mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, ?_⟩⟩
  refine mem_biUnion.mpr ⟨A, mem_outputs.mpr ⟨rfl, hp⟩, mem_image.mpr ⟨S \ A,
    mem_powersetCard.mpr ⟨sdiff_subset.trans hsu, by rw [card_sdiff_of_subset ha, hsm]⟩, ?_⟩⟩
  rw [union_sdiff_of_subset ha]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    exact (mem_cube.mp hz i fun he => (mem_sdiff.mp he).2 hi).symm
  · rw [ite_eq_right hi]
    exact mem_cube.mp hy i hi

/-- Let `w > 0` and `#U = 2^33 * w * b`. Suppose each `F j i` has certificates of size at
most `w` on some output side in `cube U x`. Suppose the true points of `f` have a DNF cover
with at most `L` terms on each `b`-dimensional subcube of `cube U x` where every `F j i`
with `j < 2 * b` and `i < 2^k` has certificates of size at most `k` on both sides. Then the
true points of `f` in `cube U x` have a DNF cover with at most `2 ^ (#U - b) * (L + 1)` terms. -/
theorem switch (F : ℕ → Fin (2 ^ k) → (Fin n → Bool) → Bool)
    (hw : 0 < w) (hu : #U = 2 ^ 33 * w * b)
    (sides : ∀ j i, ∃ c, Side (cube U x) (F j i) w c)
    (finish : ∀ T y, #T = b → cube T y ⊆ cube U x →
      (∀ j < 2 * b, ∀ i, Easy (cube T y) (F j i) k) → Cover f (cube T y) L) :
    Cover f (cube U x) (2 ^ (#U - b) * (L + 1)) := by
  classical
  let m := 2 * b
  have hn : #U = 2 ^ 32 * w * m := by rw [hu]; unfold m; ring
  have guides (j i) : Nonempty (Guide (cube U x) (F j i) w) := (sides j i).choose_spec.guide
  let G := fun j i => Classical.choice (guides j i)
  have hd := card_path (fun j i => (G j i).read) (fun j i => (G j i).size) m
  have bad (S) (hs : S ∈ U.powersetCard m) (z) (hz : z ∈ cube (U \ S) x)
      (fail : ¬ Cover f (cube S z) (2 ^ (m - b) * L)) :
      ∃ A ⊆ S, #S ≤ b + #A ∧ ∃ y ∈ cube S z, Path (fun j i => (G j i).read) m y A := by
    obtain ⟨hsu, hc⟩ := mem_powersetCard.mp hs
    exact large_path F G finish m le_rfl (cube_subset hsu (cube_subset sdiff_subset
      self_mem_cube hz)) (fun _ hj hj' => (not_lt_of_ge hj' hj).elim) (by rwa [hc])
  obtain ⟨S, hs, B, hB, good⟩ := average hd hn hw (b := b) rfl x bad
  obtain ⟨hsu, hc⟩ := mem_powersetCard.mp hs
  let A := U \ S
  have he : U \ A = S := by
    ext i
    simp only [A, mem_sdiff]
    have := @hsu i
    tauto
  have hN : m + b ≤ #U := by
    have := Nat.mul_le_mul_right m (show 2 ≤ 2 ^ 32 * w from
      le_trans (by decide : 2 ≤ 2 ^ 32) (Nat.le_mul_of_pos_right _ hw))
    unfold m at *
    omega
  let cost (z : Fin n → Bool) := 2 ^ (m - b) * L + if z ∈ B then 2 ^ m else 0
  have h (z) (hz : z ∈ cube A x) : Cover f (cube (U \ A) z) (cost z) := by
    rw [he]
    unfold cost
    split
    · apply (cover_table f S z).mono
      rw [hc]
      exact Nat.le_add_left _ _
    · exact (good _ hz (by assumption)).mono (Nat.le_add_right _ _)
  apply (cover_split (show A ⊆ U from sdiff_subset) cost h).mono
  unfold cost
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_id, Nat.cast_id, card_cube, show #A = #U - m by rw [card_sdiff_of_subset hsu, hc],
    ← mul_assoc, ← pow_add, show #U - m + (m - b) = #U - b by unfold m at *; omega,
    mul_add, mul_one]
  apply Nat.add_le_add_left
  have hle : #{z ∈ cube A x | z ∈ B} ≤ #B := card_le_card fun _ hz => (mem_filter.mp hz).2
  apply (Nat.mul_le_mul_right _ (hle.trans hB)).trans
  rw [← pow_add, show #U - (m + b) + m = #U - b by omega]

end Cslib.Complexity.Classes.SmallDNF
