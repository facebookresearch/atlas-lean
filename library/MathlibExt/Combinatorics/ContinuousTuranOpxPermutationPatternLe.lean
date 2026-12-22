/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound
import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
import Mathlib.Data.Finset.Sort

/-!
# Continuous Turán numbers of permutation patterns

A grid of ordered bands with an occupied cell in every intersection contains any permutation
pattern of the same size. To bound the number of cells in the absence of such a grid, contract
square blocks. Blocks meeting few rows and few columns contribute a small multiple of the
contracted count. For the others, repeated bisection finds common bands in any sufficiently
large family of dense projections within a strip. Finally, grid sampling transfers the count
to area, with the spacing controlled by the consecutive gaps of the pattern.
-/

namespace MetaMathlibExt

open Finset

namespace PermutationGrid

-- The coordinates need not be constant along a band, only separated between bands.
private def HasGrid (A : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ u : Fin k → Fin k → ℕ × ℕ, (∀ i j, u i j ∈ A) ∧
    (∀ i i' j j', i < i' → (u i j).1 < (u i' j').1) ∧
    (∀ i i' j j', j < j' → (u i j).2 < (u i' j').2)

-- Among the rows in R, choose k increasing rows with l common ordered column bands.
private def Bands (R : Finset ℕ) (s : ℕ → Finset ℕ) (k l : ℕ) : Prop :=
  ∃ r : Fin k ↪o ℕ, (∀ i, r i ∈ R) ∧ ∃ f : Fin k → ℕ → ℕ,
    (∀ i j, j < l → f i j ∈ s (r i)) ∧
    ∀ i i' j j', j < j' → j' < l → f i j < f i' j'

private lemma large_part {R : Finset ℕ} {b : ℕ} (h : 2 * b < R.card)
    (p q : ℕ → Prop) (hpq : ∀ i ∈ R, p i ∨ q i) :
    (∃ T ⊆ R, b < T.card ∧ ∀ i ∈ T, p i) ∨ (∃ T ⊆ R, b < T.card ∧ ∀ i ∈ T, q i) := by
  classical
  have hsub : R ⊆ R.filter p ∪ R.filter q := by
    intro i hi
    simpa only [mem_union, mem_filter, hi, true_and] using hpq i hi
  obtain ⟨T, ht, hT | hT⟩ := exists_subset_or_subset_of_two_mul_lt_card
    (h.trans_le (card_le_card hsub))
  · exact .inl ⟨T, hT.trans (filter_subset _ _), ht, fun _ hi => (mem_filter.mp (hT hi)).2⟩
  · exact .inr ⟨T, hT.trans (filter_subset _ _), ht, fun _ hi => (mem_filter.mp (hT hi)).2⟩

-- At each bisection, keep rows with at least half the required count on the same side,
-- agreeing on whether the other side is empty. A nonempty side supplies one extra band.
private lemma bands_of_dense {k l d a : ℕ} {R : Finset ℕ} {s : ℕ → Finset ℕ}
    (hR : k * 4 ^ d < R.card) (hs : ∀ i ∈ R, s i ⊆ Ico a (a + 2 ^ d))
    (hd : ∀ i ∈ R, 2 ^ l ≤ (s i).card) : Bands R s k l := by
  induction d generalizing a R s l <;> cases l
  case zero.zero | succ.zero =>
    have hk : k ≤ R.card := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hR.le
    exact ⟨_, R.orderEmbOfCardLe_mem hk, fun _ _ => 0, by simp, by simp⟩
  case zero.succ l =>
    simp only [pow_succ] at hd
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hR)
    have h := (hd i hi).trans (card_le_card (hs i hi))
    simp only [pow_zero, Nat.card_Ico, Nat.add_sub_cancel_left] at h
    have : 0 < 2 ^ l := by positivity
    omega
  case succ.succ d ih l =>
    simp only [pow_succ] at hd
    let m := a + 2 ^ d
    let L (i : ℕ) := (s i).filter (· < m)
    let U (i : ℕ) := (s i).filter (fun x => ¬ x < m)
    have hL (i) (hi : i ∈ R) : L i ⊆ Ico a (a + 2 ^ d) := by
      intro x hx
      obtain ⟨hx, hxm⟩ := mem_filter.mp hx
      exact mem_Ico.mpr ⟨(mem_Ico.mp (hs i hi hx)).1, hxm⟩
    have hU (i) (hi : i ∈ R) : U i ⊆ Ico m (m + 2 ^ d) := by
      intro x hx
      obtain ⟨hx, hxm⟩ := mem_filter.mp hx
      have h := (mem_Ico.mp (hs i hi hx)).2
      rw [pow_succ] at h
      exact mem_Ico.mpr ⟨le_of_not_gt hxm, by unfold m; omega⟩
    have hsum (i) : (L i).card + (U i).card = (s i).card :=
      card_filter_add_card_filter_not (· < m)
    have hsize : 2 * (2 * (k * 4 ^ d)) < R.card := by
      rw [pow_succ, ← mul_assoc] at hR
      omega
    have hempty {T : Finset ℕ} (hT : T ⊆ R) (ht : k * 4 ^ d < T.card)
        {b : ℕ} (hb : ∀ i ∈ T, s i ⊆ Ico b (b + 2 ^ d)) : Bands R s k (l + 1) := by
      obtain ⟨r, hr, f, hf⟩ := ih ht hb (l := l + 1) (fun i hi => by
        rw [pow_succ]; exact hd i (hT hi))
      exact ⟨r, fun i => hT (hr i), f, hf⟩
    rcases large_part hsize (fun i => 2 ^ l ≤ (L i).card) (fun i => 2 ^ l ≤ (U i).card)
        (fun i hi => by have := hd i hi; have := hsum i; omega) with
      ⟨T, hT, ht, hbig⟩ | ⟨T, hT, ht, hbig⟩
    · rcases large_part ht (fun i => U i = ∅) (fun i => (U i).Nonempty)
          (fun i _ => (U i).eq_empty_or_nonempty) with
        ⟨V, hV, hv, he⟩ | ⟨V, hV, hv, he⟩
      · refine hempty (hV.trans hT) hv (b := a) fun i hi => ?_
        have heq : L i = s i := eq_of_subset_of_card_le (filter_subset _ _) (by
          simpa [he i hi] using (hsum i).symm.le)
        exact heq ▸ hL i (hT (hV hi))
      obtain ⟨r, hr, f, hf, ho⟩ := ih hv (fun i hi => hL i (hT (hV hi)))
        (fun i hi => hbig i (hV hi))
      choose g hg using fun i => he (r i) (hr i)
      refine ⟨r, fun i => hT (hV (hr i)), fun i j => if j < l then f i j else g i, ?_, ?_⟩
      · intro i j hj
        dsimp only
        split
        · exact (mem_filter.mp (hf i j ‹_›)).1
        · exact (mem_filter.mp (hg i)).1
      · intro i i' j j' hj hj'
        have hjl : j < l := by omega
        simp only [ite_eq_left hjl]
        split
        · exact ho i i' j j' hj ‹_›
        · exact lt_of_lt_of_le (mem_filter.mp (hf i j hjl)).2
            (le_of_not_gt (mem_filter.mp (hg i')).2)
    · rcases large_part ht (fun i => L i = ∅) (fun i => (L i).Nonempty)
          (fun i _ => (L i).eq_empty_or_nonempty) with
        ⟨V, hV, hv, he⟩ | ⟨V, hV, hv, he⟩
      · refine hempty (hV.trans hT) hv (b := m) fun i hi => ?_
        have heq : U i = s i := eq_of_subset_of_card_le (filter_subset _ _) (by
          simpa [he i hi] using (hsum i).symm.le)
        exact heq ▸ hU i (hT (hV hi))
      obtain ⟨r, hr, f, hf, ho⟩ := ih hv (fun i hi => hU i (hT (hV hi)))
        (fun i hi => hbig i (hV hi))
      choose g hg using fun i => he (r i) (hr i)
      refine ⟨r, fun i => hT (hV (hr i)), fun i j => if j = 0 then g i else f i (j - 1), ?_, ?_⟩
      · intro i j hj
        dsimp only
        split
        · exact (mem_filter.mp (hg i)).1
        · exact (mem_filter.mp (hf i _ (by omega))).1
      · intro i i' j j' hj hj'
        simp only [ite_eq_right (show j' ≠ 0 by omega)]
        split
        · exact lt_of_lt_of_le (mem_filter.mp (hg i)).2
            (le_of_not_gt (mem_filter.mp (hf i' (j' - 1) (by omega))).2)
        · exact ho i i' _ _ (by omega) (by omega)

private def block (B : ℕ) (p : ℕ × ℕ) := (p.1 / B, p.2 / B)

private def tile (A : Finset (ℕ × ℕ)) (B : ℕ) (z : ℕ × ℕ) :=
  A.filter (fun p => block B p = z)

private lemma mem_band {x B : ℕ} (hB : 0 < B) : x ∈ Ico (x / B * B) (x / B * B + B) :=
  mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hB⟩

private lemma tile_subset (A : Finset (ℕ × ℕ)) {B : ℕ} (hB : 0 < B) (z : ℕ × ℕ) :
    tile A B z ⊆ Ico (z.1 * B) (z.1 * B + B) ×ˢ Ico (z.2 * B) (z.2 * B + B) := by
  intro p hp
  obtain ⟨_, rfl⟩ := mem_filter.mp hp
  exact mem_product.mpr ⟨mem_band hB, mem_band hB⟩

private lemma grid_of_contraction {A : Finset (ℕ × ℕ)} {B k : ℕ}
    (h : HasGrid (A.image (block B)) k) : HasGrid A k := by
  obtain ⟨u, hu, hx, hy⟩ := h
  choose v hv he using fun i j => mem_image.mp (hu i j)
  refine ⟨v, hv, ?_, ?_⟩
  · intro i i' j j' hi
    have h := hx i i' j j' hi
    rw [← he, ← he] at h
    exact Nat.lt_of_div_lt_div h
  · intro i i' j j' hj
    have h := hy i i' j j' hj
    rw [← he, ← he] at h
    exact Nat.lt_of_div_lt_div h

private lemma grid_of_swap {A : Finset (ℕ × ℕ)} {k : ℕ}
    (h : HasGrid (A.image Prod.swap) k) : HasGrid A k := by
  obtain ⟨u, hu, hx, hy⟩ := h
  refine ⟨fun i j => (u j i).swap, ?_, fun i i' j j' => hy j j' i i',
    fun i i' j j' => hx j j' i i'⟩
  intro i j
  obtain ⟨p, hp, he⟩ := mem_image.mp (hu j i)
  simpa [← he] using hp

-- Count blocks with many occupied second coordinates, one horizontal strip at a time.
private def wide (A : Finset (ℕ × ℕ)) (B m k : ℕ) :=
  (range m ×ˢ range m).filter fun z => 2 ^ k ≤ ((tile A B z).image Prod.snd).card

private lemma card_wide {A : Finset (ℕ × ℕ)} {k : ℕ} (h : ¬ HasGrid A k) (d m : ℕ) :
    (wide A (2 ^ d) m k).card ≤ k * 4 ^ d * m := by
  let B := 2 ^ d
  let W := wide A B m k
  suffices W.card ≤ k * 4 ^ d * (range m).card by simpa [W, B] using this
  refine card_le_mul_card_image_of_maps_to (f := Prod.snd)
    (fun z hz => (mem_product.mp (mem_filter.mp hz).1).2) _ ?_
  intro y _
  let T := W.filter (fun z => z.2 = y)
  let R := T.image Prod.fst
  let s (x : ℕ) := (tile A B (x, y)).image Prod.snd
  have hcard : R.card = T.card := card_image_of_injOn (by
    intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  change T.card ≤ _
  rw [← hcard]
  by_contra! hR
  have hs (x) (_ : x ∈ R) : s x ⊆ Ico (y * B) (y * B + 2 ^ d) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact (mem_product.mp (tile_subset A (show 0 < B by unfold B; positivity) (x, y) hp)).2
  have hd (x) (hx : x ∈ R) : 2 ^ k ≤ (s x).card := by
    obtain ⟨⟨x', y'⟩, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    change y' = y at he
    subst y'
    exact (mem_filter.mp hz).2
  obtain ⟨r, _, f, hf, ho⟩ := bands_of_dense hR hs hd
  choose u hu he using fun i (j : Fin k) => mem_image.mp (hf i j j.isLt)
  have hx (i j) : (u i j).1 / B = r i := congrArg Prod.fst (mem_filter.mp (hu i j)).2
  apply h
  refine ⟨u, fun i j => (mem_filter.mp (hu i j)).1, ?_, ?_⟩
  · intro i i' j j' hi
    apply Nat.lt_of_div_lt_div (c := B)
    rw [hx, hx]
    exact r.strictMono hi
  · intro i i' j j' hj
    rw [he, he]
    exact ho i i' j j' hj j'.isLt

-- Split the count into ordinary blocks and the union of the two exceptional families.
private lemma count_blocks {A : Finset (ℕ × ℕ)} {k d m : ℕ} (h : ¬ HasGrid A k)
    (hA : A.image (block (2 ^ d)) ⊆ range m ×ˢ range m) :
    A.card ≤ (A.image (block (2 ^ d))).card * (2 ^ k) ^ 2 +
      (k * 4 ^ d * m + k * 4 ^ d * m) * (2 ^ d) ^ 2 := by
  let B := 2 ^ d
  let S := A.image (block B)
  let W := wide A B m k
  let V := wide (A.image Prod.swap) B m k
  let E := W ∪ V.image Prod.swap
  let w (z : ℕ × ℕ) := (tile A B z).card
  have hE : E.card ≤ k * 4 ^ d * m + k * 4 ^ d * m :=
    (card_union_le _ _).trans (Nat.add_le_add (card_wide h d m)
      (card_image_le.trans (card_wide (fun hg => h (grid_of_swap hg)) d m)))
  have hsmall (z) (hz : z ∈ S) (he : z ∉ E) : w z ≤ (2 ^ k) ^ 2 := by
    have hz' := hA hz
    have hy : ((tile A B z).image Prod.snd).card ≤ 2 ^ k := by
      by_contra! ht
      exact he (mem_union_left _ (mem_filter.mpr ⟨hz', ht.le⟩))
    have hx : ((tile A B z).image Prod.fst).card ≤ 2 ^ k := by
      have hsub : (tile A B z).image Prod.fst ⊆
          (tile (A.image Prod.swap) B z.swap).image Prod.snd := by
        intro x hmem
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
        obtain ⟨hp, heq⟩ := mem_filter.mp hp
        exact mem_image.mpr ⟨p.swap, mem_filter.mpr ⟨mem_image_of_mem _ hp,
          congrArg Prod.swap heq⟩, rfl⟩
      by_contra! ht
      have hv : z.swap ∈ V := mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp hz').2, (mem_product.mp hz').1⟩, ht.le.trans (card_le_card hsub)⟩
      exact he (mem_union_right _ (mem_image.mpr ⟨z.swap, hv, rfl⟩))
    have hsub : tile A B z ⊆ (tile A B z).image Prod.fst ×ˢ (tile A B z).image Prod.snd :=
      fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    exact (card_le_card hsub).trans (by rw [card_product, sq]; exact Nat.mul_le_mul hx hy)
  have hlarge (z) : w z ≤ B ^ 2 := by
    have hB : 0 < B := by unfold B; positivity
    simpa [sq] using card_le_card (tile_subset A hB z)
  have hsum : A.card = ∑ z ∈ S, w z :=
    card_eq_sum_card_fiberwise (f := block B) (fun p hp => mem_image_of_mem _ hp)
  rw [hsum, ← sum_filter_add_sum_filter_not S (fun z => z ∈ E) w, add_comm]
  apply Nat.add_le_add
  · exact (sum_le_card_nsmul _ _ _ (fun z hz => hsmall z (mem_filter.mp hz).1
      (mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  · have hsub : S.filter (· ∈ E) ⊆ E := fun _ hz => (mem_filter.mp hz).2
    exact (sum_le_card_nsmul _ _ _ (fun z _ => hlarge z)).trans
      (Nat.mul_le_mul_right _ ((card_le_card hsub).trans hE))

-- Eight times the maximum ordinary block size leaves room for rounding and exceptions.
private lemma card_le_of_no_grid {n k : ℕ} {A : Finset (ℕ × ℕ)}
    (hA : A ⊆ range n ×ˢ range n) (h : ¬ HasGrid A k) :
    A.card ≤ (2 ^ (2 * k + 3)) ^ 5 * n := by
  let d := 2 * k + 3
  let B := 2 ^ d
  have hB : B = 8 * (2 ^ k) ^ 2 := by
    unfold B d
    rw [pow_add, mul_comm 2 k, pow_mul, mul_comm]
    rfl
  have hpos : 0 < (2 ^ k : ℕ) ^ 2 := by positivity
  have hBpos : 0 < B := by omega
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hn : n < B
    · refine (card_le_card hA).trans ?_
      rw [card_product, card_range]
      exact Nat.mul_le_mul_right n (hn.le.trans (Nat.le_self_pow (by decide : 5 ≠ 0) B))
    let m := n / B + 1
    have hm : m * B ≤ 2 * n := by
      unfold m
      rw [add_mul, one_mul]
      have := Nat.div_mul_le_self n B
      omega
    have hmn : m < n := by
      have := (Nat.mul_le_mul_left m (show 8 ≤ B by omega)).trans hm
      omega
    have hmem {x : ℕ} (hx : x ∈ range n) : x / B ∈ range m :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hx).le))
    have hsub : A.image (block B) ⊆ range m ×ˢ range m := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp (hA hp)
      exact mem_product.mpr ⟨hmem hx, hmem hy⟩
    have hrec := ih m hmn hsub (fun hg => h (grid_of_contraction hg))
    have hk : k ≤ B := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (show k ≤ d by unfold d; omega))
    have hd : 4 ^ d = B ^ 2 := by unfold B; rw [← pow_mul, mul_comm, pow_mul]; rfl
    have hscale : m * ((2 ^ k) ^ 2 + 2) ≤ n := by
      have he := Nat.mul_le_mul_left m (show 2 * ((2 ^ k) ^ 2 + 2) ≤ B by omega)
      rw [mul_left_comm] at he
      omega
    calc
      A.card ≤ _ := count_blocks (d := d) h hsub
      _ ≤ B ^ 5 * m * (2 ^ k) ^ 2 + (B * B ^ 2 * m + B * B ^ 2 * m) * B ^ 2 := by
        rw [hd]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hrec)
          (Nat.mul_le_mul_right _ (Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))))
      _ = B ^ 5 * (m * ((2 ^ k) ^ 2 + 2)) := by ring
      _ ≤ B ^ 5 * n := Nat.mul_le_mul_left _ hscale

-- Each point selects the intersection indexed by its two ranks. Injectivity makes each
-- selected coordinate depend only on the corresponding coordinate of the point.
private lemma contains_of_grid {P : Finset (ℝ × ℝ)} {A : Finset (ℕ × ℕ)}
    (hx : Set.InjOn Prod.fst (P : Set (ℝ × ℝ))) (hy : Set.InjOn Prod.snd (P : Set (ℝ × ℝ)))
    (h : HasGrid A P.card) : CellsContainPattern A P := by
  obtain ⟨u, hu, h₁, h₂⟩ := h
  let X := (P.image Prod.fst).orderIsoOfFin (card_image_of_injOn hx)
  let Y := (P.image Prod.snd).orderIsoOfFin (card_image_of_injOn hy)
  let i (p : P) := X.symm ⟨p.val.1, mem_image_of_mem _ p.property⟩
  let j (p : P) := Y.symm ⟨p.val.2, mem_image_of_mem _ p.property⟩
  let f := Function.extend (fun p : P => p.val.1) (fun p => (u (i p) (j p)).1) (fun _ => 0)
  let g := Function.extend (fun p : P => p.val.2) (fun p => (u (i p) (j p)).2) (fun _ => 0)
  have hf (p : ℝ × ℝ) (hp : p ∈ P) : f p.1 = (u (i ⟨p, hp⟩) (j ⟨p, hp⟩)).1 := by
    have hinj : Function.Injective (fun p : P => p.val.1) :=
      fun p q he => Subtype.ext (hx p.property q.property he)
    exact hinj.extend_apply _ _ ⟨p, hp⟩
  have hg (p : ℝ × ℝ) (hp : p ∈ P) : g p.2 = (u (i ⟨p, hp⟩) (j ⟨p, hp⟩)).2 := by
    have hinj : Function.Injective (fun p : P => p.val.2) :=
      fun p q he => Subtype.ext (hy p.property q.property he)
    exact hinj.extend_apply _ _ ⟨p, hp⟩
  refine ⟨f, g, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hf p hp, hf q hq]
    exact h₁ _ _ _ _ (X.symm.strictMono hpq)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hg p hp, hg q hq]
    exact h₂ _ _ _ _ (Y.symm.strictMono hpq)
  · intro p hp
    rw [hf p hp, hg p hp]
    exact hu _ _

private lemma diameter_le {P : Finset (ℝ × ℝ)} {c : ℝ} (hc : 0 < c) (f : ℝ × ℝ → ℝ)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, f p < f q →
      (∀ r ∈ P, ¬ (f p < f r ∧ f r < f q)) → f q - f p ≤ c) :
    ∀ x ∈ f '' (P : Set (ℝ × ℝ)), ∀ y ∈ f '' (P : Set (ℝ × ℝ)), y - x ≤ P.card * c := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  let below (q : ℝ × ℝ) := P.filter fun r => f r < f q
  suffices f q - f p ≤ (below q).card * c from
    this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hc.le)
  induction q using WellFounded.induction (measure (fun q => (below q).card)).wf with
  | h q ih =>
    by_cases h : f p < f q
    · obtain ⟨r, hr, hmax⟩ := (below q).exists_max_image f ⟨p, mem_filter.mpr ⟨hp, h⟩⟩
      obtain ⟨hrP, hrq⟩ := mem_filter.mp hr
      have hd := hgap r hrP q hq hrq (fun t ht hrt =>
        (hmax t (mem_filter.mpr ⟨ht, hrt.2⟩)).not_gt hrt.1)
      have hlt : (below r).card < (below q).card := by
        apply card_lt_card
        refine ⟨fun t ht => ?_, fun hsub => (lt_irrefl _ (mem_filter.mp (hsub hr)).2)⟩
        exact mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans hrq⟩
      have hstep : ((below r).card : ℝ) + 1 ≤ (below q).card := by exact_mod_cast hlt
      linarith only [hd, ih r hlt hrP, mul_le_mul_of_nonneg_right hstep hc.le]
    · exact (sub_nonpos.mpr (le_of_not_gt h)).trans (by positivity)

end PermutationGrid

open PermutationGrid

/-- **Linear bound for permutation-like point patterns.** There is a real constant $C$ such that
for every real $c > 0$ there is a real constant $K$ with the following property. Let
$P \subseteq \mathbb{R}^2$ be a finite set of $k$ points whose $x$-coordinates are pairwise
distinct and whose $y$-coordinates are pairwise distinct, such that any two consecutive
$x$-coordinates of points of $P$ differ by at most $c$, and so do any two consecutive
$y$-coordinates. Then $\operatorname{opx}(n, P) \le K \cdot 2^{Ck} \cdot n$ for every natural
number $n$.

The paper states the bound as $2^{O(k)} n$, with the implied constant depending on $c$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 3.4
(`integers-2024-A1-cor-3-4`). -/
public theorem opx_permutation_pattern_le :
    ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ P : Finset (ℝ × ℝ),
      Set.InjOn Prod.fst (P : Set (ℝ × ℝ)) → Set.InjOn Prod.snd (P : Set (ℝ × ℝ)) →
      (∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → (∀ r ∈ P, ¬ (p.1 < r.1 ∧ r.1 < q.1)) → q.1 - p.1 ≤ c) →
      (∀ p ∈ P, ∀ q ∈ P, p.2 < q.2 → (∀ r ∈ P, ¬ (p.2 < r.2 ∧ r.2 < q.2)) → q.2 - p.2 ≤ c) →
      ∀ n : ℕ, opx n P ≤ K * (2 : ℝ) ^ (C * P.card) * n := by
  refine ⟨12, fun c hc => ⟨(2 + c) ^ 2 * 2 ^ 15, ?_⟩⟩
  intro P hx hy hgapX hgapY n
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using opx_le_sq P 0
  have hdiscrete : patternEx n P ≤ (2 ^ (2 * P.card + 3)) ^ 5 * n := by
    apply csSup_le'
    rintro _ ⟨A, hA, rfl, hfree⟩
    exact card_le_of_no_grid hA fun h => hfree (contains_of_grid hx hy h)
  let L := (2 + c) * 2 ^ P.card
  have hL : 2 ≤ L := le_trans (by linarith : 2 ≤ 2 + c)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hdiam : (P.card : ℝ) * c ≤ L := by
    have hk : (P.card : ℝ) ≤ 2 ^ P.card := by
      exact_mod_cast (Nat.lt_two_pow_self (n := P.card)).le
    unfold L
    rw [mul_comm (2 + c)]
    exact mul_le_mul hk (by linarith) hc.le (by positivity)
  refine (opx_le_iff (by positivity)).mpr fun S hS hSn hfree => ?_
  refine (volume_le_patternEx_mul_sq hL hn
    (fun x hx y hy => (diameter_le hc Prod.fst hgapX x hx y hy).trans hdiam)
    (fun x hx y hy => (diameter_le hc Prod.snd hgapY x hx y hy).trans hdiam)
    hS.measurableSet hSn hfree).trans ?_
  calc
    L ^ 2 * (patternEx n P : ℝ) ≤ L ^ 2 * (((2 : ℝ) ^ (2 * P.card + 3)) ^ 5 * n) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdiscrete) (sq_nonneg _)
    _ = _ := by
      have he : (2 : ℝ) ^ (12 * (P.card : ℝ)) = (2 ^ P.card : ℝ) ^ 12 := by
        rw [mul_comm, Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast _ 12]
        norm_num
      rw [he, pow_add, mul_comm 2 P.card, pow_mul]
      unfold L
      ring

end MetaMathlibExt
