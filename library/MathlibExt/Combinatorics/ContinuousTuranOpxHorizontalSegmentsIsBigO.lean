/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import all MathlibExt.Combinatorics.ContinuousTuranOpxPermutationPatternLe
import Mathlib.MeasureTheory.Measure.Real

/-!
# Separated horizontal segments

Cut each row of squares into chunks: between two successive marks there is a horizontal
copy, while the open span of an unfinished chunk has no such copy. The horizontal-section
bound therefore bounds each chunk's area by a constant.

For the discrete count, contract square blocks. A block containing a horizontal pair is
charged to the ordinary permutation-grid bound. Among the remaining chunks, few in each
strip meet every row: two such chunks supply a pair at any chosen height. All other chunks
miss a row, making their recursive contribution strictly smaller than the block side. A grid
of pairs among the marks lifts to expanding copies of the prescribed segments.

## References

* [J. Geneson, *Continuous Turán Numbers* (Theorem 4.10)][geneson2024continuous]
* [J. T. Geneson and P. M. Tian, *Extremal functions of forbidden multidimensional matrices*
  (§3, block and chunk counts)][genesontian2017extremal]
-/

namespace MetaMathlibExt

open Finset

-- The latest cut at or before column j. At a new cut the closed span from the old cut
-- to the new one has a witness; a nontrivial span still inside one chunk has none.
private noncomputable def cut (good : ℕ → ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | j + 1 => by classical exact if good (cut good j) (j + 1) then j + 1 else cut good j

private lemma cut_le (g : ℕ → ℕ → Prop) (j : ℕ) : cut g j ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cut]; split <;> omega

private lemma cut_mono (g : ℕ → ℕ → Prop) : Monotone (cut g) := by
  apply monotone_nat_of_le_succ
  intro j
  conv_rhs => rw [cut]
  split
  · exact (cut_le g j).trans (Nat.le_succ j)
  · rfl

private lemma cut_fixed (g : ℕ → ℕ → Prop) (j : ℕ) : cut g (cut g j) = cut g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : g (cut g j) (j + 1)
    · have he : cut g (j + 1) = j + 1 := by rw [cut, ite_eq_left h]
      rw [he, he]
    · have he : cut g (j + 1) = cut g j := by rw [cut, ite_eq_right h]
      rw [he, ih]

private lemma good_between_cuts {g : ℕ → ℕ → Prop} {i j : ℕ} (hi : cut g i = i)
    (hj : cut g j = j) (hij : i < j) : ∃ t, i ≤ t ∧ g t j := by
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨cut g j, hi ▸ cut_mono g (show i ≤ j by omega), ?_⟩
    by_contra hn
    rw [cut, ite_eq_right hn] at hj
    have hle := cut_le g j
    omega

private lemma not_good_after_cut {g : ℕ → ℕ → Prop} {j : ℕ} (h : cut g j < j) :
    ¬ g (cut g j) j := by
  cases j with
  | zero => omega
  | succ j =>
    by_cases hg : g (cut g j) (j + 1)
    · simp [cut, hg] at h
    · rwa [cut, ite_eq_right hg]

-- Each grid cell has two distinct columns in a single row. Different column bands and
-- different row bands are strictly ordered; the row within a band may vary from cell to cell.
private def PairedGrid (A : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ l r y : Fin k → Fin k → ℕ,
    (∀ i j, (l i j, y i j) ∈ A ∧ (r i j, y i j) ∈ A ∧ l i j < r i j) ∧
    (∀ i i' j j', i < i' → r i j < l i' j') ∧
    ∀ i i' j j', j < j' → y i j < y i' j'

private def sqGrid (m : ℕ) := range m ×ˢ range m

private def rowPair (A : Finset (ℕ × ℕ)) (B z l r : ℕ) : Prop :=
  ∃ x x' y, (x, y) ∈ A ∧ (x', y) ∈ A ∧ x < x' ∧ l ≤ x / B ∧ x' / B ≤ r ∧ y / B = z

private noncomputable def marks (g : ℕ → ℕ → ℕ → Prop) (m : ℕ) :=
  (sqGrid m).filter fun p => cut (g p.2) p.1 = p.1

private lemma pair_lifts {A : Finset (ℕ × ℕ)} {B m k : ℕ}
    (h : PairedGrid (marks (rowPair A B) m) k) : PairedGrid A k := by
  obtain ⟨l, r, y, hmem, hx, hy⟩ := h
  have hw (i j : Fin k) := good_between_cuts (mem_filter.mp (hmem i j).1).2
    (mem_filter.mp (hmem i j).2.1).2 (hmem i j).2.2
  choose t ht x x' v hleft hright hlt hlo hhi hv using hw
  refine ⟨x, x', v, fun i j => ⟨hleft i j, hright i j, hlt i j⟩, ?_, ?_⟩
  · intro i i' j j' hii
    exact Nat.lt_of_div_lt_div ((hhi i j).trans_lt ((hx i i' j j' hii).trans_le
      ((ht i' j').trans (hlo i' j'))))
  · intro i i' j j' hjj
    exact Nat.lt_of_div_lt_div (by simpa only [hv] using hy i i' j j' hjj : v i j / B < v i' j' / B)

private noncomputable def chunkKey (A : Finset (ℕ × ℕ)) (B : ℕ) (p : ℕ × ℕ) :=
  (cut (rowPair A B (p.2 / B)) (p.1 / B), p.2 / B)

private noncomputable def chunk (A : Finset (ℕ × ℕ)) (B : ℕ) (z : ℕ × ℕ) :=
  A.filter fun p => chunkKey A B p = z

private lemma chunk_coords {A : Finset (ℕ × ℕ)} {B : ℕ} {z p : ℕ × ℕ}
    (hp : p ∈ chunk A B z) : cut (rowPair A B z.2) (p.1 / B) = z.1 ∧ p.2 / B = z.2 := by
  have he := (mem_filter.mp hp).2
  have hy : p.2 / B = z.2 := congrArg Prod.snd he
  exact ⟨hy ▸ (congrArg Prod.fst he : cut (rowPair A B (p.2 / B)) (p.1 / B) = z.1), hy⟩

private def band (B j : ℕ) := Finset.Ico (j * B) (j * B + B)

private lemma mem_band_of_div {B x j : ℕ} (hB : 0 < B) (h : x / B = j) : x ∈ band B j := by
  subst j
  exact mem_Ico.mpr ⟨Nat.div_mul_le_self .., Nat.lt_div_mul_add hB⟩

private lemma card_band (B j : ℕ) : (band B j).card = B := by simp [band]

private def heavy (A : Finset (ℕ × ℕ)) (B : ℕ) (z : ℕ × ℕ) := rowPair A B z.2 z.1 z.1

private lemma heavy_size {A : Finset (ℕ × ℕ)} {B : ℕ} {z : ℕ × ℕ} (hB : 0 < B)
    (hz : heavy A B z) : (chunk A B z).card ≤ B * B := by
  have hsub : chunk A B z ⊆ band B z.1 ×ˢ band B z.2 := by
    intro p hp
    obtain ⟨hc, hy⟩ := chunk_coords hp
    obtain ⟨x, x', y, hl, hr, hx, h1, h2, h3⟩ := hz
    have hle : z.1 ≤ p.1 / B := hc ▸ cut_le _ _
    refine mem_product.mpr ⟨mem_band_of_div hB ?_, mem_band_of_div hB hy⟩
    by_contra hne
    apply not_good_after_cut (hc ▸ lt_of_le_of_ne hle (Ne.symm hne) : cut _ (p.1 / B) < p.1 / B)
    exact ⟨x, x', y, hl, hr, hx, hc.symm ▸ h1, h2.trans hle, h3⟩
  simpa only [card_product, card_band] using card_le_card hsub

private lemma thin_inj {A : Finset (ℕ × ℕ)} {B : ℕ} {z : ℕ × ℕ} (hz : ¬heavy A B z) :
    Set.InjOn Prod.snd (chunk A B z : Set (ℕ × ℕ)) := by
  have hnot {p q : ℕ × ℕ} (hp : p ∈ chunk A B z) (hq : q ∈ chunk A B z)
      (he : p.2 = q.2) (hlt : p.1 < q.1) : False := by
    obtain ⟨hc, hy⟩ := chunk_coords hq
    have hlo : z.1 ≤ p.1 / B := (chunk_coords hp).1 ▸ cut_le _ _
    have hg : rowPair A B z.2 z.1 (q.1 / B) :=
      ⟨p.1, q.1, q.2, he ▸ (mem_filter.mp hp).1, (mem_filter.mp hq).1, hlt, hlo, le_rfl, hy⟩
    rcases (cut_le (rowPair A B z.2) (q.1 / B)).eq_or_lt with h | h
    · exact hz ((hc.symm.trans h).symm ▸ hg : rowPair A B z.2 z.1 z.1)
    · exact not_good_after_cut h (hc.symm ▸ hg)
  intro p hp q hq he
  exact Prod.ext (le_antisymm (le_of_not_gt (hnot hq hp he.symm))
    (le_of_not_gt (hnot hp hq he))) he

open scoped Classical in
private lemma count_heavy {A : Finset (ℕ × ℕ)} {B k : ℕ} (m : ℕ) (h : ¬PairedGrid A k) :
    ((sqGrid m).filter (heavy A B)).card ≤ (2 ^ (2 * k + 3)) ^ 5 * m := by
  classical
  apply PermutationGrid.card_le_of_no_grid (filter_subset ..)
  rintro ⟨u, hu, hx, hy⟩
  choose l r y hl hr hlt hlo hhi hrow using fun i j => (mem_filter.mp (hu i j)).2
  apply h
  refine ⟨l, r, y, fun i j => ⟨hl i j, hr i j, hlt i j⟩, ?_, ?_⟩
  · intro i i' j j' hii
    exact Nat.lt_of_div_lt_div ((hhi i j).trans_lt ((hx i i' j j' hii).trans_le (hlo i' j')))
  · intro i i' j j' hjj
    exact Nat.lt_of_div_lt_div (c := B) (by rw [hrow, hrow]; exact hy i i' j j' hjj)

private def tall (A : Finset (ℕ × ℕ)) (B : ℕ) (z : ℕ × ℕ) : Prop :=
  band B z.2 ⊆ (chunk A B z).image Prod.snd

private lemma small_size {A : Finset (ℕ × ℕ)} {B : ℕ} {z : ℕ × ℕ} (hB : 0 < B)
    (hh : ¬heavy A B z) (ht : ¬tall A B z) : (chunk A B z).card ≤ B - 1 := by
  have hs : (chunk A B z).image Prod.snd ⊂ band B z.2 :=
    ⟨by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact mem_band_of_div hB (chunk_coords hp).2, ht⟩
  have hcard := card_lt_card hs
  rw [card_image_of_injOn (thin_inj hh), card_band] at hcard
  omega

private lemma thin_size {A : Finset (ℕ × ℕ)} {B : ℕ} {z : ℕ × ℕ} (hB : 0 < B)
    (hh : ¬heavy A B z) : (chunk A B z).card ≤ B := by
  apply le_trans _ (card_band B z.2).le
  exact card_le_card_of_injOn Prod.snd (fun p hp => mem_band_of_div hB (chunk_coords hp).2)
    (thin_inj hh)

open scoped Classical in
private lemma count_tall_row {A : Finset (ℕ × ℕ)} {B k : ℕ} (hk : k ≤ B) (h : ¬PairedGrid A k)
    (m v : ℕ) : ((range m).filter (fun x => tall A B (x, v))).card ≤ 2 * k := by
  classical
  let T := (range m).filter fun x => tall A B (x, v)
  by_contra! hlarge
  let e := T.orderEmbOfCardLe (k := 2 * k) hlarge.le
  let row (j : Fin k) := v * B + j.val
  have hy (j : Fin k) : row j ∈ band B v := mem_Ico.mpr ⟨by dsimp [row]; omega,
    by dsimp [row]; omega⟩
  have hw (i : Fin (2 * k)) (j : Fin k) := mem_image.mp
    ((mem_filter.mp (T.orderEmbOfCardLe_mem hlarge.le i)).2 (hy j))
  choose p hp he using hw
  have hmark (i : Fin (2 * k)) (j : Fin k) : cut (rowPair A B v) ((p i j).1 / B) = e i :=
    (chunk_coords (hp i j)).1
  have horder {i i' : Fin (2 * k)} (j j' : Fin k) (hi : i < i') : (p i j).1 < (p i' j').1 := by
    apply Nat.lt_of_div_lt_div (c := B)
    apply (cut_mono (rowPair A B v)).reflect_lt
    rw [hmark, hmark]
    exact e.strictMono hi
  let left (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by omega⟩
  let right (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by omega⟩
  have hmem (i : Fin (2 * k)) (j : Fin k) : ((p i j).1, row j) ∈ A := by
    rw [← he i j]
    exact (mem_filter.mp (hp i j)).1
  apply h
  refine ⟨fun i j => (p (left i) j).1, fun i j => (p (right i) j).1, fun _ j => row j,
    fun i j => ⟨hmem _ _, hmem _ _, horder j j (Nat.lt_succ_self _)⟩, ?_, ?_⟩
  · intro i i' j j' hi
    apply horder
    change 2 * i.val + 1 < 2 * i'.val
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by omega)
  · intro i i' j j' hj
    exact Nat.add_lt_add_left hj _

private lemma count_step {A : Finset (ℕ × ℕ)} {B k m : ℕ} (hB : 0 < B) (hk : k ≤ B)
    (hA : A ⊆ sqGrid (m * B)) (h : ¬PairedGrid A k) :
    A.card ≤ (marks (rowPair A B) m).card * (B - 1) +
      ((2 ^ (2 * k + 3)) ^ 5 * (B * B) + 2 * k * B) * m := by
  classical
  let Q := marks (rowPair A B) m
  have hsub : Q ⊆ sqGrid m := filter_subset ..
  have hm (p : ℕ × ℕ) (hp : p ∈ A) : chunkKey A B p ∈ Q := by
    obtain ⟨hx, hy⟩ := mem_product.mp (hA hp)
    have hdiv {x : ℕ} (hx : x ∈ range (m * B)) : x / B < m :=
      (Nat.div_lt_iff_lt_mul hB).mpr (mem_range.mp hx)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((cut_le ..).trans_lt (hdiv hx)),
      mem_range.mpr (hdiv hy)⟩, cut_fixed ..⟩
  have hh := (card_le_card (filter_subset_filter (heavy A B) hsub)).trans (count_heavy m h)
  have ht : (Q.filter (tall A B)).card ≤ 2 * k * m := by
    apply le_trans _ (by rw [card_range] : 2 * k * (range m).card ≤ 2 * k * m)
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
      (fun p hp => (mem_product.mp (hsub (mem_filter.mp hp).1)).2)
    intro v hvm
    apply le_trans _ (count_tall_row hk h m v)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hp, htp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (hsub hp)).1, he ▸ htp⟩
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hsize (z : ℕ × ℕ) : (chunk A B z).card ≤ B - 1 +
      (if heavy A B z then B * B else 0) + (if tall A B z then B else 0) := by
    by_cases hv : heavy A B z
    · simpa [hv] using (heavy_size hB hv).trans
        (by omega : B * B ≤ B - 1 + B * B + (if tall A B z then B else 0))
    · by_cases htall : tall A B z
      · simpa [hv, htall] using (thin_size hB hv).trans (by omega : B ≤ B - 1 + B)
      · simpa [hv, htall] using small_size hB hv htall
  calc
    A.card = ∑ z ∈ Q, (chunk A B z).card := card_eq_sum_card_fiberwise hm
    _ ≤ _ := sum_le_sum fun z _ => hsize z
    _ = Q.card * (B - 1) + (Q.filter (heavy A B)).card * (B * B) +
        (Q.filter (tall A B)).card * B := by simp [sum_add_distrib, sum_ite]
    _ ≤ _ := by
      have hh' := Nat.mul_le_mul_right (B * B) hh
      have ht' := Nat.mul_le_mul_right B ht
      calc
        _ ≤ Q.card * (B - 1) + ((2 ^ (2 * k + 3)) ^ 5 * m) * (B * B) + (2 * k * m) * B := by omega
        _ = _ := by ring

private lemma paired_bound (k : ℕ) : ∃ D : ℕ, ∀ m (A : Finset (ℕ × ℕ)),
    A ⊆ sqGrid m → ¬PairedGrid A k → A.card ≤ D * m := by
  let B := k + 2
  let H := (2 ^ (2 * k + 3)) ^ 5 * (B * B) + 2 * k * B
  have hB : 1 < B := by dsimp [B]; omega
  have hk : k ≤ B := by dsimp [B]; omega
  have hpow (s : ℕ) (A : Finset (ℕ × ℕ)) (ha : A ⊆ sqGrid (B ^ s)) (h : ¬PairedGrid A k) :
      A.card ≤ (H + 1) * B ^ s := by
    induction s generalizing A with
    | zero =>
      exact (card_le_card ha).trans (by simp [sqGrid])
    | succ s ih =>
      rw [pow_succ] at ha ⊢
      have hstep := count_step (by omega : 0 < B) hk ha h
      have hrec := ih (marks (rowPair A B) _) (filter_subset ..) (fun hw => h (pair_lifts hw))
      have he : B - 1 + 1 = B := by omega
      calc
        A.card ≤ ((H + 1) * B ^ s) * (B - 1) + H * B ^ s :=
          hstep.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hrec) _)
        _ ≤ ((H + 1) * B ^ s) * (B - 1 + 1) := by
          rw [mul_add, mul_one]
          gcongr
          omega
        _ = _ := by rw [he]; ring
  refine ⟨(H + 1) * B, fun m A ha h => ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [sqGrid] using card_le_card ha
  have hfit := (Nat.lt_pow_succ_log_self hB m).le
  have hsub := range_subset_range.mpr hfit
  have hcount := hpow _ A (ha.trans (product_subset_product hsub hsub)) h
  rw [pow_succ] at hcount
  calc
    A.card ≤ _ := hcount
    _ ≤ (H + 1) * (m * B) := by gcongr; exact Nat.pow_log_le_self _ hm.ne'
    _ = _ := by ring

-- Leave two unused bands between successive ranks, to absorb the overlap of open windows.
private noncomputable def spaced {k : ℕ} (f : Fin k → ℝ) (i : Fin k) : Fin (3 * k + 1) :=
  ⟨3 * (univ.filter (fun j => f j < f i)).card, by
    have hle := card_filter_le (univ : Finset (Fin k)) (fun j => f j < f i)
    simp only [card_univ, Fintype.card_fin] at hle
    omega⟩

private lemma spaced_gap {k : ℕ} {f : Fin k → ℝ} {i j : Fin k} (h : f i < f j) :
    (spaced f i).val + 3 ≤ (spaced f j).val := by
  have hsub : univ.filter (fun t => f t < f i) ⊂ univ.filter (fun t => f t < f j) := by
    refine ⟨fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans h⟩, fun hs => ?_⟩
    exact (lt_irrefl (f i)) (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, h⟩))).2
  have hcard := card_lt_card hsub
  change 3 * _ + 3 ≤ 3 * _
  omega

private lemma band_gap {N : ℕ} {l r : Fin N → Fin N → ℕ}
    (hle : ∀ i j, l i j ≤ r i j) (hord : ∀ i i' j j', i < i' → r i j < l i' j')
    {i i' : Fin N} (j j' : Fin N) (hi : i.val + 3 ≤ i'.val) : r i j + 3 ≤ l i' j' := by
  let s : Fin N := ⟨i.val + 1, by omega⟩
  let t : Fin N := ⟨i.val + 2, by omega⟩
  have hs := hord i s j j (Nat.lt_succ_self _)
  have ht := hord s t j j (Nat.lt_succ_self _)
  have hu := hord t i' j j' (show i.val + 2 < i'.val by omega)
  have hsle := hle s j
  have htle := hle t j
  omega

open Set MeasureTheory

private def win (D : ℝ) (l r : ℕ) := Set.Ioo (((l : ℝ) - 1) * D) (((r : ℝ) + 1) * D)

private lemma win_gap {D x x' : ℝ} {l r l' r' : ℕ} (hD : 0 ≤ D) (h : r + 3 ≤ l')
    (hx : x ∈ win D l r) (hx' : x' ∈ win D l' r') : D ≤ x' - x := by
  have hnat : (r : ℝ) + 3 ≤ l' := by exact_mod_cast h
  linarith only [hx.2, hx'.1, mul_le_mul_of_nonneg_right hnat hD]

private def rich (S : Set (ℝ × ℝ)) (D : ℝ) (z l r : ℕ) :=
  PointSetContainsPattern (S ∩ win D l r ×ˢ win D z z) (Set.Icc 0 D ×ˢ {0})

private lemma rich_between {S : Set (ℝ × ℝ)} {D : ℝ} (hD : 0 ≤ D) {z i j : ℕ}
    (hi : cut (rich S D z) i = i) (hj : cut (rich S D z) j = j) (hij : i < j) :
    rich S D z i j := by
  obtain ⟨t, ht, f, g, hf, hg, hm⟩ := good_between_cuts hi hj hij
  refine ⟨f, g, hf, hg, fun p hp => ?_⟩
  obtain ⟨hs, ⟨hl, hr⟩, hrow⟩ := hm p hp
  have ht' : (i : ℝ) ≤ t := by exact_mod_cast ht
  exact ⟨hs, ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_right ht' 1) hD).trans_lt hl, hr⟩, hrow⟩

private lemma assemble {k : ℕ} {a b y : Fin k → ℝ} {S : Set (ℝ × ℝ)} {D : ℝ}
    (hab : ∀ i, a i ≤ b i) (hdis : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i))
      (Set.Icc (a j) (b j))) (hy : Function.Injective y) (hD : 0 ≤ D)
    (hwidth : ∀ i j, b i - a j ≤ D) (hheight : ∀ i j, y i - y j ≤ D)
    {m : ℕ} (h : PairedGrid (marks (rich S D) m) (3 * k + 1)) :
    PointSetContainsPattern S (⋃ i, Set.Icc (a i) (b i) ×ˢ {y i}) := by
  classical
  obtain ⟨l, r, v, hm, hx, hv⟩ := h
  let X := spaced a
  let Y := spaced y
  have hw (i : Fin k) := rich_between hD (mem_filter.mp (hm (X i) (Y i)).1).2
    (mem_filter.mp (hm (X i) (Y i)).2.1).2 (hm (X i) (Y i)).2.2
  choose f g hf _hg hfg using hw
  let I (i : Fin k) := Set.Icc (a i) (b i)
  have hcoord {i : Fin k} {x : ℝ} (ht : x ∈ I i) : (x - a i, (0 : ℝ)) ∈ Set.Icc 0 D ×ˢ {0} :=
    ⟨⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 _).trans (hwidth i i)⟩, rfl⟩
  let F (x : ℝ) := if h : ∃ i, x ∈ I i then f h.choose (x - a h.choose) else 0
  let G := Function.extend y (fun i => g i 0) (fun _ => 0)
  have hF {i : Fin k} {x : ℝ} (ht : x ∈ I i) : F x = f i (x - a i) := by
    have hex : ∃ j, x ∈ I j := ⟨i, ht⟩
    have he : hex.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hdis _ _ hn) hex.choose_spec ht
    simp [F, hex, he]
  have hG (i : Fin k) : G (y i) = g i 0 := hy.extend_apply ..
  have hloc {i : Fin k} {x : ℝ} (ht : x ∈ I i) := hfg i _ (hcoord ht)
  refine ⟨F, G, ?_, ?_, ?_⟩
  · intro p hp q hq hlt
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    rw [hF hi.1, hF hj.1]
    by_cases he : i = j
    · subst j
      have hgap := hf i _ (hcoord hi.1) _ (hcoord hj.1) (sub_lt_sub_right hlt _)
      simpa only [sub_sub_sub_cancel_right] using hgap
    · have ha : a j < a i := by
        by_contra! hn
        exact Set.disjoint_left.mp (hdis i j he) (show a j ∈ I i from
          ⟨hn, hj.1.1.trans (hlt.le.trans hi.1.2)⟩) (Set.left_mem_Icc.mpr (hab j))
      have hgap := band_gap (fun s t => (hm s t).2.2.le) hx (Y j) (Y i) (spaced_gap ha)
      exact ((sub_le_sub hi.1.2 hj.1.1).trans (hwidth i j)).trans
        (win_gap hD hgap (hloc hj.1).2.1 (hloc hi.1).2.1)
  · intro p hp q hq hlt
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    have hp' : p.2 = y i := hi.2
    have hq' : q.2 = y j := hj.2
    rw [hp', hq'] at hlt ⊢
    rw [hG, hG]
    have hgap := band_gap (l := fun s t => v t s) (r := fun s t => v t s)
      (fun _ _ => le_rfl) (fun s s' t t' => hv t t' s s') (X j) (X i) (spaced_gap hlt)
    exact (hheight i j).trans (win_gap hD hgap (hloc hj.1).2.2 (hloc hi.1).2.2)
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [hF hi.1, show p.2 = y i from hi.2, hG]
    exact (hloc hi.1).1

private lemma win_volume (D : ℝ) (j : ℕ) : volume (win D j j) = ENNReal.ofReal (2 * D) := by
  rw [win, Real.volume_Ioo]
  congr 1
  ring

private lemma piece_bound {S : Set (ℝ × ℝ)} {n D : ℝ} (hD : 0 < D) (hS : IsOpen S)
    (hSn : S ⊆ Set.Icc 0 n ×ˢ Set.Icc 0 n) {i j v : ℕ}
    (h : i = j ∨ ¬rich S D v i j) :
    volume.real (S ∩ win D i j ×ˢ win D v v) ≤ (2 * D) ^ 2 := by
  let T := S ∩ win D i j ×ˢ win D v v
  have hvol : volume T ≤ ENNReal.ofReal (2 * D) * ENNReal.ofReal (2 * D) := by
    rcases h with rfl | hfree
    · calc
        volume T ≤ volume (win D i i ×ˢ win D v v) := measure_mono Set.inter_subset_right
        _ = _ := by rw [Measure.volume_eq_prod, Measure.prod_prod, win_volume, win_volume]
    · have hopen : IsOpen T := hS.inter (isOpen_Ioo.prod isOpen_Ioo)
      have hnot : ¬PointSetContainsPattern T (Set.Icc 0 (0 + D) ×ˢ {0}) := by
        simpa only [rich, T, zero_add] using hfree
      have hsec (y : ℝ) : volume ((fun x : ℝ => (x, y)) ⁻¹' T) ≤
          (win D v v).indicator (fun _ => ENNReal.ofReal (2 * D)) y := by
        by_cases hy : y ∈ win D v v
        · rw [Set.indicator_of_mem hy]
          exact (volume_section_le_of_segment_free hD.le hopen (Set.inter_subset_left.trans hSn)
            hnot y).trans (ENNReal.ofReal_le_ofReal (by linarith))
        · have he : (fun x : ℝ => (x, y)) ⁻¹' T = ∅ :=
            Set.eq_empty_of_forall_notMem fun x hx => hy hx.2.2
          simp [he, hy]
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hopen.measurableSet]
      exact (lintegral_mono hsec).trans_eq (by
        rw [lintegral_indicator_const (s := win D v v) measurableSet_Ioo, win_volume])
  rw [← ENNReal.ofReal_mul (by positivity)] at hvol
  simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * D * (2 * D)),
    sq] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol

private lemma area_le_marks {S : Set (ℝ × ℝ)} {n D : ℝ} (hD : 1 ≤ D) (hn : 0 ≤ n)
    (hS : IsOpen S) (hSn : S ⊆ Set.Icc 0 n ×ˢ Set.Icc 0 n) :
    volume.real S ≤ (marks (rich S D) (⌈n⌉₊ + 1)).card * (2 * D) ^ 2 := by
  classical
  let m := ⌈n⌉₊ + 1
  let g := rich S D
  let Q := marks g m
  let stop (z : ℕ × ℕ) := ((range m).filter fun t => cut (g z.2) t = z.1).sup id
  let box (z : ℕ × ℕ) := S ∩ win D z.1 (stop z) ×ˢ win D z.2 z.2
  have hpos : 0 < D := by linarith
  have hbox (z) (hz : z ∈ Q) : volume.real (box z) ≤ (2 * D) ^ 2 := by
    obtain ⟨hzsq, hfix⟩ := mem_filter.mp hz
    have hne : ((range m).filter fun t => cut (g z.2) t = z.1).Nonempty :=
      ⟨z.1, mem_filter.mpr ⟨(mem_product.mp hzsq).1, hfix⟩⟩
    obtain ⟨t, ht, he⟩ := exists_mem_eq_sup _ hne id
    change stop z = t at he
    apply piece_bound hpos hS hSn
    rw [he]
    have hc := (mem_filter.mp ht).2
    rcases (cut_le (g z.2) t).eq_or_lt with h | h
    · exact Or.inl (hc.symm.trans h)
    · exact Or.inr (hc ▸ not_good_after_cut h)
  have hindex {x : ℝ} (hx : x ∈ Set.Icc 0 n) :
      ⌊x / D⌋₊ ∈ range m ∧ x ∈ win D ⌊x / D⌋₊ ⌊x / D⌋₊ := by
    have hnD : x ≤ n * D := hx.2.trans (le_mul_of_one_le_right hn hD)
    have hle := (Nat.floor_le (div_nonneg hx.1 hpos.le))
    have hupper := Nat.lt_floor_add_one (x / D)
    have hm : ⌊x / D⌋₊ ≤ ⌈n⌉₊ := (Nat.floor_le_floor
      ((div_le_iff₀ hpos).mpr hnD)).trans (Nat.floor_le_ceil n)
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le hm),
      ⟨by linarith only [(le_div_iff₀ hpos).mp hle, hpos], (div_lt_iff₀ hpos).mp hupper⟩⟩
  have hcover : S ⊆ ⋃ z ∈ Q, box z := by
    intro p hp
    obtain ⟨hi, hl, hr⟩ := hindex (hSn hp).1
    obtain ⟨hj, hy⟩ := hindex (hSn hp).2
    let i := ⌊p.1 / D⌋₊
    let j := ⌊p.2 / D⌋₊
    let z := (cut (g j) i, j)
    have hz : z ∈ Q := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr ((cut_le ..).trans_lt (mem_range.mp hi)), hj⟩, cut_fixed ..⟩
    have hlo : (z.1 : ℝ) ≤ i := by exact_mod_cast cut_le (g j) i
    have hhi : (i : ℝ) ≤ stop z := by
      exact_mod_cast (le_sup (f := id) (mem_filter.mpr ⟨hi, rfl⟩) : i ≤ stop z)
    exact Set.mem_iUnion₂.mpr ⟨z, hz, hp, ⟨(mul_le_mul_of_nonneg_right
      (sub_le_sub_right hlo 1) hpos.le).trans_lt hl, hr.trans_le
        (mul_le_mul_of_nonneg_right (add_le_add hhi (le_refl 1)) hpos.le)⟩, hy⟩
  have hfin : volume (⋃ z ∈ Q, box z) ≠ ⊤ := measure_ne_top_of_subset
    ((Set.iUnion₂_subset fun _ _ => Set.inter_subset_left).trans hSn)
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  exact (measureReal_mono hcover hfin).trans ((measureReal_biUnion_finset_le Q box).trans
    ((sum_le_card_nsmul Q _ _ hbox).trans_eq (by simp [nsmul_eq_mul, Q, g, m])))

/-- **Linear bound for separated horizontal segments.** Let $k$ be a natural number and let
$a_i \le b_i$ and $y_i$ be real numbers for $i = 1, \dots, k$, such that the intervals
$[a_i, b_i]$ are pairwise disjoint and the heights $y_i$ are pairwise distinct, and let
$P = \bigcup_{i=1}^k [a_i, b_i] \times \{y_i\}$. Then the continuous Turán number satisfies
$\operatorname{opx}(n, P) = O(n)$ as the real number $n$ tends to infinity.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.10
(`integers-2024-A1-thm-4-10`). -/
public theorem opx_horizontal_segments_isBigO {k : ℕ} (a b y : Fin k → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hx : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (hy : Function.Injective y) :
    (fun n : ℝ => opx n (⋃ i, Set.Icc (a i) (b i) ×ˢ {y i})) =O[Filter.atTop] (fun n : ℝ => n) := by
  let R := ∑ i, (|a i| + |b i| + |y i|)
  let D := 1 + 2 * R
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => by positivity
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hbound (i : Fin k) : |a i| + |b i| + |y i| ≤ R :=
    single_le_sum (f := fun j => |a j| + |b j| + |y j|) (fun _ _ => by positivity) (mem_univ i)
  have hwidth (i j) : b i - a j ≤ D := by
    dsimp [D]
    linarith only [hbound i, hbound j, le_abs_self (b i), neg_le_abs (a j),
      abs_nonneg (a i), abs_nonneg (y i), abs_nonneg (b j), abs_nonneg (y j)]
  have hheight (i j) : y i - y j ≤ D := by
    dsimp [D]
    linarith only [hbound i, hbound j, le_abs_self (y i), neg_le_abs (y j),
      abs_nonneg (a i), abs_nonneg (a j), abs_nonneg (b i), abs_nonneg (b j)]
  obtain ⟨K, hK⟩ := paired_bound (3 * k + 1)
  refine Asymptotics.IsBigO.of_bound (3 * K * (2 * D) ^ 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with n hn
  rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (by linarith)]
  apply (opx_le_iff (by positivity)).2
  intro S hS hSn hfree
  let M := marks (rich S D) (⌈n⌉₊ + 1)
  have hcount := hK _ M (filter_subset ..) fun h =>
    hfree (assemble hab hx hy (by linarith : 0 ≤ D) hwidth hheight h)
  have hcard : (M.card : ℝ) ≤ K * ((⌈n⌉₊ : ℝ) + 1) := by exact_mod_cast hcount
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ n)
  calc
    volume.real S ≤ M.card * (2 * D) ^ 2 := area_le_marks hD (by linarith) hS hSn
    _ ≤ (K * (3 * n)) * (2 * D) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hcard.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg K))
    _ = _ := by ring

end MetaMathlibExt
