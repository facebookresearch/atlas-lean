/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellStock

/-!
# Shortening a block of stock

For a stock with positive ranks and multiplicities at most two, trim a positive block suffix
whose preceding rank has multiplicity at most one. A reservation below it keeps its draw. The
old whole-block draw can be followed at the end of the surviving prefix. In both cases the two
residual stocks again differ by at most one suffix removal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open Multiset

def Auxiliary (K : Stock) (l : Bool) (b : ℕ) : Prop :=
  Whole K l b ∨ drawStart K l b = b

def Trim (K : Stock) (m : Bool) (x r : ℕ) : Prop :=
  x < r ∧ (m, r) ∉ K ∧ (∀ z, x ≤ z → z < r → (m, z) ∈ K) ∧ K.count (m, x - 1) ≤ 1

def Thin (K : Stock) : Prop := (∀ z, K.count z ≤ 2) ∧ ∀ z ∈ K, 0 < z.2

def Separate (K : Stock) (l : Bool) (b : ℕ) (m : Bool) (d : ℕ) : Prop :=
  l ≠ m ∨ b ≤ drawStart K m d ∨ d ≤ drawStart K l b

variable {K H : Stock} {l m : Bool} {b u v x y r c e : ℕ}

theorem Thin.mono (h : Thin K) (le : H ≤ K) : Thin H :=
  ⟨fun z => (count_le_of_le z le).trans (h.1 z), fun z hz => h.2 z (mem_of_le le hz)⟩

theorem Trim.valid (h : Trim K m x r) (hk : Thin K) (hv : Valid c e K) :
    Valid c e (K - band m x r) :=
  valid_trim hk.1 h.1 h.2.1 h.2.2.1 h.2.2.2 hv

theorem draw_mem (h : drawStart K l b ≤ x) (hx : x < b) : (l, x) ∈ K :=
  mem_of_le (band_drawStart_le K l b) (mem_band.2 ⟨rfl, h, hx⟩)

theorem draw_le_of_mem (h : ∀ z, x ≤ z → z < b → (l, z) ∈ K) : drawStart K l b ≤ x := by
  by_contra! hn
  have := drawStart_le K l b
  exact drawStart_not_mem (K := K) (l := l) (b := b) (by omega) (h _ (by omega) (by omega))

theorem draw_anti (h : H ≤ K) : drawStart K l b ≤ drawStart H l b :=
  draw_le_of_mem fun _ h₁ h₂ => mem_of_le h (draw_mem h₁ h₂)

private theorem draw_eq_of_span (hx : x ≤ b) (h : ∀ z, x ≤ z → z < b → (l, z) ∈ K) :
    drawStart K l b = drawStart K l x := by
  apply le_antisymm
  · apply draw_le_of_mem
    intro z hz hz'
    by_cases he : z < x
    · exact draw_mem hz he
    · exact h _ (by omega) hz'
  · exact draw_le_of_mem fun _ hz hz' => draw_mem hz (lt_of_lt_of_le hz' hx)

theorem draw_agree (h : drawStart K l b ≤ x) (hx : x ≤ b) :
    drawStart K l x = drawStart K l b :=
  (draw_eq_of_span hx fun _ hz hz' => draw_mem (h.trans hz) hz').symm

theorem draw_block_end (K : Stock) (l : Bool) (b : ℕ) :
    ∃ r, b ≤ r ∧ Whole K l r ∧ drawStart K l r = drawStart K l b := by
  have h : ∃ r, b ≤ r ∧ (l, r) ∉ K := by
    by_contra! hf
    have le : band l b (b + K.card + 1) ≤ K := by
      rw [Multiset.le_iff_subset (nodup_band ..)]
      rintro ⟨m, z⟩ hz
      obtain ⟨rfl, hu, -⟩ := mem_band.1 hz
      exact hf z hu
    have := card_le_card le
    rw [card_band] at this
    omega
  obtain ⟨h₁, h₂⟩ := Nat.find_spec h
  refine ⟨_, h₁, h₂, draw_eq_of_span h₁ ?_⟩
  exact fun z hz hz' => by_contra fun hn => Nat.find_min h hz' ⟨hz, hn⟩

theorem activate_empty (h : drawStart K l b = b) : activate K l b = K := by
  simp [activate, h, band]

theorem mem_after_sub {z : Point} (h : z ∈ K) (he : z ∉ H) : z ∈ K - H := by
  rw [mem_sub, count_eq_zero.2 he]
  exact count_pos.2 h

theorem draw_outside (h : l ≠ m ∨ b ≤ x ∨ r ≤ drawStart K l b) :
    drawStart (K - band m x r) l b = drawStart K l b := by
  refine le_antisymm (draw_le_of_mem ?_) (draw_anti (Multiset.sub_le_self ..))
  intro z hz hz'
  refine mem_after_sub (draw_mem hz hz') fun hn => ?_
  obtain ⟨he, lo, hi⟩ := mem_band.1 hn
  rcases h with h | h | h
  · exact h he
  · omega
  · omega

theorem Trim.outside (ht : Trim K m x r) (h : l ≠ m ∨ b ≤ x ∨ r ≤ drawStart K l b) :
    Trim (activate K l b) m x r ∧
      activate (K - band m x r) l b = activate K l b - band m x r := by
  obtain ⟨hr, hn, hp, hc⟩ := ht
  refine ⟨⟨hr, fun hm => hn (mem_of_le (activate_le ..) hm), ?_,
    (count_le_of_le _ (activate_le ..)).trans hc⟩, ?_⟩
  · intro z hz hz'
    refine mem_after_sub (hp z hz hz') fun hm => ?_
    obtain ⟨he, hlo, hhi⟩ := mem_band.1 hm
    rcases h with h | h | h
    · exact h he.symm
    · omega
    · omega
  · rw [activate, draw_outside h, activate, tsub_tsub, tsub_tsub, add_comm]

theorem band_split (hu : u ≤ x) (hv : x ≤ v) (l : Bool) :
    band l u v = band l u x + band l x v := by
  unfold band
  rw [Multiset.coe_add, ← List.map_append]
  have hr := List.range'_append (s := u) (m := x - u) (n := v - x) (step := 1)
  rw [Nat.one_mul, show u + (x - u) = x by omega, show x - u + (v - x) = v - u by omega] at hr
  rw [hr]

theorem Trim.whole (ht : Trim K m x r) :
    ∃ y, x ≤ y ∧ y ≤ r ∧ Whole (K - band m x r) m y ∧
      drawStart (K - band m x r) m y = drawStart K m r ∧
      activate (K - band m x r) m y = activate K m r - band m x y ∧
      (x < y → Trim (activate K m r) m x y) := by
  let H := K - band m x r
  obtain ⟨y, hxy, hy, hstart⟩ := draw_block_end H m x
  have hr := ht.1.le
  have hx : drawStart K m r ≤ x := draw_le_of_mem ht.2.2.1
  have hstart' : drawStart H m y = drawStart K m r := by
    rw [hstart, draw_outside (.inr (.inl le_rfl)), draw_agree hx hr]
  have he : activate K m r = H - band m (drawStart K m r) x := by
    unfold activate H
    rw [band_split hx hr, tsub_tsub, add_comm]
  have hle : activate K m r ≤ H := he ▸ Multiset.sub_le_self _ _
  have hyr : y ≤ r := by
    by_contra! hn
    have hm := draw_mem (hstart'.le.trans (hx.trans hr)) hn
    exact ht.2.1 (mem_of_le (Multiset.sub_le_self ..) hm)
  refine ⟨y, hxy, hyr, hy, hstart', ?_, ?_⟩
  · change activate H m y = _
    rw [he, activate, hstart', band_split hx hxy]
    exact (tsub_tsub ..).symm
  · refine fun hlt => ⟨hlt, fun hm => hy (mem_of_le hle hm), ?_,
      (count_le_of_le _ (activate_le ..)).trans ht.2.2.2⟩
    intro z hz hz'
    rw [he]
    exact mem_after_sub (draw_mem (hstart'.le.trans (hx.trans hz)) hz')
      fun hm => (not_lt_of_ge hz) (mem_band.1 hm).2.2

theorem Trim.follow_whole (ht : Trim K m x r) (hw : Whole K l b) :
    ∃ d, d ≤ b ∧ Whole (K - band m x r) l d ∧
      drawStart (K - band m x r) l d = drawStart K l b ∧
      (activate (K - band m x r) l d = activate K l b ∨
       ∃ y, y ≤ r ∧ Trim (activate K l b) m x y ∧
         activate (K - band m x r) l d = activate K l b - band m x y) := by
  by_cases ho : l ≠ m ∨ b ≤ x ∨ r ≤ drawStart K l b
  · obtain ⟨ht', he⟩ := ht.outside ho
    exact ⟨b, le_rfl, fun hm => hw (mem_of_le (Multiset.sub_le_self ..) hm),
      draw_outside ho, .inr ⟨r, le_rfl, ht', he⟩⟩
  push Not at ho
  obtain ⟨rfl, hb, hs⟩ := ho
  have hbr : b = r := by
    rcases lt_trichotomy b r with h | h | h
    · exact absurd (ht.2.2.1 b hb.le h) hw
    · exact h
    · exact absurd (draw_mem hs.le h) ht.2.1
  subst b
  obtain ⟨d, hd, hle, hu, eq, hact, htr⟩ := ht.whole
  refine ⟨d, hle, hu, eq, ?_⟩
  rcases hd.eq_or_lt with rfl | h
  · exact .inl (by simpa [band] using hact)
  · exact .inr ⟨d, hle, htr h, hact⟩

theorem Trim.follow (ht : Trim K m x r) (ha : Auxiliary K l b) :
    ∃ d, Auxiliary (K - band m x r) l d ∧
      drawStart (K - band m x r) l d = drawStart K l b ∧
      (activate (K - band m x r) l d = activate K l b ∨
       ∃ y, Trim (activate K l b) m x y ∧
         activate (K - band m x r) l d = activate K l b - band m x y) := by
  rcases ha with hw | he
  · obtain ⟨d, -, h₁, h₂, h₃⟩ := ht.follow_whole hw
    refine ⟨d, .inl h₁, h₂, ?_⟩
    rcases h₃ with h | ⟨y, -, t, h⟩
    · exact .inl h
    · exact .inr ⟨y, t, h⟩
  · have hd : drawStart (K - band m x r) l b = b :=
      le_antisymm (drawStart_le ..) (he.ge.trans (draw_anti (Multiset.sub_le_self ..)))
    refine ⟨b, .inr hd, hd.trans he.symm, .inr ⟨r, ?_, ?_⟩⟩
    · rwa [activate_empty he]
    · rw [activate_empty he, activate_empty hd]

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
