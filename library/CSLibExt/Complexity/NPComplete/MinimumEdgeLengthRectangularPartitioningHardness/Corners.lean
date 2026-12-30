/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Bonds

/-!
# Repairing diagonal contacts

Dilate every coarse cell by a common factor. In a two-by-two window with only opposite
corners present, fill the missing western pixel. A new pixel always has a solid neighbor
to its right. Neither a repaired window nor any adjacent window can be a diagonal contact.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation

open Core

@[expose] public section

/-- The coarse cell containing a pixel when each block has side `L`. -/
def coarse (L : ℕ) (p : Cell) : Cell := (p.1 / L, p.2 / L)

/-- A solid pixel lies in a block of the coarse figure. -/
def Solid (P : Finset Cell) (L : ℕ) (p : Cell) : Prop := coarse L p ∈ P

/-- A pixel is solid or is a missing western pixel of a diagonal contact of solid pixels. -/
def Pixel (P : Finset Cell) (L : ℕ) (p : Cell) : Prop :=
  Solid P L p ∨ Solid P L (p.1 + 1, p.2) ∧
    ((Solid P L (p.1, p.2 + 1) ∧ ¬Solid P L (p.1 + 1, p.2 + 1)) ∨
     (Solid P L (p.1, p.2 - 1) ∧ ¬Solid P L (p.1 + 1, p.2 - 1)))

/-- The pixels added to the solid blocks when the fine figure is `Q`. -/
def extra (P Q : Finset Cell) (L : ℕ) : Finset Cell := Q.filter (fun p => coarse L p ∉ P)

/-- The size of each block in terms of the number of coarse cells. -/
def scale (N : ℕ) : ℕ := 32 * N + 8

/-- Exact membership specification for an enumeration of the corrected figure. -/
def Enumerates (P : Finset Cell) (L : ℕ) (Q : List Cell) : Prop := ∀ p, p ∈ Q ↔ Pixel P L p

end

variable {P : Finset Cell} {Q : List Cell} {L : ℕ}

/-- By `Nat.succ_div`, a change of block index between consecutive coordinates occurs
at a multiple of the scale and increases the index by exactly one. -/
public theorem jump {x : ℕ} (h : x / L ≠ (x + 1) / L) :
    (x + 1) / L = x / L + 1 ∧ x + 1 = L * (x / L + 1) := by
  have hd : L ∣ x + 1 := by
    by_contra hd
    exact h (Nat.succ_div_of_not_dvd hd).symm
  have he := Nat.succ_div_of_dvd hd
  exact ⟨he, by rw [← he, Nat.mul_comm, Nat.div_mul_cancel hd]⟩

private theorem preceding (hL : 2 ≤ L) {x : ℕ} (h : (x + 1) / L ≠ (x + 1 + 1) / L) :
    x / L = (x + 1) / L := by
  by_contra h'
  have hu := (jump h).2
  obtain ⟨hx, he⟩ := jump h'
  rw [hx, Nat.mul_succ] at hu
  omega

private theorem repair_right {x y : ℕ} (h : Pixel P L (x, y)) (hs : ¬Solid P L (x, y)) :
    Solid P L (x + 1, y) ∧ x / L ≠ (x + 1) / L := by
  have hr := (h.resolve_left hs).1
  refine ⟨hr, fun he => hs ?_⟩
  change (x / L, y / L) ∈ P
  rw [he]
  exact hr

/-- With block side at least two, no two-by-two window of an enumeration of the corrected
figure has just its two opposite corners occupied. -/
public theorem noCorner (hL : 2 ≤ L) (h : Enumerates P L Q) : NoCornerContact Q := by
  intro x y
  unfold Enumerates at h
  simp only [h]
  have move {a b : ℕ} (ha : Solid P L (x, a)) (hb : Pixel P L (x + 1, b))
      (hn : ¬Solid P L (x + 1, b)) : Solid P L (x + 1, a) := by
    have he := preceding hL (repair_right hb hn).2
    change ((x + 1) / L, a / L) ∈ P
    rw [← he]
    exact ha
  constructor
  · rintro ⟨ha, hb⟩
    by_cases hs : Solid P L (x, y)
    · by_cases ht : Solid P L (x + 1, y + 1)
      · by_cases hr : Solid P L (x + 1, y)
        · exact .inl (.inl hr)
        · exact .inr (.inr ⟨ht, .inr ⟨hs, hr⟩⟩)
      · exact .inl (.inl (move hs hb ht))
    · exact .inl (.inl (repair_right ha hs).1)
  · rintro ⟨ha, hb⟩
    by_cases hs : Solid P L (x, y + 1)
    · by_cases ht : Solid P L (x + 1, y)
      · by_cases hr : Solid P L (x + 1, y + 1)
        · exact .inr (.inl hr)
        · exact .inl (.inr ⟨ht, .inl ⟨hs, hr⟩⟩)
      · exact .inr (.inl (move hs ha ht))
    · exact .inr (.inl (repair_right hb hs).1)

private def key (P : Finset Cell) (L : ℕ) (p : Cell) : Cell × Bool :=
  (coarse L (p.1 + 1, p.2), decide (coarse L (p.1, p.2 + 1) ∈ P))

private def recover (L : ℕ) (k : Cell × Bool) : Cell :=
  (L * k.1.1 - 1, L * (k.1.2 + k.2.toNat) - k.2.toNat)

private theorem recover_key (h : Enumerates P L Q) {p : Cell} (hp : p ∈ extra P Q.toFinset L) :
    recover L (key P L p) = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
  have hpix := (h _).mp (List.mem_toFinset.mp hm)
  obtain ⟨hx, he⟩ := jump (repair_right hpix hn).2
  have hn' : (x / L, y / L) ∉ P := hn
  apply Prod.ext
  · simp only [key, recover, coarse, hx, ← he, Nat.add_sub_cancel]
  · by_cases hy : (x / L, (y + 1) / L) ∈ P
    · have hd : y / L ≠ (y + 1) / L := fun e => hn' (by rw [e]; exact hy)
      have hk : (key P L (x, y)).2 = true := decide_eq_true hy
      simp only [recover, hk, Bool.toNat_true]
      change L * (y / L + 1) - 1 = y
      rw [← (jump hd).2, Nat.add_sub_cancel]
    · have hd : (x / L, (y - 1) / L) ∈ P :=
        ((hpix.resolve_left hn).2.resolve_left (fun e => hy e.1)).1
      have hne : (y - 1) / L ≠ y / L := fun e => hn' (by rw [← e]; exact hd)
      cases y
      · exact False.elim (hne rfl)
      · next z =>
        rw [Nat.add_sub_cancel] at hne
        have hk : (key P L (x, z + 1)).2 = false := decide_eq_false hy
        simp only [recover, hk, Bool.toNat_false, Nat.add_zero, Nat.sub_zero]
        change L * ((z + 1) / L) = z + 1
        rw [(jump hne).1, ← (jump hne).2]

/-- A corrected enumeration adds at most twice as many pixels as there are coarse cells,
by mapping each extra pixel to an eastern block and one of its western corners. -/
public theorem card_extra (h : Enumerates P L Q) : (extra P Q.toFinset L).card ≤ 2 * P.card := by
  have hsub : (extra P Q.toFinset L).card ≤ (P ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (key P L)
    · intro p hp
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨((h p).mp (List.mem_toFinset.mp hm) |>.resolve_left hn).1,
        Finset.mem_univ _⟩
    · intro p hp q hq he
      rw [← recover_key h hp, ← recover_key h hq, he]
  simpa [Finset.card_product, mul_comm] using hsub

/-- For positive block side `L`, if both coordinates of every coarse cell are below `B`,
both coordinates of every corrected pixel are below `B * L`. -/
public theorem pixel_bound {B : ℕ} (hL : 0 < L) (hb : ∀ p ∈ P, p.1 < B ∧ p.2 < B)
    {p : Cell} (hp : Pixel P L p) : p.1 < B * L ∧ p.2 < B * L := by
  have h (q : Cell) (hq : Solid P L q) : q.1 < B * L ∧ q.2 < B * L :=
    ⟨(Nat.div_lt_iff_lt_mul hL).mp (hb _ hq).1, (Nat.div_lt_iff_lt_mul hL).mp (hb _ hq).2⟩
  rcases hp with hs | ⟨hr, _⟩
  · exact h p hs
  · obtain ⟨hx, hy⟩ := h _ hr
    exact ⟨Nat.lt_of_succ_lt hx, hy⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation
