/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HerugolfDefs
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Grid
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Potentials
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Perm.Basic

/-!
# Placing a closed diagram in the first quadrant

For a placed diagram, all board sites outside the pieces are terminals, including both axes. A
supported signal covering the ground and forced sites and attaining every piece's fee yields an
occupied square within budget. Conversely, occupancy within budget gives a supported signal
covering the forced sites and realizing a listed code on every piece.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Diagram

open Herugolf renaming cell → up

/-- Convert both coordinates to natural numbers, truncating negative coordinates to zero. -/
def down (p : Site) : Point := (p.1.toNat, p.2.toNat)

/-- List the natural-coordinate pairs with each coordinate at most `n`. -/
def square (n : ℕ) : List Point := List.range (n + 1) ×ˢ List.range (n + 1)

/-- Embed every point of the square of side `n` into the integer lattice. -/
def board (n : ℕ) := (square n).map up

/-- Board sites outside all the listed pieces. -/
def ground (n : ℕ) (L : List Piece) :=
  (board n).filter fun z => !(L.flatMap Piece.cells).contains z

/-- Convert the ground and the pieces' forced sites to natural-coordinate terminals. -/
def terminals (n : ℕ) (L : List Piece) := (ground n L ++ L.flatMap Piece.forced).map down

/-- Twice the ground count after subtracting one, plus the sum of the piece fees. -/
def budget (n : ℕ) (L : List Piece) := 2 * ((ground n L).length - 1) + cost L

/-- The board size is positive, the pieces have basic patches and balanced ports, and their
combined cell list has no repetitions and lies in the square with both coordinates positive. -/
structure Placed (n : ℕ) (L : List Piece) : Prop where
  pos : 0 < n
  basic : ∀ b ∈ L, b.patch.Basic
  balanced : Balanced L
  disjoint : (L.flatMap Piece.cells).Nodup
  interior : ∀ z ∈ L.flatMap Piece.cells, 0 < z.1 ∧ z.1 ≤ n ∧ 0 < z.2 ∧ z.2 ≤ n

variable {n : ℕ} {L : List Piece}

private theorem square_mem (p : Point) : p ∈ square n ↔ p.1 ≤ n ∧ p.2 ≤ n := by
  cases p
  simp only [square, List.mem_product, List.mem_range, Nat.lt_succ_iff]

private theorem board_mem (z : Site) : z ∈ board n ↔
    0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n := by
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have := square_mem p |>.mp hp
    simp only [up]
    omega
  · intro h
    refine List.mem_map.mpr ⟨down z, (square_mem _).mpr ?_, ?_⟩
    · simp only [down]; omega
    · apply Prod.ext <;> simp only [up, down] <;> omega

private theorem onAxis (h : Placed n L) {z : Site} (hz : z ∈ board n)
    (ha : z.1 = 0 ∨ z.2 = 0) : z ∈ ground n L := by
  apply List.mem_filter.mpr
  refine ⟨hz, ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  intro hm
  have := h.interior z hm
  omega

private theorem inside (h : Placed n L) : ground n L ++ L.flatMap Piece.forced ⊆ board n := by
  intro z hz
  rcases List.mem_append.mp hz with hg | hf
  · exact (List.mem_filter.mp hg).1
  obtain ⟨b, hb, hforced⟩ := List.mem_flatMap.mp hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hforced
  have hc : p ∈ b.patch.cells := (List.mem_filter.mp hp).1
  have hm := h.interior _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem hc⟩)
  exact (board_mem _).mpr ⟨hm.1.le, hm.2.1, hm.2.2.1.le, hm.2.2.2⟩

/-- For a placed diagram, both coordinates of every constructed terminal are at most the side
length. -/
theorem Placed.bound (h : Placed n L) : ∀ p ∈ terminals n L, p.1 ≤ n ∧ p.2 ≤ n := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  have := (board_mem z).mp (inside h hz)
  simp only [down]
  omega

/-- A placed diagram has strictly positive budget. -/
theorem Placed.positive (h : Placed n L) : 0 < budget n L := by
  have hp := h.pos
  have h₀ : ((0, 0) : Site) ∈ ground n L := onAxis h ((board_mem _).mpr (by simp)) (.inl rfl)
  have h₁ : ((0, 1) : Site) ∈ ground n L :=
    onAxis h ((board_mem _).mpr (by simp; omega)) (.inl rfl)
  have hs : ({(0, 0), (0, 1)} : Finset Site) ⊆ (ground n L).toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact List.mem_toFinset.mpr h₀
    · exact List.mem_toFinset.mpr h₁
  have hl := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  rw [Finset.card_pair (by decide)] at hl
  unfold budget
  omega

private theorem bill (h : Placed n L) (s : Signal) (hg : Covers s (ground n L)) :
    pay s (board n) = (ground n L).length + pay s (L.flatMap Piece.cells) := by
  have hu : Function.Injective up := by
    intro p q he
    simp only [up, Prod.mk.injEq, Int.ofNat_inj] at he
    exact Prod.ext he.1 he.2
  have hb : (board n).Nodup := (List.nodup_range.product List.nodup_range).map hu
  have hd : (ground n L).Disjoint (L.flatMap Piece.cells) := by
    intro z hz hL
    have hn := (List.mem_filter.mp hz).2
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hn
    exact hn hL
  have hp : (board n).Perm (ground n L ++ L.flatMap Piece.cells) := by
    refine (List.perm_ext_iff_of_nodup hb ((hb.filter _).append h.disjoint hd)).mpr ?_
    intro z
    rw [List.mem_append]
    constructor
    · intro hz
      by_cases hm : z ∈ L.flatMap Piece.cells
      · exact .inr hm
      exact .inl (List.mem_filter.mpr ⟨hz, by
        rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]; exact hm⟩)
    · rintro (hg | hc)
      · exact (List.mem_filter.mp hg).1
      have ht := h.interior _ hc
      exact (board_mem _).mpr ⟨ht.1.le, ht.2.1, ht.2.2.1.le, ht.2.2.2⟩
  have hpay : pay s (ground n L) = (ground n L).length := List.countP_eq_length.mpr hg
  exact (hp.countP_eq s).trans
    ((pay_append s _ _).trans (congrArg (· + pay s (L.flatMap Piece.cells)) hpay))

private def chosen (n : ℕ) (s : Signal) := ((square n).filter (s ∘ up)).toFinset

private theorem chosen_card (n : ℕ) (s : Signal) : (chosen n s).card = pay s (board n) := by
  rw [chosen, List.toFinset_card_of_nodup
    ((show (square n).Nodup from List.nodup_range.product List.nodup_range).filter _), board]
  generalize square n = ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    cases h : s (up a) <;> simp [pay, Function.comp_def, h] at ih ⊢ <;> omega

private theorem chosen_mem (p : Point) (s : Signal) :
    p ∈ chosen n s ↔ (p.1 ≤ n ∧ p.2 ≤ n) ∧ s (up p) := by
  simp only [chosen, List.mem_toFinset, List.mem_filter, square_mem, Function.comp_apply]

/-- If the diagram is placed and its terminals admit occupancy within the constructed budget,
there exists a supported signal covering all forced sites and giving each piece one of its
listed patch codes. -/
theorem Placed.extract (h : Placed n L) (ho : Occupied n (terminals n L) (budget n L)) :
    ∃ s : Signal, Supported s ∧ Covers s (L.flatMap Piece.forced) ∧
      ∀ b ∈ L, b.code s ∈ b.patch.codes := by
  obtain ⟨S, _, ht, hb, hk⟩ := ho
  let s : Signal := fun z => decide (z.1 < 0 ∨ z.2 < 0 ∨ down z ∈ S)
  have hs : Supported s := by
    intro z hz
    simp only [s, left, below] at hz ⊢
    have hoz := of_decide_eq_true hz
    by_cases hx : z.1 ≤ 0
    · exact .inl (decide_eq_true (.inl (by omega)))
    by_cases hy : z.2 ≤ 0
    · exact .inr (decide_eq_true (.inr (.inl (by omega))))
    have hm : (z.1.toNat, z.2.toNat) ∈ S :=
      (hoz.resolve_left (by omega)).resolve_left (by omega)
    have hn : (z.1.toNat, z.2.toNat) ≠ (0, 0) := by rw [Ne, Prod.mk.injEq]; omega
    rcases (hb _ hm).2.2 hn with ⟨_, ha⟩ | ⟨_, ha⟩
    · refine .inl (decide_eq_true (.inr (.inr ?_)))
      change ((z.1 - 1).toNat, z.2.toNat) ∈ S
      rwa [show (z.1 - 1).toNat = z.1.toNat - 1 by omega]
    · refine .inr (decide_eq_true (.inr (.inr ?_)))
      change (z.1.toNat, (z.2 - 1).toNat) ∈ S
      rwa [show (z.2 - 1).toNat = z.2.toNat - 1 by omega]
  have hall : Covers s (ground n L ++ L.flatMap Piece.forced) := fun z hz =>
    decide_eq_true (.inr (.inr (ht _ (List.mem_map_of_mem hz))))
  have hg : Covers s (ground n L) := fun z hz => hall _ (List.mem_append_left _ hz)
  have hf : Covers s (L.flatMap Piece.forced) := fun z hz => hall _ (List.mem_append_right _ hz)
  have he : chosen n s = S := by
    ext p
    rw [chosen_mem]
    have hu : s (up p) = true ↔ p ∈ S := by
      have h₁ : ¬(p.1 : ℤ) < 0 := by omega
      have h₂ : ¬(p.2 : ℤ) < 0 := by omega
      simp [s, up, down, h₁, h₂]
    rw [hu]
    exact ⟨And.right, fun hp => ⟨⟨(hb _ hp).1, (hb _ hp).2.1⟩, hp⟩⟩
  refine ⟨s, hs, hf, (tight_of_budget h.balanced h.basic hs hf ?_).2⟩
  rw [← he, chosen_card, bill h s hg, budget] at hk
  have hg₀ : (0, 0) ∈ ground n L := onAxis h ((board_mem _).mpr (by simp)) (.inl rfl)
  have := List.length_pos_of_mem hg₀
  omega

/-- For a placed diagram, a supported signal covering the ground and all forced sites and
attaining the fee of every piece yields occupancy of the square for the constructed terminals
and budget. -/
theorem Placed.realize (h : Placed n L) (s : Signal) (hs : Supported s)
    (hg : Covers s (ground n L)) (hf : Covers s (L.flatMap Piece.forced)) (ht : Tight L s) :
    Occupied n (terminals n L) (budget n L) := by
  have hz : (0, 0) ∈ ground n L := onAxis h ((board_mem _).mpr (by simp)) (.inl rfl)
  have axis (p : Point) (hb : p.1 ≤ n ∧ p.2 ≤ n) (ha : p.1 = 0 ∨ p.2 = 0) :
      p ∈ chosen n s := by
    refine (chosen_mem _ _).mpr ⟨hb, hg _ (onAxis h ?_ ?_)⟩
    · exact List.mem_map_of_mem ((square_mem p).mpr hb)
    · simp only [up]; omega
  refine ⟨chosen n s, axis _ (by simp) (.inl rfl), ?_, ?_, ?_⟩
  · intro p hp
    refine (chosen_mem _ _).mpr ⟨h.bound p hp, ?_⟩
    obtain ⟨z, hm, rfl⟩ := List.mem_map.mp hp
    have := (board_mem z).mp (inside h hm)
    have hu : up (down z) = z := by apply Prod.ext <;> simp only [up, down] <;> omega
    rw [hu]
    exact (List.mem_append.mp hm).elim (hg z) (hf z)
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hc⟩ := (chosen_mem _ _).mp hp
    refine ⟨hx, hy, fun hne => ?_⟩
    have hn : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! he
      exact hne (Prod.ext he.1 he.2)
    by_cases hx₀ : p.1 = 0
    · exact .inr ⟨by omega, axis _ ⟨hx, by simp only; omega⟩ (.inl hx₀)⟩
    by_cases hy₀ : p.2 = 0
    · exact .inl ⟨by omega, axis _ ⟨by simp only; omega, hy⟩ (.inr hy₀)⟩
    rcases hs _ hc with hl | hd
    · refine .inl ⟨by omega, (chosen_mem _ _).mpr ⟨⟨by simp only; omega, hy⟩, ?_⟩⟩
      have he : up (p.1 - 1, p.2) = left (up p) := by
        apply Prod.ext <;> simp only [up, left]
        omega
      rwa [he]
    · refine .inr ⟨by omega, (chosen_mem _ _).mpr ⟨⟨hx, by simp only; omega⟩, ?_⟩⟩
      have he : up (p.1, p.2 - 1) = below (up p) := by
        apply Prod.ext <;> simp only [up, below]
        omega
      rwa [he]
  · rw [chosen_card, bill h s hg, budget, attain h.balanced h.basic ht]
    have := List.length_pos_of_mem hz
    omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Diagram
