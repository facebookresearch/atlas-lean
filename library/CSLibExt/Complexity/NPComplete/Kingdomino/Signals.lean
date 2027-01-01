/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Tape
import Mathlib.Tactic.ByContra

/-!
# The tower and signal propagation

After the initial four tiles there are no further placements touching the tower. A tile
with no previously placed color must then be lost. In particular fresh contact colors do
not create signals in the reverse direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open Reduction

/-- Every site adjacent to the tower is occupied. -/
def Sealed (B : List PlacedCell) : Prop :=
  ∀ z, boardGraph.Adj z tower → ∃ c ∈ B, c.1 = z

/-- No cell on this board has color `k`. -/
def Absent (B : List PlacedCell) (k : ℕ) : Prop := ∀ c ∈ B, c.2.1 ≠ k

variable {B C D : List PlacedCell} {d : Domino} {τ : List Domino} {x y k : ℕ}

/-- For a play of `d :: τ` from `B` to `D`, there exists a board `C` reached by a move with `d`
from `B` and admitting a play of `τ` to `D`. -/
theorem Plays.split (p : Plays B (d :: τ) D) : ∃ C, Move B d C ∧ Plays C τ D := by
  cases p with | cons h q => exact ⟨_, h, q⟩

/-- A move never removes an old cell. -/
theorem Move.subset (m : Move B d C) : B ⊆ C := by
  cases m with
  | put => exact fun _ h => List.mem_append_left _ h
  | lose => exact List.Subset.refl _

/-- A move can introduce only the colors of its two halves. -/
theorem Move.absent (m : Move B (tile x y) C) (h : Absent B k) (hx : x ≠ k) (hy : y ≠ k) :
    Absent C k := by
  cases m with
  | put => simpa only [Absent, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, tile] using And.intro h (And.intro hx hy)
  | lose => exact h

/-- If `Sealed B` holds and `B ⊆ C`, then `Sealed C` holds. -/
theorem Sealed.mono (h : Sealed B) (s : B ⊆ C) : Sealed C := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := h z hz
  exact ⟨c, s hc, rfl⟩

/-- No first occurrence of both colors can be placed once the tower is sealed. -/
theorem Sealed.impossible (h : Sealed B) (hx : Absent B x) (hy : Absent B y) :
    ∀ u v, ¬CanPlace B (tile x y) u v := by
  rintro u v ⟨_, _, _, hf, (h₁ | ⟨c, hc, _, he⟩) | (h₂ | ⟨c, hc, _, he⟩)⟩
  · obtain ⟨c, hc, he⟩ := h _ h₁
    exact (hf c hc).1 he
  · exact hx c hc he
  · obtain ⟨c, hc, he⟩ := h _ h₂
    exact (hf c hc).2 he
  · exact hy c hc he

/-- A move between two absent colors is inert when the tower is sealed. -/
theorem Move.idle (m : Move B (tile x y) C) (h : Sealed B) (hx : Absent B x)
    (hy : Absent B y) : C = B := by
  cases m with
  | put hp => exact (h.impossible hx hy _ _ hp).elim
  | lose => rfl

/-- If a move from `B` to `C` uses `tile x y` with `x` odd, then there exist sites `u` and `v`
where the tile can be placed on `B` and `C` is `B` with those two cells appended. -/
theorem Move.required (m : Move B (tile x y) C) (hx : x % 2 = 1) :
    ∃ u v, CanPlace B (tile x y) u v ∧ C = B ++ [(u, x, x % 2), (v, y, y % 2)] := by
  cases m with
  | put hp => exact ⟨_, _, hp, rfl⟩
  | lose _ e => exact absurd (show x % 2 = 0 from e) (by omega)

private def ring : Finset (ℤ × ℤ) := {(0, 1), (0, -1), (1, 0), (-1, 0)}

private theorem in_ring {z} (h : boardGraph.Adj z tower) : z ∈ ring := by
  have hs := Selector.step h
  simp only [tower] at hs
  simp only [ring, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

private def taken (B : List PlacedCell) := ring ∩ (B.map Prod.fst).toFinset

private theorem increase (m : Move B (tile x y) C) (odd : x % 2 = 1)
    (hx : Absent B x) (hy : Absent B y) : (taken B).card < (taken C).card := by
  have hsub : taken B ⊆ taken C := by
    intro z hz
    obtain ⟨hr, hc⟩ := Finset.mem_inter.mp hz
    obtain ⟨c, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact Finset.mem_inter.mpr ⟨hr, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, m.subset h, rfl⟩)⟩
  obtain ⟨u, v, ⟨_, _, _, hf, ht⟩, rfl⟩ := m.required odd
  apply Finset.card_lt_card
  refine ⟨hsub, ?_⟩
  intro bad
  rcases ht with (hu | ⟨c, hc, _, he⟩) | (hv | ⟨c, hc, _, he⟩)
  · have h := (Finset.mem_inter.mp (bad (x := u) (by simp [taken, in_ring hu]))).2
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (hf c hc).1 he
  · exact hx c hc he
  · have h := (Finset.mem_inter.mp (bad (x := v) (by simp [taken, in_ring hv]))).2
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (hf c hc).2 he
  · exact hy c hc he

/-- The four starter tiles force the tower closed in every saturated play. -/
theorem sealed_start (p : Plays [] start D) : Sealed D := by
  obtain ⟨B₁, h₁, p⟩ := p.split
  obtain ⟨B₂, h₂, p⟩ := p.split
  obtain ⟨B₃, h₃, p⟩ := p.split
  obtain ⟨B₄, h₄, p⟩ := p.split
  cases p
  have h (k : ℕ) : Absent [] k := by simp [Absent]
  have a (k : ℕ) (hk : 2 ≤ k) := h₁.absent (h k) (by omega) (by omega)
  have b (k : ℕ) (hk : 4 ≤ k) := h₂.absent (a k (by omega)) (by omega) (by omega)
  have c (k : ℕ) (hk : 6 ≤ k) := h₃.absent (b k (by omega)) (by omega) (by omega)
  have hs := increase h₁ rfl (h _) (h _)
  have ht := increase h₂ rfl (a _ (by decide)) (a _ (by decide))
  have hu := increase h₃ rfl (b _ (by decide)) (b _ (by decide))
  have hv := increase h₄ rfl (c _ (by decide)) (c _ (by decide))
  have hr : ring.card = 4 := by decide
  have eq : taken D = ring := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  intro z hz
  have hm : z ∈ taken D := eq.symm ▸ in_ring hz
  exact List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hm).2)

namespace Reduction

/-- For every `j` and `k` with `k < 3` and `3 * j + k ≥ r`, both contact colors
`contact j k 0` and `contact j k 1` and the prize color `prize j k` are absent from `B`. -/
def Fresh (B : List PlacedCell) (r : ℕ) : Prop :=
  ∀ j k, k < 3 → r ≤ 3 * j + k →
    Absent B (contact j k 0) ∧ Absent B (contact j k 1) ∧ Absent B (prize j k)

/-- For a play of the two tap tiles from a sealed board where the contact color is absent,
every other initially absent color remains absent. If the terminal color is also initially
absent, the final board equals the initial board. -/
theorem tap_step {i j k s : ℕ}
    (p : Plays B (tap i (contact j k s) k) C) (hb : Sealed B)
    (hc : Absent B (contact j k s)) :
    (∀ z, z ≠ contact j k s → Absent B z → Absent C z) ∧
      (Absent B (wire i k 401) → C = B) := by
  obtain ⟨B₁, m, p⟩ := p.split
  obtain ⟨B₂, n, p⟩ := p.split
  cases p
  have hi : Absent B (wire i k 401) → C = B := by
    intro h
    have he := m.idle hb h h
    subst B₁
    exact n.idle hb h hc
  refine ⟨fun z hz h => ?_, hi⟩
  by_cases e : z = wire i k 401
  · subst z; rwa [hi h]
  · exact n.absent (m.absent h (Ne.symm e) (Ne.symm e)) (Ne.symm e) hz.symm

/-- Suppose a play of test `k < 3` of edge `j` loses no crowned tile and starts on a sealed
board `B` with `Fresh B (3 * j + k)`, so the contact and prize colors of this and later tests
are absent. The later tests' colors remain fresh, and every initially absent terminal of a
port below three remains absent. At least one tested terminal was present at the start. -/
theorem test_step {u v j k : ℕ} (hk : k < 3)
    (p : Plays B (test j u v k) D) (hb : Sealed B) (hf : Fresh B (3 * j + k)) :
    Fresh D (3 * j + k + 1) ∧ (∀ z q, q < 3 → Absent B (wire z q 401) →
      Absent D (wire z q 401)) ∧ ¬(Absent B (wire u k 401) ∧ Absent B (wire v k 401)) := by
  obtain ⟨C, taps, p⟩ := plays_append.mp p
  obtain ⟨A, t₀, t₁⟩ := plays_append.mp taps
  obtain ⟨M, pair, p⟩ := p.split
  obtain ⟨N, pay, p⟩ := p.split
  cases p
  obtain ⟨h₀, h₁, hp⟩ := hf j k hk le_rfl
  obtain ⟨a₀, e₀⟩ := tap_step t₀ hb h₀
  obtain ⟨a₁, e₁⟩ := tap_step t₁ (hb.mono t₀.subset)
    (a₀ _ (by unfold contact; omega) h₁)
  have keep (z : ℕ) (h : Absent B z) (hz : z ≠ contact j k 0)
      (hz' : z ≠ contact j k 1) (hz'' : z ≠ prize j k) : Absent D z :=
    pay.absent (pair.absent (a₁ _ hz' (a₀ _ hz h)) hz.symm hz'.symm) hz''.symm hz.symm
  refine ⟨?_, ?_, ?_⟩
  · intro i q hq he
    obtain ⟨hx, hy, hz⟩ := hf i q hq (by omega)
    refine ⟨keep _ hx ?_ ?_ ?_, keep _ hy ?_ ?_ ?_, keep _ hz ?_ ?_ ?_⟩ <;>
      simp only [contact, prize] <;> omega
  · intro z q hq h
    apply keep _ h <;> simp only [wire, contact, prize] <;> omega
  · rintro ⟨hx, hy⟩
    have e := e₀ hx
    subst A
    have e := e₁ hy
    subst C
    have e := pair.idle hb h₀ h₁
    subst M
    obtain ⟨x, y, h, _⟩ := pay.required (by unfold prize; omega)
    exact hb.impossible hp h₀ x y h

/-- **Soundness of the edge tests.** Suppose a play of the checks of `es` numbered from `j`
loses no crowned tile and starts on a sealed board `B` with `Fresh B (3 * j)`. If the terminal
chosen by `c : ℕ → Fin 3` is absent from `B` at both endpoints of every edge in `es`, then `c`
assigns distinct colors to the endpoints of every edge in `es`. -/
theorem separate {es : List (ℕ × ℕ)} {j : ℕ} (c : ℕ → Fin 3)
    (p : Plays B ((es.zipIdx j).flatMap checks) D) (hb : Sealed B) (hf : Fresh B (3 * j))
    (hc : ∀ e ∈ es, Absent B (wire e.1 (c e.1) 401) ∧ Absent B (wire e.2 (c e.2) 401)) :
    ∀ e ∈ es, c e.1 ≠ c e.2 := by
  induction es generalizing B j with
  | nil => simp
  | cons e es ih =>
    rw [List.zipIdx_cons, List.flatMap_cons] at p
    obtain ⟨C, he, ht⟩ := plays_append.mp p
    obtain ⟨A, h, h₂⟩ := plays_append.mp he
    obtain ⟨M, h₀, h₁⟩ := plays_append.mp h
    obtain ⟨f₀, a₀, e₀⟩ := test_step (by decide) h₀ hb hf
    obtain ⟨f₁, a₁, e₁⟩ := test_step (by decide) h₁ (hb.mono h₀.subset) f₀
    obtain ⟨f₂, a₂, e₂⟩ := test_step (by decide) h₂ (hb.mono h.subset) f₁
    have keep (i : ℕ) (k : Fin 3) (ha : Absent B (wire i k 401)) : Absent C (wire i k 401) :=
      a₂ i k k.isLt (a₁ i k k.isLt (a₀ i k k.isLt ha))
    rw [List.forall_mem_cons] at hc ⊢
    constructor
    · intro eq
      obtain ⟨hu, hv⟩ := hc.1
      rw [← eq] at hv
      have hlt := (c e.1).isLt
      rcases (show (c e.1).val = 0 ∨ (c e.1).val = 1 ∨ (c e.1).val = 2 by omega) with r | r | r <;>
        rw [r] at hu hv
      · exact e₀ ⟨hu, hv⟩
      · exact e₁ ⟨a₀ _ _ (by decide) hu, a₀ _ _ (by decide) hv⟩
      · exact e₂ ⟨a₁ _ _ (by decide) (a₀ _ _ (by decide) hu),
          a₁ _ _ (by decide) (a₀ _ _ (by decide) hv)⟩
    · refine ih ht (hb.mono he.subset) ?_ fun d hd =>
        ⟨keep _ _ (hc.2 d hd).1, keep _ _ (hc.2 d hd).2⟩
      rwa [show 3 * (j + 1) = 3 * j + 2 + 1 by omega]

end Reduction

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
