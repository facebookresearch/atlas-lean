/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Readout
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Grid
import CSLibExt.Computability.Complexity.CookLevin.InitFamily

/-!
# Reading the emitted array in global coordinates

The two endpoint labels 2 and 3 occur only in the first patch. The
straight portions of the wires use the parity of their row or column.
Translations between patches preserve this parity because both dimensions
are even. Hence both well-formedness and the stripe condition can be
checked just within a patch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- The only information a crossing needs about the rest of the array. -/
structure Location where
  north : Bool
  south : Bool
  west : Bool
  east : Bool
  mask : Option Bool
  deriving DecidableEq

/-- Data identifying one patch of a formula array. -/
def locatePatch (m n : ℕ) (bits : List Bool) (i j : ℕ) : Location :=
  ⟨decide (i = 0), decide (i + 1 = m), decide (j = 0), decide (j + 1 = n),
    Logic.maskAt n bits i j⟩

/-- Identically sized patches with a distinguished pair of cells in the first patch. -/
structure Matrix where
  height : ℕ
  width : ℕ
  start : ℕ × ℕ
  finish : ℕ × ℕ
  ink : Location → ℕ × ℕ → ℕ × ℕ
  evenH : height % 2 = 0
  evenW : width % 2 = 0
  bounds : start.1 < height ∧ start.2 < width ∧ finish.1 < height ∧ finish.2 < width ∧
    start ≠ finish

namespace Matrix

variable (T : Matrix)

/-- Assemble the encoder's strips from single cells. -/
def stencil : Stencil where
  height := T.height
  start := T.start
  finish := T.finish
  strip r a b c d mask := (List.range T.width).map fun k => T.ink ⟨a, b, c, d, mask⟩ (r, k)

/-- Read the patch at the quotient and the cell at the remainder. -/
def read (m n : ℕ) (bits : List Bool) (p : ℕ × ℕ) :=
  T.ink (locatePatch m n bits (p.1 / T.height) (p.2 / T.width))
    (p.1 % T.height, p.2 % T.width)

/-- The polynomial emitter and direct addressing produce identical instances.
Split the two coordinate ranges with `Cslib.Complexity.CookLevin.InitFamily.flat_blocks`. -/
theorem board (m n : ℕ) (bits : List Bool) :
    T.stencil.board m n bits =
      Board.write (m * T.height) (n * T.width) T.start T.finish (T.read m n bits) := by
  have chunks {α : Type} (m h : ℕ) (f : ℕ → α) :
      (List.range (m * h)).map f = (List.range m).flatMap fun i =>
        (List.range h).map fun u => f (i * h + u) := by
    simpa using (Cslib.Complexity.CookLevin.InitFamily.flat_blocks h f 0 m).symm
  simp only [Stencil.board, stencil, Board.write, Prod.mk.injEq, true_and]
  rw [chunks]
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro u hu
  rw [chunks]
  apply List.flatMap_congr
  intro j _
  apply List.map_congr_left
  intro v hv
  rw [List.mem_range] at hu hv
  dsimp only [Stencil.piece, stencil, read, locatePatch]
  rw [Nat.mul_comm i, Nat.mul_comm j, Nat.mul_add_div (by omega : 0 < T.height),
    Nat.mul_add_div (by omega : 0 < T.width), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv,
    Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  rfl

/-- Check each flag combination inside a single patch. -/
structure Valid : Prop where
  arrow (l p) : p.1 < T.height → p.2 < T.width → (T.ink l p).2 ≤ 4
  first (l p) : p.1 < T.height → p.2 < T.width →
    ((T.ink l p).1 = 2 ↔ l.north = true ∧ l.west = true ∧ p = T.start)
  last (l p) : p.1 < T.height → p.2 < T.width →
    ((T.ink l p).1 = 3 ↔ l.north = true ∧ l.west = true ∧ p = T.finish)
  straight (l p) : p.1 < T.height → p.2 < T.width → (T.ink l p).1 % 8 ≤ 1 →
    1 ≤ (T.ink l p).2 ∧ (T.ink l p).1 = stripe ((T.ink l p).1 % 8) p (T.ink l p).2

variable {T} (h : T.Valid) {m n : ℕ} (bits : List Bool)

include h

private theorem endpoints (m n : ℕ) (p : ℕ × ℕ) :
    ((T.read m n bits p).1 = 2 ↔ p = T.start) ∧ ((T.read m n bits p).1 = 3 ↔ p = T.finish) := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := T.bounds
  have hr := Nat.mod_lt p.1 (by omega : 0 < T.height)
  have hc := Nat.mod_lt p.2 (by omega : 0 < T.width)
  unfold read
  rw [h.first _ _ hr hc, h.last _ _ hr hc]
  simp only [locatePatch, decide_eq_true_eq, Nat.div_eq_zero_iff, Prod.ext_iff]
  constructor <;> constructor
  · rintro ⟨x, y, a, b⟩
    rw [Nat.mod_eq_of_lt (by omega)] at a
    rw [Nat.mod_eq_of_lt (by omega)] at b
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    rw [a, b, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
    exact ⟨.inr h₁, .inr h₂, rfl, rfl⟩
  · rintro ⟨x, y, a, b⟩
    rw [Nat.mod_eq_of_lt (by omega)] at a
    rw [Nat.mod_eq_of_lt (by omega)] at b
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    rw [a, b, Nat.mod_eq_of_lt h₃, Nat.mod_eq_of_lt h₄]
    exact ⟨.inr h₃, .inr h₄, rfl, rfl⟩

/-- The local checks imply well-formedness on every nonempty rectangle. -/
theorem Valid.wellFormed (hm : 0 < m) (hn : 0 < n) : WellFormed (T.stencil.board m n bits) := by
  rw [T.board]
  obtain ⟨sr, sc, fr, fc, ne⟩ := T.bounds
  have r := Nat.le_mul_of_pos_left T.height hm
  have c := Nat.le_mul_of_pos_left T.width hn
  refine Board.wellFormed ⟨sr.trans_le r, sc.trans_le c⟩ ⟨fr.trans_le r, fc.trans_le c⟩ ne ?_
  intro x _ _
  have eq := endpoints h bits m n
  rw [(eq T.start).1.mpr rfl, (eq T.finish).2.mpr rfl]
  exact ⟨h.arrow _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
    (eq x).1.mp, (eq x).2.mp⟩

/-- The local stripe labels remain valid across all patch boundaries. -/
theorem Valid.striped (hm : 0 < m) (n : ℕ) : Striped (T.stencil.board m n bits) := by
  rw [T.board]
  obtain ⟨sr, sc, -⟩ := T.bounds
  have hr : 0 < T.height := by omega
  have hc : 0 < T.width := by omega
  intro x
  rw [Board.read (Nat.mul_pos hm hr)]
  intro hx
  obtain ⟨a, b⟩ := endpoints h bits m n (coords x)
  have e₁ : coords x ≠ T.start := fun e => by rw [a.mpr e] at hx; contradiction
  have e₂ : coords x ≠ T.finish := fun e => by rw [b.mpr e] at hx; contradiction
  unfold read at hx ⊢
  have hrow := Nat.mod_lt (coords x).1 hr
  have hcol := Nat.mod_lt (coords x).2 hc
  obtain ⟨lo, eq⟩ := h.straight _ _ hrow hcol hx
  refine ⟨e₁, e₂, lo, h.arrow _ _ hrow hcol, eq.trans ?_⟩
  unfold stripe line
  split <;> dsimp only
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero T.evenW)]
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero T.evenH)]

end Matrix

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
