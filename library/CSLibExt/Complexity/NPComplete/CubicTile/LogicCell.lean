/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import Mathlib.Data.Fin.VecNotation

/-!
# Routing a dense formula through a Boolean grid

In each cell the north input continues south. The east output records whether the west
input is true or the current slot contains a satisfied literal. Three XORs let the two
signals cross using only NAND gates. The mask comes from the two consecutive bits of
a slot in the padded dense encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction

/-- A NAND gate on two Boolean inputs is equivalent to three clauses in the two inputs
and the output. -/
theorem nand_iff (x y z : Bool) :
    z = !(x && y) ↔
      (x = false ∨ y = false ∨ z = false) ∧ (x = true ∨ z = true) ∧
        (y = true ∨ z = true) := by
  cases x <;> cases y <;> cases z <;> decide

/-- The four NAND gates computing XOR of inputs `x` and `y` at `z`, with intermediate
signals `f`, `g` and `h`. -/
def XorGates (x y f g h z : Bool) : Prop :=
  f = !(x && y) ∧ g = !(x && f) ∧ h = !(y && f) ∧ z = !(g && h)

private theorem xor_out {x y f g h z : Bool} (hc : XorGates x y f g h z) :
    z = (x ^^ y) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
  cases x <;> cases y <;> rfl

/-- The fourteen gates in a cell. The wires in order are the west and north inputs,
four wires per XOR block, the presence bit, the negated literal contribution and the
east output. The third XOR outputs the south signal at wire 13. The sign flag `neg`
complements the north input to the penultimate gate. -/
def Gates (neg : Bool) (b : Fin 17 → Bool) : Prop :=
  XorGates (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) ∧
  XorGates (b 1) (b 5) (b 6) (b 7) (b 8) (b 9) ∧
  XorGates (b 0) (b 5) (b 10) (b 11) (b 12) (b 13) ∧
  b 15 = !((b 1 ^^ neg) && b 14) ∧ b 16 = !(!b 9 && b 15)

/-- The prescribed west, north, east and south signals extend to a cell with presence
bit `d` and sign flag `neg`. -/
def Cell (d neg w n e s : Bool) : Prop :=
  ∃ b : Fin 17 → Bool, Gates neg b ∧ b 14 = d ∧ b 0 = w ∧ b 1 = n ∧ b 16 = e ∧ b 13 = s

/-- The vertical signal passes through a cell unchanged. The horizontal signal gains
the signed vertical input precisely when the slot is present. -/
theorem cell_iff (d neg w n e s : Bool) :
    Cell d neg w n e s ↔ s = n ∧ e = (w || (d && (n ^^ neg))) := by
  constructor
  · rintro ⟨b, ⟨hc, hr, hs, hu, he⟩, rfl, rfl, rfl, rfl, rfl⟩
    rw [he, hu, xor_out hs, xor_out hr, xor_out hc]
    cases b 0 <;> cases b 1 <;> cases b 14 <;> cases neg <;> decide
  · rintro ⟨hs, he⟩
    subst s e
    let c := w ^^ n
    let f := !(w && n)
    let g := !(n && c)
    let h := !(w && c)
    refine ⟨![w, n, f, !(w && f), !(n && f), c, g, !(n && g), !(c && g), w,
      h, !(w && h), !(c && h), n, d, !((n ^^ neg) && d), w || (d && (n ^^ neg))], ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩, rfl, ?_⟩
    · cases w <;> cases n <;> rfl
    · cases w <;> cases n <;> rfl
    · cases w <;> cases n <;> rfl
    · cases w <;> cases n <;> cases d <;> cases neg <;> rfl

/-- The positive and negative flags in physical row `i` and column `j` of a width-`n`
padded matrix. Missing bits default to false. -/
def flags (n : ℕ) (bits : List Bool) (i j : ℕ) : Bool × Bool :=
  (bits.getD (i * (2 * n) + 2 * j) false, bits.getD (i * (2 * n) + (2 * j + 1)) false)

/-- A grid with `m` rows, `n` columns and payload `bits` admits consistent cell signals.
Horizontal signals start false and end true in every row. Vertical inputs are free.
The horizontal and vertical arrays index the seams, so adjacent cells share a signal. -/
def GridSat (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ h v : ℕ → ℕ → Bool, ∀ i < m, h i 0 = false ∧ h i n = true ∧
    ∀ j < n, let p := flags n bits i j
             Cell (p.1 || p.2) p.2 (h i j) (v i j) (h i (j + 1)) (v (i + 1) j)

/-- A pair of slot flags contributes a true literal for assignment bit `a` if it is
nonempty and `a` differs from the negative flag. -/
def hit (p : Bool × Bool) (a : Bool) : Bool :=
  (p.1 || p.2) && (a ^^ p.2)

/-- Consistent cell signals exist exactly when a single choice of column bits satisfies
some signed slot in each row. A pair of set flags is interpreted as a negative slot. -/
theorem gridSat_iff (m n : ℕ) (bits : List Bool) :
    GridSat m n bits ↔ ∃ a : ℕ → Bool, ∀ i < m, ∃ j < n, hit (flags n bits i j) (a j) = true := by
  constructor
  · rintro ⟨h, v, hv⟩
    refine ⟨v 0, fun i hi => ?_⟩
    have vert (k : ℕ) (hk : k ≤ i) (j : ℕ) (hj : j < n) : v k j = v 0 j := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hc := (cell_iff ..).mp ((hv k (by omega)).2.2 j hj)
        exact hc.1.trans (ih (by omega))
    obtain ⟨hw, he, hc⟩ := hv i hi
    have row (k : ℕ) (hk : k ≤ n) (htrue : h i k = true) :
        ∃ j < k, hit (flags n bits i j) (v 0 j) = true := by
      induction k with
      | zero => simp [hw] at htrue
      | succ k ih =>
        rw [((cell_iff ..).mp (hc k hk)).2, vert i le_rfl k hk, Bool.or_eq_true] at htrue
        exact Nat.exists_lt_succ_right.mpr (htrue.imp_left (ih (by omega)))
    exact row n le_rfl he
  · rintro ⟨a, ha⟩
    let f := fun i j => hit (flags n bits i j) (a j)
    refine ⟨fun i k => (List.range k).any (f i), fun _ => a, fun i hi => ⟨rfl, ?_, ?_⟩⟩
    · simpa only [List.any_eq_true, List.mem_range] using ha i hi
    · intro j _
      exact (cell_iff ..).mpr ⟨rfl, by simp [List.range_succ, f, hit]⟩

/-- For a dense formula with every row of length at most `n`, the contribution of
an in-bounds padded slot is true exactly when the original slot contains the assigned
bit. This specializes `DominatingSetPartialGrid.Construction.getD_paddedBits` to the two
bits of one slot. -/
theorem hit_paddedBits {n : ℕ} {φ : CNF} (hφ : ∀ c ∈ φ, c.length ≤ n)
    {i j : ℕ} (hi : i < φ.length) (hj : j < n) (a : Bool) :
    hit (flags n (paddedBits n φ) i j) a = true ↔ (φ[i])[j]? = some (some a) := by
  have hp : (flags n (paddedBits n φ) i j).1 = true ↔ (φ[i])[j]? = some (some true) := by
    simpa [flags, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] using
      getD_paddedBits hφ hi (k := 2 * j) (by omega)
  have hn : (flags n (paddedBits n φ) i j).2 = true ↔ (φ[i])[j]? = some (some false) := by
    simpa [flags, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] using
      getD_paddedBits hφ hi (k := 2 * j + 1) (by omega)
  cases a <;> simp [hit, hp, hn, Bool.eq_false_iff] <;> grind

/-- A dense formula whose clause lengths are bounded by `n` has a satisfying list of
bits exactly when its padded grid of width `n` admits consistent signals. This includes
empty formulas, empty clauses and width zero. -/
theorem gridSat_paddedBits_iff {n : ℕ} {φ : CNF} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    GridSat φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  rw [gridSat_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun j : Fin n => a j), fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, ht⟩ := ha i hi
    exact ⟨j, a j, (hit_paddedBits hφ hi hj _).mp ht, by simp [hj]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, hj, hb⟩ := ha _ (List.getElem_mem hi)
    have hj' := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose
      (hφ _ (List.getElem_mem hi))
    refine ⟨j, hj', (hit_paddedBits hφ hi hj' _).mpr ?_⟩
    simp [List.getD_eq_getElem?_getD, hb, hj]

/-- A cell assignment satisfies its gates, fixes wire 14 to the presence of a literal,
and respects the input and output pins on the indicated boundaries. -/
def Pinned (left right : Prop) (p : Bool × Bool) (b : Fin 17 → Bool) : Prop :=
  Gates p.2 b ∧ b 14 = (p.1 || p.2) ∧ (left → b 0 = false) ∧ (right → b 16 = true)

/-- A wire assignment to an `m` by `n` grid obeys the local constraints at every cell
and agrees across every horizontal and vertical seam. -/
def Wired (m n : ℕ) (bits : List Bool) (b : ℕ → ℕ → Fin 17 → Bool) : Prop :=
  ∀ i < m, ∀ j < n,
    Pinned (j = 0) (j + 1 = n) (flags n bits i j) (b i j) ∧
    (j + 1 < n → b i j 16 = b i (j + 1) 0) ∧
    (i + 1 < m → b i j 13 = b (i + 1) j 1)

/-- For a grid of positive width, consistent seam signals are equivalent to a choice of
all seventeen wires per cell with the prescribed pins and matching neighbor ports. -/
theorem gridSat_iff_wired (m n : ℕ) (hn : 0 < n) (bits : List Bool) :
    GridSat m n bits ↔ ∃ b, Wired m n bits b := by
  constructor
  · rintro ⟨h, v, hv⟩
    have hcell (i j : ℕ) : ∃ b : Fin 17 → Bool, i < m → j < n →
        Pinned (j = 0) (j + 1 = n) (flags n bits i j) b ∧
        b 0 = h i j ∧ b 1 = v i j ∧ b 16 = h i (j + 1) ∧ b 13 = v (i + 1) j := by
      by_cases hi : i < m
      · by_cases hj : j < n
        · obtain ⟨hw, he, hc⟩ := hv i hi
          obtain ⟨b, hg, hd, h₀, h₁, h₁₆, h₁₃⟩ := hc j hj
          exact ⟨b, fun _ _ => ⟨⟨hg, hd, fun e => h₀.trans (e ▸ hw),
            fun e => h₁₆.trans (e.symm ▸ he)⟩, h₀, h₁, h₁₆, h₁₃⟩⟩
        · exact ⟨fun _ => false, fun _ h' => (hj h').elim⟩
      · exact ⟨fun _ => false, fun h' => (hi h').elim⟩
    choose b hb using hcell
    refine ⟨b, fun i hi j hj => ?_⟩
    obtain ⟨hp, _, _, he, hs⟩ := hb i j hi hj
    exact ⟨hp, fun h' => he.trans (hb i (j + 1) hi h').2.1.symm,
      fun h' => hs.trans (hb (i + 1) j h' hj).2.2.1.symm⟩
  · rintro ⟨b, hb⟩
    let h := fun i j => if j < n then b i j 0 else b i (j - 1) 16
    let v := fun i j => if i < m then b i j 1 else b (i - 1) j 13
    refine ⟨h, v, fun i hi => ⟨?_, ?_, ?_⟩⟩
    · simpa [h, hn] using (hb i hi 0 hn).1.2.2.1 rfl
    · simpa [h] using (hb i hi (n - 1) (by omega)).1.2.2.2 (by omega)
    · intro j hj
      obtain ⟨⟨hg, hd, _, _⟩, he, hs⟩ := hb i hi j hj
      refine ⟨b i j, hg, hd, by simp [h, hj], by simp [v, hi], ?_, ?_⟩
      · simpa [h] using he
      · simpa [v] using hs

end MetaMathlibExt.Complexity.NPComplete.CubicTile
