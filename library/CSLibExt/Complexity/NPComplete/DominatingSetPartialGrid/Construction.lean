/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridDefs
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
public import CSLibExt.Computability.Complexity.DenseSAT
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid-layout construction from dense CNF-SAT to DOMINATING SET on partial grid graphs

For a nonempty dense CNF formula `φ` with `m = φ.length` clauses padded to width `n ≥ 1`, this
module builds a partial-grid DOMINATING SET instance `(N, E, K)` on an `m × (2n)` rectangular array
of constant-size tiles (`Gadgets.tileV = 87` vertices, `Gadgets.tileK = 29` witnesses each) above
`n` constant-size variable gadgets (`Gadgets.varV = 41` vertices, `Gadgets.varK = 14` witnesses
each).

* Variable `j < n` owns columns `2j` (positive rail) and `2j + 1` (negative rail).
* Tile `(i, c)` carries a one-way vertical implication from row `i - 1` (or variable gadget `c / 2`
  when `i = 0`) and a one-way horizontal implication from column `c - 1` (with left boundary forced
  false at `c = 0` and right boundary forced true at `c = 2n - 1`).
* When the literal corresponding to `(i, c)` occurs in clause `i`, the single optional OR-gate edge
  allows the vertical rail to satisfy the horizontal clause signal.

The edge list is assembled in the exact order emitted by the polynomial-time stack machine in
`EmitGrid`, so the correctness and machine proofs share one instance definition with no reordering.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
open Cslib.Complexity.DenseSAT

/-! ### Padding a dense CNF formula to a flat `m × (2n)` Boolean grid -/

/- Two-bit representation of a dense clause slot: `(isPos, isNeg)`. -/
def slotBits : Option Bool → List Bool
  | none => [false, false]
  | some true => [true, false]
  | some false => [false, true]

/- Pad one dense clause to `2 * n` Boolean tile flags. -/
def padClause (n : ℕ) (c : Clause) : List Bool :=
  c.flatMap slotBits ++ List.replicate (2 * (n - c.length)) false

/- Flatten a dense CNF formula into `φ.length * (2 * n)` Boolean tile flags. -/
def paddedBits (n : ℕ) (φ : CNF) : List Bool :=
  φ.flatMap (padClause n)

theorem length_flatMap_slotBits (c : Clause) : (c.flatMap slotBits).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    cases s with
    | none => simp [slotBits, ih]; omega
    | some b => cases b <;> (simp [slotBits, ih]; omega)

theorem length_padClause {n : ℕ} {c : Clause} (h : c.length ≤ n) :
    (padClause n c).length = 2 * n := by
  rw [padClause, List.length_append, length_flatMap_slotBits, List.length_replicate]
  omega

private theorem getElem?_flatMap_slotBits (c : Clause) (j : ℕ) (hj : j < c.length) :
    (c.flatMap slotBits)[2 * j]? = some (c[j]? == some (some true)) ∧
    (c.flatMap slotBits)[2 * j + 1]? = some (c[j]? == some (some false)) := by
  induction c generalizing j with
  | nil => simp at hj
  | cons s c ih =>
    cases j with
    | zero =>
      cases s with
      | none => simp [slotBits]
      | some b => cases b <;> simp [slotBits]
    | succ j =>
      have hj' : j < c.length := by simpa using hj
      have hlen : (slotBits s).length = 2 := by
        cases s with
        | none => rfl
        | some b => cases b <;> rfl
      have h1 : 2 * (j + 1) = (slotBits s).length + 2 * j := by omega
      have h2 : 2 * (j + 1) + 1 = (slotBits s).length + (2 * j + 1) := by omega
      obtain ⟨ih1, ih2⟩ := ih j hj'
      constructor
      · rw [List.flatMap_cons, h1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        simpa using ih1
      · rw [List.flatMap_cons, h2, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        simpa using ih2

theorem getD_padClause (n : ℕ) (c : Clause) (k : ℕ) :
    (padClause n c).getD k false = true ↔
      c[k / 2]? = some (some (decide (k % 2 = 0))) := by
  rw [List.getD_eq_getElem?_getD]
  unfold padClause
  by_cases hlt : k < 2 * c.length
  · have hj : k / 2 < c.length := by omega
    rw [List.getElem?_append_left (by rw [length_flatMap_slotBits]; exact hlt)]
    obtain ⟨he, ho⟩ := getElem?_flatMap_slotBits c (k / 2) hj
    by_cases hp : k % 2 = 0
    · have hk' : k = 2 * (k / 2) := by omega
      rw [show (c.flatMap slotBits)[k]? = some (c[k / 2]? == some (some true)) by
        conv_lhs => rw [hk']
        exact he]
      simp [hp]
    · have hk' : k = 2 * (k / 2) + 1 := by omega
      rw [show (c.flatMap slotBits)[k]? = some (c[k / 2]? == some (some false)) by
        conv_lhs => rw [hk']
        exact ho]
      simp [hp]
  · rw [List.getElem?_append_right (by rw [length_flatMap_slotBits]; omega)]
    rw [List.getElem?_replicate]
    have hge : c.length ≤ k / 2 := by omega
    have hnone : c[k / 2]? = none := List.getElem?_eq_none hge
    simp only [hnone, reduceCtorEq, iff_false]
    split_ifs <;> simp

theorem getD_paddedBits {n : ℕ} {φ : CNF} (hφ : ∀ c ∈ φ, c.length ≤ n)
    {i k : ℕ} (hi : i < φ.length) (hk : k < 2 * n) :
    (paddedBits n φ).getD (i * (2 * n) + k) false = true ↔
      (φ[i])[k / 2]? = some (some (decide (k % 2 = 0))) := by
  induction φ generalizing i with
  | nil => simp at hi
  | cons c φ ih =>
    have hc : c.length ≤ n := hφ c (List.mem_cons_self ..)
    have hlen : (padClause n c).length = 2 * n := length_padClause hc
    cases i with
    | zero =>
      simp only [paddedBits, List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using getD_padClause n c k
    | succ i =>
      have hi' : i < φ.length := by simpa using hi
      have hidx : (i + 1) * (2 * n) + k = (padClause n c).length + (i * (2 * n) + k) := by
        rw [hlen]; ring
      rw [paddedBits, List.flatMap_cons, List.getD_eq_getElem?_getD, hidx,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simpa [paddedBits, List.getD_eq_getElem?_getD] using
        ih (fun d hd => hφ d (List.mem_cons_of_mem _ hd)) hi'

/-! ### Vertex numbering and edge-list assembly -/

/- Starting vertex index of variable gadget `j`. -/
abbrev varBase (j : ℕ) : ℕ := j * varV

/- Starting vertex index of tile `(i, c)` in a grid with `2 * n` columns. -/
abbrev tileBase (n i c : ℕ) : ℕ := n * varV + (i * (2 * n) + c) * tileV

/- Total number of vertices in an `m × (2n)` grid instance. -/
abbrev totalVerts (m n : ℕ) : ℕ := n * varV + m * (2 * n) * tileV

/- Total dominating-set budget (number of witness neighborhoods) in an `m × (2n)` grid instance. -/
abbrev totalK (m n : ℕ) : ℕ := n * varK + m * (2 * n) * tileK

/- Shift every endpoint of an edge list by `base`. -/
def shiftEdges (base : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.map fun e => (base + e.1, base + e.2)

/- Edges emitted for variable gadget `j`, in the reversed order prepended onto the edge stack. -/
def varBlockEdges (n j : ℕ) : List (ℕ × ℕ) :=
  let vb := varBase j
  let r0 := n * varV + 2 * j * tileV
  (vb + vNegOut, r0 + tileV + tInV) ::
    (vb + vPosOut, r0 + tInV) ::
    (shiftEdges vb varEdges).reverse

/- Edges emitted for tile `(i, c)` with OR-gate flag `isOr`, in stack-prepend order. -/
def tileBlockEdges (m n i c : ℕ) (isOr : Bool) : List (ℕ × ℕ) :=
  let tb := tileBase n i c
  let up := tileBase n (i + 1) c
  let e0 := (shiftEdges tb tileBaseEdges).reverse
  let e1 := if isOr then (tb + tileOrEdge.1, tb + tileOrEdge.2) :: e0 else e0
  let e2 := if c + 1 < 2 * n then
      (tb + tOutH, tb + tileV + tInH) ::
        (tb + tileRightEdge.1, tb + tileRightEdge.2) :: e1
    else e1
  if i + 1 < m then (tb + tOutV, up + tInV) :: e2 else e2

/- Prepend variable blocks `0, 1, ..., k - 1` onto `acc`. -/
def varLoopEdges (n : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | j + 1, acc => varBlockEdges n j ++ varLoopEdges n j acc

/- Prepend `rem` tiles of row `i` starting at column `c`, reading one flag bit per tile. -/
def rowLoopEdges (m n i : ℕ) :
    ℕ → ℕ → List Bool → List (ℕ × ℕ) → List (ℕ × ℕ) × List Bool
  | _, 0, bits, acc => (acc, bits)
  | c, rem + 1, bits, acc =>
    rowLoopEdges m n i (c + 1) rem bits.tail
      (tileBlockEdges m n i c (bits.headD false) ++ acc)

/- Prepend `rem` rows starting at row `i`. -/
def gridLoopEdges (m n : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, 0, _, acc => acc
  | i, rem + 1, bits, acc =>
    let r := rowLoopEdges m n i 0 (2 * n) bits acc
    gridLoopEdges m n (i + 1) rem r.2 r.1

/- Complete edge list of an `m × (2n)` grid instance with flat tile flags `bits`. -/
def gridEdges (m n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  gridLoopEdges m n 0 m bits (varLoopEdges n n [])

/- Complete DOMINATING SET instance of an `m × (2n)` grid with flat tile flags `bits`. -/
abbrev gridInstance (m n : ℕ) (bits : List Bool) : DominatingSetInstance :=
  (totalVerts m n, gridEdges m n bits, totalK m n)

/- Fixed well-formed YES-instance used when a dense CNF formula has no clauses. -/
def trivialYesInstance : DominatingSetInstance := (1, [], 1)

theorem trivialYes_wellFormed : WellFormed trivialYesInstance := by
  unfold trivialYesInstance
  refine ⟨⟨List.nodup_nil, fun _ h => by simp at h⟩, by decide, by decide, ?_⟩
  refine ⟨⟨⟨fun _ => (0, 0), ?_⟩, fun a b _ => Fin.ext (by have := a.2; have := b.2; omega)⟩⟩
  intro a b hab
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hab

theorem trivialYes_feasible : DominatingSetFeasible trivialYesInstance := by
  unfold trivialYesInstance
  refine ⟨{(⟨0, by decide⟩ : Fin 1)}, by decide, fun v => Or.inl ?_⟩
  exact Finset.mem_singleton.mpr (Fin.ext (by have := v.2; omega))

/-! ### Membership characterization and structural invariants of `gridEdges` -/

theorem mem_tileBlockEdges_iff (m n i c : ℕ) (isOr : Bool) (e : ℕ × ℕ) :
    e ∈ tileBlockEdges m n i c isOr ↔
      (∃ e₀ ∈ tileConfigEdges isOr (decide (c + 1 < 2 * n)),
        e = (tileBase n i c + e₀.1, tileBase n i c + e₀.2)) ∨
      (c + 1 < 2 * n ∧ e = (tileBase n i c + tOutH, tileBase n i c + tileV + tInH)) ∨
      (i + 1 < m ∧ e = (tileBase n i c + tOutV, tileBase n (i + 1) c + tInV)) := by
  have h0 : ∀ x, x ∈ (shiftEdges (tileBase n i c) tileBaseEdges).reverse ↔
      ∃ e₀ ∈ tileBaseEdges, x = (tileBase n i c + e₀.1, tileBase n i c + e₀.2) := by
    intro x
    simp [shiftEdges, eq_comm]
  unfold tileBlockEdges tileConfigEdges
  dsimp only
  by_cases hi : i + 1 < m <;> by_cases hc : c + 1 < 2 * n <;> cases isOr <;>
    simp only [hi, hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, true_and, false_and, false_or,
      h0, or_and_right, exists_or, exists_eq_left] <;>
    grind

private theorem mem_varLoopEdges_iff (n k : ℕ) (acc : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ varLoopEdges n k acc ↔ (∃ j < k, e ∈ varBlockEdges n j) ∨ e ∈ acc := by
  induction k with
  | zero => simp [varLoopEdges]
  | succ k ih =>
    simp only [varLoopEdges, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩ | h)
      · exact Or.inl ⟨k, Nat.lt_succ_self k, h⟩
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · exact Or.inr h
    · rintro (⟨j, hj, h⟩ | h)
      · by_cases hjk : j = k
        · subst hjk; exact Or.inl h
        · exact Or.inr (Or.inl ⟨j, by omega, h⟩)
      · exact Or.inr (Or.inr h)

private theorem rowLoopEdges_spec (m n i c rem : ℕ) (bits : List Bool) (acc : List (ℕ × ℕ)) :
    (rowLoopEdges m n i c rem bits acc).2 = bits.drop rem ∧
    ∀ e, e ∈ (rowLoopEdges m n i c rem bits acc).1 ↔
      (∃ t < rem, e ∈ tileBlockEdges m n i (c + t) (bits.getD t false)) ∨ e ∈ acc := by
  induction rem generalizing c bits acc with
  | zero => simp [rowLoopEdges]
  | succ rem ih =>
    obtain ⟨hd, hm⟩ := ih (c + 1) bits.tail (tileBlockEdges m n i c (bits.headD false) ++ acc)
    refine ⟨?_, fun e => ?_⟩
    · rw [rowLoopEdges, hd]; cases bits <;> simp
    · rw [rowLoopEdges, hm, List.mem_append]
      constructor
      · rintro (⟨t, ht, he⟩ | he | he)
        · refine Or.inl ⟨t + 1, by omega, ?_⟩
          have hget : bits.tail.getD t false = bits.getD (t + 1) false := by
            cases bits <;> simp
          rw [show c + (t + 1) = c + 1 + t by omega, ← hget]
          exact he
        · refine Or.inl ⟨0, by omega, ?_⟩
          rw [Nat.add_zero]
          have hhd : bits.headD false = bits.getD 0 false := by cases bits <;> rfl
          rwa [← hhd]
        · exact Or.inr he
      · rintro (⟨t, ht, he⟩ | he)
        · cases t with
          | zero =>
            have hhd : bits.headD false = bits.getD 0 false := by cases bits <;> rfl
            rw [Nat.add_zero, ← hhd] at he
            exact Or.inr (Or.inl he)
          | succ t =>
            refine Or.inl ⟨t, by omega, ?_⟩
            have hget : bits.tail.getD t false = bits.getD (t + 1) false := by
              cases bits <;> simp
            rw [hget, show c + 1 + t = c + (t + 1) by omega]
            exact he
        · exact Or.inr (Or.inr he)

private theorem gridLoopEdges_spec (m n i rem : ℕ) (bits : List Bool) (acc : List (ℕ × ℕ))
    (e : ℕ × ℕ) :
    e ∈ gridLoopEdges m n i rem bits acc ↔
      (∃ r < rem, ∃ c < 2 * n,
        e ∈ tileBlockEdges m n (i + r) c (bits.getD (r * (2 * n) + c) false)) ∨ e ∈ acc := by
  induction rem generalizing i bits acc with
  | zero => simp [gridLoopEdges]
  | succ rem ih =>
    rw [gridLoopEdges, ih]
    obtain ⟨hd, hm⟩ := rowLoopEdges_spec m n i 0 (2 * n) bits acc
    rw [hd, hm]
    constructor
    · rintro (⟨r, hr, c, hc, he⟩ | ⟨c, hc, he⟩ | he)
      · refine Or.inl ⟨r + 1, by omega, c, hc, ?_⟩
        have hget : (bits.drop (2 * n)).getD (r * (2 * n) + c) false =
            bits.getD ((r + 1) * (2 * n) + c) false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
          congr 2; ring
        rw [show i + (r + 1) = i + 1 + r by omega, ← hget]
        exact he
      · refine Or.inl ⟨0, by omega, c, hc, ?_⟩
        simpa using he
      · exact Or.inr he
    · rintro (⟨r, hr, c, hc, he⟩ | he)
      · cases r with
        | zero => exact Or.inr (Or.inl ⟨c, hc, by simpa using he⟩)
        | succ r =>
          refine Or.inl ⟨r, by omega, c, hc, ?_⟩
          have hget : (bits.drop (2 * n)).getD (r * (2 * n) + c) false =
              bits.getD ((r + 1) * (2 * n) + c) false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
            congr 2; ring
          rw [hget, show i + 1 + r = i + (r + 1) by omega]
          exact he
      · exact Or.inr (Or.inr he)

theorem mem_gridEdges_iff (m n : ℕ) (bits : List Bool) (e : ℕ × ℕ) :
    e ∈ gridEdges m n bits ↔
      (∃ j < n, e ∈ varBlockEdges n j) ∨
      (∃ i < m, ∃ c < 2 * n,
        e ∈ tileBlockEdges m n i c (bits.getD (i * (2 * n) + c) false)) := by
  rw [gridEdges, gridLoopEdges_spec, mem_varLoopEdges_iff]
  simp only [Nat.zero_add, List.not_mem_nil, or_false]
  exact or_comm

theorem varBlockEdges_bounds {m n j : ℕ} (hm : 0 < m) (hj : j < n) {e : ℕ × ℕ}
    (he : e ∈ varBlockEdges n j) :
    varBase j ≤ e.1 ∧ e.1 < varBase (j + 1) ∧ e.1 < e.2 ∧ e.2 < totalVerts m n := by
  simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at he
  have hrow : 2 * j + 2 ≤ m * (2 * n) := by
    have : 2 * n ≤ m * (2 * n) := Nat.le_mul_of_pos_left _ hm
    omega
  have hj1 : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
  rcases he with rfl | rfl | ⟨e₀, he₀, rfl⟩
  · have hmul : (2 * j + 2) * tileV ≤ m * (2 * n) * tileV := Nat.mul_le_mul_right _ hrow
    dsimp only [varBase, totalVerts, varV, tileV, vNegOut, tInV] at hj1 hmul ⊢
    omega
  · have hmul : (2 * j + 1) * tileV ≤ m * (2 * n) * tileV := Nat.mul_le_mul_right _ (by omega)
    dsimp only [varBase, totalVerts, varV, tileV, vPosOut, tInV] at hj1 hmul ⊢
    omega
  · obtain ⟨h1, h2, -⟩ := varEdges_valid e₀ he₀
    dsimp only [varBase, totalVerts, varV] at hj1 h2 ⊢
    omega

theorem mem_tileAllEdges_of_config {isOr hasRight : Bool} {e₀ : ℕ × ℕ}
    (h : e₀ ∈ tileConfigEdges isOr hasRight) : e₀ ∈ tileAllEdges := by
  unfold tileConfigEdges at h
  unfold tileAllEdges
  cases isOr <;> cases hasRight <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> tauto

theorem tileBlockEdges_bounds {m n i c : ℕ} (hi : i < m) (hc : c < 2 * n) (isOr : Bool)
    {e : ℕ × ℕ} (he : e ∈ tileBlockEdges m n i c isOr) :
    tileBase n i c ≤ e.1 ∧ e.1 < tileBase n i c + tileV ∧
      e.1 < e.2 ∧ e.2 < totalVerts m n := by
  have htb_next : tileBase n i c + tileV ≤ totalVerts m n := by
    have hidx : i * (2 * n) + c + 1 ≤ m * (2 * n) := by
      have : (i + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right _ hi
      nlinarith
    have hmul : (i * (2 * n) + c + 1) * tileV ≤ m * (2 * n) * tileV := Nat.mul_le_mul_right _ hidx
    dsimp only [tileBase, totalVerts]
    linarith
  rcases (mem_tileBlockEdges_iff m n i c isOr e).mp he with
    ⟨e₀, he₀, rfl⟩ | ⟨hcn, rfl⟩ | ⟨him, rfl⟩
  · obtain ⟨h1, h2, -⟩ := tileAllEdges_valid e₀ (mem_tileAllEdges_of_config he₀)
    dsimp only [tileV] at h2 htb_next ⊢
    omega
  · have hidx : i * (2 * n) + c + 2 ≤ m * (2 * n) := by
      have : (i + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right _ hi
      nlinarith
    have hmul : (i * (2 * n) + c + 2) * tileV ≤ m * (2 * n) * tileV := Nat.mul_le_mul_right _ hidx
    dsimp only [tileBase, totalVerts, tileV, tOutH, tInH] at hmul ⊢
    omega
  · have hidx : (i + 1) * (2 * n) + c + 1 ≤ m * (2 * n) := by
      have : (i + 2) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hmul : ((i + 1) * (2 * n) + c + 1) * tileV ≤ m * (2 * n) * tileV :=
      Nat.mul_le_mul_right _ hidx
    have hstep : tileBase n i c + tileV ≤ tileBase n (i + 1) c := by
      dsimp only [tileBase]
      have : i * (2 * n) + c + 1 ≤ (i + 1) * (2 * n) + c := by nlinarith
      nlinarith
    dsimp only [tileBase, totalVerts, tileV, tOutV, tInV] at hmul hstep ⊢
    omega

theorem gridEdges_bounds {m n : ℕ} (hm : 0 < m) (bits : List Bool) {e : ℕ × ℕ}
    (he : e ∈ gridEdges m n bits) :
    e.1 < e.2 ∧ e.2 < totalVerts m n := by
  rcases (mem_gridEdges_iff m n bits e).mp he with ⟨j, hj, h⟩ | ⟨i, hi, c, hc, h⟩
  · obtain ⟨-, -, h1, h2⟩ := varBlockEdges_bounds hm hj h
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, h1, h2⟩ := tileBlockEdges_bounds hi hc _ h
    exact ⟨h1, h2⟩

private theorem shiftEdges_nodup (base : ℕ) {es : List (ℕ × ℕ)} (h : es.Nodup) :
    (shiftEdges base es).Nodup := by
  refine h.map ?_
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (by omega) (by omega)

private theorem varBlockEdges_nodup {n j : ℕ} (hj : j < n) :
    (varBlockEdges n j).Nodup := by
  have hsh : ((shiftEdges (varBase j) varEdges).reverse).Nodup :=
    List.nodup_reverse.mpr (shiftEdges_nodup _ varEdges_nodup)
  have hlt : ∀ e ∈ (shiftEdges (varBase j) varEdges).reverse, e.2 < n * varV := by
    intro e he
    simp only [List.mem_reverse, shiftEdges, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    obtain ⟨-, h2, -⟩ := varEdges_valid e₀ he₀
    have hj1 : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
    dsimp only [varBase, varV] at hj1 h2 ⊢
    omega
  simp only [varBlockEdges, List.nodup_cons, List.mem_cons, not_or]
  refine ⟨⟨?_, fun h => by have := hlt _ h; dsimp only at this; omega⟩,
    fun h => by have := hlt _ h; dsimp only at this; omega, hsh⟩
  intro h
  simp only [Prod.mk.injEq] at h
  dsimp only [vNegOut, vPosOut] at h
  omega

private theorem tileBlockEdges_nodup {m n i c : ℕ} (hn : 0 < n) (isOr : Bool) :
    (tileBlockEdges m n i c isOr).Nodup := by
  set tb := tileBase n i c
  set up := tileBase n (i + 1) c
  have hbase_nd : ((shiftEdges tb tileBaseEdges).reverse).Nodup :=
    List.nodup_reverse.mpr (shiftEdges_nodup _ (List.nodup_append.mp tileAllEdges_nodup).1)
  have hbase_lt : ∀ e ∈ (shiftEdges tb tileBaseEdges).reverse, e.2 < tb + tileV := by
    intro e he
    simp only [List.mem_reverse, shiftEdges, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    obtain ⟨-, h2, -⟩ := tileAllEdges_valid e₀ (List.mem_append_left _ he₀)
    dsimp only; omega
  have hor_not : (tb + tileOrEdge.1, tb + tileOrEdge.2) ∉
      (shiftEdges tb tileBaseEdges).reverse := by
    intro h
    simp only [List.mem_reverse, shiftEdges, List.mem_map] at h
    obtain ⟨e₀, he₀, heq⟩ := h
    have he₀' : e₀ = tileOrEdge := by
      simp only [Prod.mk.injEq, tileOrEdge] at heq ⊢; exact Prod.ext (by omega) (by omega)
    subst he₀'
    exact (List.nodup_append.mp tileAllEdges_nodup).2.2 tileOrEdge he₀ tileOrEdge (by simp) rfl
  have hrt_not : (tb + tileRightEdge.1, tb + tileRightEdge.2) ∉
      (shiftEdges tb tileBaseEdges).reverse := by
    intro h
    simp only [List.mem_reverse, shiftEdges, List.mem_map] at h
    obtain ⟨e₀, he₀, heq⟩ := h
    have he₀' : e₀ = tileRightEdge := by
      simp only [Prod.mk.injEq, tileRightEdge] at heq ⊢; exact Prod.ext (by omega) (by omega)
    subst he₀'
    exact (List.nodup_append.mp tileAllEdges_nodup).2.2 tileRightEdge he₀ tileRightEdge
      (by simp) rfl
  have hup_ge : tb + 2 * tileV ≤ up := by
    dsimp only [tb, up, tileBase, tileV]
    nlinarith
  let e1 := if isOr then (tb + tileOrEdge.1, tb + tileOrEdge.2) ::
      (shiftEdges tb tileBaseEdges).reverse
    else (shiftEdges tb tileBaseEdges).reverse
  have he1_nd : e1.Nodup := by
    dsimp only [e1]; cases isOr
    · exact hbase_nd
    · exact List.nodup_cons.mpr ⟨hor_not, hbase_nd⟩
  have he1_lt : ∀ e ∈ e1, e.2 < tb + tileV := by
    intro e he; dsimp only [e1] at he; cases isOr
    · exact hbase_lt e he
    · simp only [↓reduceIte, List.mem_cons] at he
      rcases he with rfl | he
      · dsimp only [tileOrEdge, tileV]; omega
      · exact hbase_lt e he
  have hrt_not_e1 : (tb + tileRightEdge.1, tb + tileRightEdge.2) ∉ e1 := by
    dsimp only [e1]; cases isOr
    · exact hrt_not
    · simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, not_or]
      exact ⟨by omega, hrt_not⟩
  let e2 := if c + 1 < 2 * n then
      (tb + tOutH, tb + tileV + tInH) :: (tb + tileRightEdge.1, tb + tileRightEdge.2) :: e1
    else e1
  have he2_nd : e2.Nodup := by
    dsimp only [e2]; split_ifs
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hrt_not_e1, he1_nd⟩⟩
      simp only [List.mem_cons, Prod.mk.injEq, not_or]
      exact ⟨by dsimp only [tOutH, tileRightEdge]; omega,
        fun hmem => by have := he1_lt _ hmem; dsimp only [tileV, tInH] at this; omega⟩
    · exact he1_nd
  have he2_lt : ∀ e ∈ e2, e.2 < tb + 2 * tileV := by
    intro e he; dsimp only [e2] at he; split_ifs at he
    · simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · dsimp only [tileV, tInH]; omega
      · dsimp only [tileRightEdge, tileV]; omega
      · have := he1_lt e he; omega
    · have := he1_lt e he; omega
  change (if i + 1 < m then (tb + tOutV, up + tInV) :: e2 else e2).Nodup
  split_ifs
  · refine List.nodup_cons.mpr ⟨fun hmem => ?_, he2_nd⟩
    have := he2_lt _ hmem
    dsimp only at this
    omega
  · exact he2_nd

theorem gridEdges_nodup {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (gridEdges m n bits).Nodup := by
  have hvar : ∀ k ≤ n, (varLoopEdges n k []).Nodup := by
    intro k hk
    induction k with
    | zero => exact List.nodup_nil
    | succ k ih =>
      rw [varLoopEdges, List.nodup_append]
      refine ⟨varBlockEdges_nodup (by omega), ih (by omega), fun a ha b hb hab => ?_⟩
      subst hab
      rw [mem_varLoopEdges_iff] at hb
      rcases hb with ⟨j, hj, hb⟩ | hb
      · have h1 := varBlockEdges_bounds hm (by omega : k < n) ha
        have h2 := varBlockEdges_bounds hm (by omega : j < n) hb
        have hle : (j + 1) * varV ≤ k * varV := Nat.mul_le_mul_right _ hj
        dsimp only [varBase] at h1 h2
        omega
      · simp at hb
  have hrow : ∀ i < m, ∀ c rem bits acc, c + rem ≤ 2 * n → acc.Nodup →
      (∀ e ∈ acc, e.1 < tileBase n i c) →
      (rowLoopEdges m n i c rem bits acc).1.Nodup ∧
      ∀ e ∈ (rowLoopEdges m n i c rem bits acc).1, e.1 < tileBase n i (c + rem) := by
    intro i hi c rem
    induction rem generalizing c with
    | zero =>
      intro bits acc _ hnd hlt
      exact ⟨hnd, by simpa [rowLoopEdges] using hlt⟩
    | succ rem ih =>
      intro bits acc hcr hnd hlt
      have hnd' : (tileBlockEdges m n i c (bits.headD false) ++ acc).Nodup := by
        rw [List.nodup_append]
        refine ⟨tileBlockEdges_nodup hn _, hnd, fun a ha b hb hab => ?_⟩
        subst hab
        have h1 := tileBlockEdges_bounds hi (by omega : c < 2 * n) _ ha
        have h2 := hlt a hb
        omega
      have hlt' : ∀ e ∈ tileBlockEdges m n i c (bits.headD false) ++ acc,
          e.1 < tileBase n i (c + 1) := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he | he
        · have h1 := tileBlockEdges_bounds hi (by omega : c < 2 * n) _ he
          dsimp only [tileBase] at h1 ⊢
          linarith
        · have h2 := hlt e he
          dsimp only [tileBase] at h2 ⊢
          linarith
      have hres := ih (c + 1) bits.tail _ (by omega) hnd' hlt'
      simpa [rowLoopEdges, show c + 1 + rem = c + (rem + 1) by omega] using hres
  have hgrid : ∀ i rem bits acc, i + rem ≤ m → acc.Nodup →
      (∀ e ∈ acc, e.1 < tileBase n i 0) →
      (gridLoopEdges m n i rem bits acc).Nodup := by
    intro i rem
    induction rem generalizing i with
    | zero => intro _ _ _ hnd _; exact hnd
    | succ rem ih =>
      intro bits acc hir hnd hlt
      rw [gridLoopEdges]
      obtain ⟨hnd1, hlt1⟩ := hrow i (by omega) 0 (2 * n) bits acc (by omega) hnd hlt
      refine ih (i + 1) _ _ (by omega) hnd1 (fun e he => ?_)
      have h := hlt1 e he
      have heq : tileBase n i (0 + 2 * n) = tileBase n (i + 1) 0 := by
        dsimp only [tileBase]; ring
      rwa [heq] at h
  refine hgrid 0 m bits (varLoopEdges n n []) (by omega) (hvar n le_rfl) (fun e he => ?_)
  rw [mem_varLoopEdges_iff] at he
  rcases he with ⟨j, hj, he⟩ | he
  · have h := varBlockEdges_bounds hm hj he
    have hle : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
    dsimp only [varBase, tileBase] at h ⊢
    omega
  · simp at he

/-! ### Grid embedding into `SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ` -/

/- Integer grid coordinate of vertex `v` in a grid with `2 * n` columns. -/
def gridCoord (n v : ℕ) : ℤ × ℤ :=
  if v < n * varV then
    let j := v / varV
    let r := v % varV
    let p := varCoord r
    (2 * (tileW : ℤ) * j + p.1, p.2)
  else
    let t := (v - n * varV) / tileV
    let r := (v - n * varV) % tileV
    let i := t / (2 * n)
    let c := t % (2 * n)
    let p := tileCoord r
    ((tileW : ℤ) * c + p.1, (tileH : ℤ) * i + p.2)

private theorem gridCoord_varBase (n j r : ℕ) (hj : j < n) (hr : r < varV) :
    gridCoord n (varBase j + r) =
      (2 * (tileW : ℤ) * j + (varCoord r).1, (varCoord r).2) := by
  have hlt : varBase j + r < n * varV := by
    have hj1 : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
    dsimp only [varBase, varV] at hj1 hr ⊢
    omega
  have hdiv : (varBase j + r) / varV = j := by
    rw [varBase, Nat.mul_comm j varV, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr,
      Nat.add_zero]
  have hmod : (varBase j + r) % varV = r := by
    rw [varBase, Nat.mul_comm j varV, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [gridCoord, hlt, ↓reduceIte, hdiv, hmod]

private theorem gridCoord_tileBase (n i c r : ℕ) (hc : c < 2 * n) (hr : r < tileV) :
    gridCoord n (tileBase n i c + r) =
      ((tileW : ℤ) * c + (tileCoord r).1, (tileH : ℤ) * i + (tileCoord r).2) := by
  have hge : ¬ (tileBase n i c + r < n * varV) := by dsimp only [tileBase]; omega
  have hsub : tileBase n i c + r - n * varV = (i * (2 * n) + c) * tileV + r := by
    dsimp only [tileBase]; omega
  have hdiv : ((i * (2 * n) + c) * tileV + r) / tileV = i * (2 * n) + c := by
    rw [Nat.mul_comm _ tileV, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : ((i * (2 * n) + c) * tileV + r) % tileV = r := by
    rw [Nat.mul_comm _ tileV, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have h2n : 0 < 2 * n := by omega
  have hdiv2 : (i * (2 * n) + c) / (2 * n) = i := by
    rw [Nat.mul_comm i (2 * n), Nat.mul_add_div h2n, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod2 : (i * (2 * n) + c) % (2 * n) = c := by
    rw [Nat.mul_comm i (2 * n), Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  simp only [gridCoord, hge, ↓reduceIte, hsub, hdiv, hmod, hdiv2, hmod2]

theorem gridCoord_injective (n : ℕ) : Function.Injective (gridCoord n) := by
  intro u v huv
  by_cases hu : u < n * varV <;> by_cases hv : v < n * varV
  · simp only [gridCoord, hu, hv, ↓reduceIte, Prod.mk.injEq] at huv
    have hbu := varCoord_bounds ⟨u % varV, Nat.mod_lt u (by decide)⟩
    have hbv := varCoord_bounds ⟨v % varV, Nat.mod_lt v (by decide)⟩
    dsimp only [tileW] at huv hbu hbv
    have hj : u / varV = v / varV := by omega
    have hx : (varCoord (u % varV)).1 = (varCoord (v % varV)).1 := by omega
    have hr := varCoord_inj (r₁ := ⟨u % varV, Nat.mod_lt u (by decide)⟩)
      (r₂ := ⟨v % varV, Nat.mod_lt v (by decide)⟩) (Prod.ext hx huv.2)
    have hmod : u % varV = v % varV := congrArg Fin.val hr
    have hu' := Nat.div_add_mod u varV
    have hv' := Nat.div_add_mod v varV
    rw [hj, hmod] at hu'
    omega
  · simp only [gridCoord, hu, hv, ↓reduceIte, Prod.mk.injEq] at huv
    have hbu := varCoord_bounds ⟨u % varV, Nat.mod_lt u (by decide)⟩
    have hbv := tileCoord_bounds ⟨(v - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    have hnn : (0 : ℤ) ≤ (((v - n * varV) / tileV) / (2 * n) : ℕ) := Int.natCast_nonneg _
    dsimp only [tileH] at huv hbu hbv
    omega
  · simp only [gridCoord, hu, hv, ↓reduceIte, Prod.mk.injEq] at huv
    have hbu := tileCoord_bounds ⟨(u - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    have hbv := varCoord_bounds ⟨v % varV, Nat.mod_lt v (by decide)⟩
    have hnn : (0 : ℤ) ≤ (((u - n * varV) / tileV) / (2 * n) : ℕ) := Int.natCast_nonneg _
    dsimp only [tileH] at huv hbu hbv
    omega
  · simp only [gridCoord, hu, hv, ↓reduceIte, Prod.mk.injEq] at huv
    set tu := (u - n * varV) / tileV
    set tv := (v - n * varV) / tileV
    set ru := (u - n * varV) % tileV
    set rv := (v - n * varV) % tileV
    have hbu := tileCoord_bounds ⟨ru, Nat.mod_lt _ (by decide)⟩
    have hbv := tileCoord_bounds ⟨rv, Nat.mod_lt _ (by decide)⟩
    dsimp only [tileW, tileH] at huv hbu hbv
    have hc : tu % (2 * n) = tv % (2 * n) := by omega
    have hi : tu / (2 * n) = tv / (2 * n) := by omega
    have hx : (tileCoord ru).1 = (tileCoord rv).1 := by omega
    have hy : (tileCoord ru).2 = (tileCoord rv).2 := by omega
    have hr := tileCoord_inj (r₁ := ⟨ru, Nat.mod_lt _ (by decide)⟩)
      (r₂ := ⟨rv, Nat.mod_lt _ (by decide)⟩) (Prod.ext hx hy)
    have hrm : ru = rv := congrArg Fin.val hr
    have ht : tu = tv := by
      have htu := Nat.div_add_mod tu (2 * n)
      have htv := Nat.div_add_mod tv (2 * n)
      rw [hi, hc] at htu
      omega
    have hu' := Nat.div_add_mod (u - n * varV) tileV
    have hv' := Nat.div_add_mod (v - n * varV) tileV
    have hsub : u - n * varV = v - n * varV := by
      change tileV * tu + ru = u - n * varV at hu'
      change tileV * tv + rv = v - n * varV at hv'
      rw [ht, hrm] at hu'
      omega
    omega

theorem gridCoord_isGridEdge {m n : ℕ} {bits : List Bool} {u v : ℕ}
    (huv : (u, v) ∈ gridEdges m n bits) :
    isGridEdge (gridCoord n u) (gridCoord n v) = true := by
  rcases (mem_gridEdges_iff m n bits (u, v)).mp huv with ⟨j, hj, h⟩ | ⟨i, hi, c, hc, h⟩
  · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at h
    rcases h with h | h | ⟨e₀, he₀, h⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [gridCoord_varBase n j vNegOut hj (by decide)]
      have htb : n * varV + 2 * j * tileV + tileV + tInV = tileBase n 0 (2 * j + 1) + tInV := by
        dsimp only [tileBase]; ring
      rw [htb, gridCoord_tileBase n 0 (2 * j + 1) tInV (by omega) (by decide)]
      simp only [varCoord_ports.2, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [gridCoord_varBase n j vPosOut hj (by decide)]
      have htb : n * varV + 2 * j * tileV + tInV = tileBase n 0 (2 * j) + tInV := by
        dsimp only [tileBase]; ring
      rw [htb, gridCoord_tileBase n 0 (2 * j) tInV (by omega) (by decide)]
      simp only [varCoord_ports.1, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, hgrid⟩ := varEdges_valid e₀ he₀
      rw [gridCoord_varBase n j e₀.1 hj (by omega), gridCoord_varBase n j e₀.2 hj h2]
      simp only [isGridEdge, decide_eq_true_eq] at hgrid ⊢
      omega
  · rcases (mem_tileBlockEdges_iff m n i c _ (u, v)).mp h with
      ⟨e₀, he₀, h⟩ | ⟨hcn, h⟩ | ⟨him, h⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, hgrid⟩ := tileAllEdges_valid e₀ (mem_tileAllEdges_of_config he₀)
      rw [gridCoord_tileBase n i c e₀.1 hc (by omega), gridCoord_tileBase n i c e₀.2 hc h2]
      simp only [isGridEdge, decide_eq_true_eq] at hgrid ⊢
      omega
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have htb : tileBase n i c + tileV + tInH = tileBase n i (c + 1) + tInH := by
        dsimp only [tileBase]; ring
      rw [htb, gridCoord_tileBase n i c tOutH hc (by decide),
        gridCoord_tileBase n i (c + 1) tInH hcn (by decide)]
      simp only [tileCoord_ports.1, tileCoord_ports.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [gridCoord_tileBase n i c tOutV hc (by decide),
        gridCoord_tileBase n (i + 1) c tInV hc (by decide)]
      simp only [tileCoord_ports.2.2.1, tileCoord_ports.2.2.2, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega

theorem gridInstance_isContained {m n : ℕ} (bits : List Bool) :
    (Graph (gridInstance m n bits)).IsContained (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ) := by
  refine ⟨⟨⟨fun v => gridCoord n v.1, ?_⟩,
    fun a b h => Fin.ext (gridCoord_injective n h)⟩⟩
  intro a b hab
  have hadj : (a.1, b.1) ∈ gridEdges m n bits ∨ (b.1, a.1) ∈ gridEdges m n bits := by
    simpa [gridInstance, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      using hab.2
  rcases hadj with h | h
  · exact gridAdj_of_isGridEdge (gridCoord_isGridEdge h)
  · exact (gridAdj_of_isGridEdge (gridCoord_isGridEdge h)).symm

theorem gridInstance_wellFormed {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    WellFormed (gridInstance m n bits) := by
  refine ⟨⟨gridEdges_nodup hm hn bits, fun e he => ?_⟩, ?_, ?_,
    gridInstance_isContained bits⟩
  · obtain ⟨h1, h2⟩ := gridEdges_bounds hm bits he
    dsimp only [gridInstance]
    refine ⟨by omega, h2, by omega, fun hrev => ?_⟩
    obtain ⟨h3, -⟩ := gridEdges_bounds hm bits hrev
    dsimp only at h3
    omega
  · have : 0 < n * varK := Nat.mul_pos hn (by decide)
    dsimp only [gridInstance, totalK]
    omega
  · have h1 : n * varK ≤ n * varV := Nat.mul_le_mul_left _ (by decide)
    have h2 : m * (2 * n) * tileK ≤ m * (2 * n) * tileV := Nat.mul_le_mul_left _ (by decide)
    dsimp only [gridInstance, totalK, totalVerts]
    omega

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
