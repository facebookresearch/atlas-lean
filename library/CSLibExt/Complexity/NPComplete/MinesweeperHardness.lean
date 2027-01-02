/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinesweeperDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# SAT reduces to MINESWEEPER CONSISTENCY

This module proves `satDec_polyManyOneRed_minesweeper`: SAT (`Cslib.CookLevin.satDec`) reduces to
Minesweeper consistency (`minesweeperDec`) by a polynomial-time many-one reduction. The theorem
`minesweeper_mem_NP` in `CSLibExt.Complexity.NPComplete.MinesweeperMemNP` proves membership in
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding

/-! ### Clues and placements -/

-- The number of mines of the placement `x` around the cell `(r + 1, c + 1)`.
private def around (x : ℕ → ℕ → Bool) (r c : ℕ) : ℕ :=
  (x r c).toNat + (x r (c + 1)).toNat + (x r (c + 2)).toNat + (x (r + 1) c).toNat +
    (x (r + 1) (c + 2)).toNat + (x (r + 2) c).toNat + (x (r + 2) (c + 1)).toNat +
    (x (r + 2) (c + 2)).toNat

-- No clue of the board lies in row `0` or column `0`. The triple `(r, c, k)` stands for the clue
-- `k` at the cell `(r + 1, c + 1)`, so that its neighbours need no subtraction.
private abbrev Clues := List (ℕ × ℕ × ℕ)

private def shift (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1 + 1, t.2.1 + 1, t.2.2)

private def Obeys (x : ℕ → ℕ → Bool) (t : ℕ × ℕ × ℕ) : Prop :=
  x (t.1 + 1) (t.2.1 + 1) = false ∧ around x t.1 t.2.1 = t.2.2

private instance instDecidableObeys (x : ℕ → ℕ → Bool) (t : ℕ × ℕ × ℕ) : Decidable (Obeys x t) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem length_filter_near {mines : List (ℕ × ℕ)} (hd : mines.Nodup) (r c : ℕ) :
    (mines.filter fun m => decide (m.1 ≤ r + 1 + 1) && decide (r + 1 ≤ m.1 + 1) &&
      decide (m.2 ≤ c + 1 + 1) && decide (c + 1 ≤ m.2 + 1) && !(m == (r + 1, c + 1))).length =
      around (fun r c => decide ((r, c) ∈ mines)) r c := by
  let near := [(r, c), (r, c + 1), (r, c + 2), (r + 1, c), (r + 1, c + 2), (r + 2, c),
    (r + 2, c + 1), (r + 2, c + 2)]
  have hp : (mines.filter fun m => decide (m.1 ≤ r + 1 + 1) && decide (r + 1 ≤ m.1 + 1) &&
      decide (m.2 ≤ c + 1 + 1) && decide (c + 1 ≤ m.2 + 1) && !(m == (r + 1, c + 1))).Perm
      (near.filter fun p => decide (p ∈ mines)) := by
    refine (List.perm_ext_iff_of_nodup (hd.filter _) (List.Nodup.filter _ (by simp [near]))).2 ?_
    rintro ⟨a, b⟩
    simp only [near, List.mem_filter, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_and]
    constructor
    · rintro ⟨hm, h⟩
      exact ⟨by omega, hm⟩
    · rintro ⟨h, hm⟩
      exact ⟨hm, by omega⟩
  rw [hp.length_eq, ← List.countP_eq_length_filter]
  simp only [near, List.countP_cons, List.countP_nil, around, Bool.toNat, Bool.cond_eq_ite]
  omega

private theorem feasible_iff (R C : ℕ) (ts : Clues) :
    MinesweeperFeasible (R, C, ts.map shift) ↔
      ∃ x : ℕ → ℕ → Bool, (∀ r c, x r c = true → r < R ∧ c < C) ∧ ∀ t ∈ ts, Obeys x t := by
  constructor
  · rintro ⟨mines, hd, hb, h⟩
    refine ⟨fun r c => decide ((r, c) ∈ mines), fun r c hx => hb _ (by simpa using hx),
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := h (shift t) (List.mem_map_of_mem ht)
    exact ⟨by simpa [shift] using h₁, (length_filter_near hd _ _).symm.trans h₂⟩
  · rintro ⟨x, hb, h⟩
    let mines := ((List.range R).product (List.range C)).filter fun p => x p.1 p.2
    have hm (r c : ℕ) : (r, c) ∈ mines ↔ x r c = true := by
      simp only [mines, List.mem_filter, List.pair_mem_product, List.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hb r c h, h⟩⟩
    have hx : (fun r c => decide ((r, c) ∈ mines)) = x := by
      funext r c
      simp [hm]
    have hd : mines.Nodup := (List.nodup_range.product List.nodup_range).filter _
    refine ⟨mines, hd, fun m hmem => hb _ _ ((hm _ _).1 hmem), fun u hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    obtain ⟨h₁, h₂⟩ := h t ht
    rw [← hx] at h₂
    exact ⟨by simp [shift, hm, h₁], (length_filter_near hd _ _).trans h₂⟩

/-! ### The tiles -/

-- The board is a rectangle of tiles, one row of tiles for each clause and one column of tiles for
-- each variable, and one more column in which every slot is absent. A tile has rows `0` to `7` and
-- columns `0` to `7`, and shares its border cells with the tiles next to it. The value `v` of the
-- variable enters at `(0, 4)` and leaves at `(7, 4)`. The state `s` of the clause, which says
-- whether one of the literals met so far is true, enters at `(4, 0)` and leaves, updated to `s'`,
-- at `(4, 7)`. The clues depend on whether the variable is absent from the clause, occurs in it, or
-- occurs negated; a dot is a cell without a clue:
--
--         absent              positive            negative
--     0 1 2 3 4 5 6 7     0 1 2 3 4 5 6 7     0 1 2 3 4 5 6 7
--   0 . . . . v . . .     . . . . v . . .     . . . . v . . .
--   1 . . 0 1 1 . . .     . . 0 1 1 . . .     . . 0 1 1 . . .
--   2 . . . . . . 0 .     . . . . . 1 . .     . . . . . 2 . .
--   3 . . 1 2 2 . . .     . . 1 2 2 . . .     . . 1 2 2 . 2 .
--   4 s 1 . . . . . s'    s 1 . . . . . s'    s 1 . . . . 2 s'
--   5 . 1 . 2 . . 1 .     . 1 . 2 . . 1 .     . 1 . 2 . 4 . .
--   6 . 0 0 1 . . . .     . 0 0 1 . . . .     . 0 0 1 . . . .
--   7 . . . . v . . .     . . . . v . . .     . . . . v . . .
private def common : Clues :=
  [(0, 1, 0), (0, 2, 1), (0, 3, 1), (2, 1, 1), (2, 2, 2), (2, 3, 2), (3, 0, 1), (4, 0, 1),
    (4, 2, 2), (5, 0, 0), (5, 1, 0), (5, 2, 1)]

private def tile : Option Bool → Clues
  | none => common ++ [(1, 5, 0), (4, 5, 1)]
  | some true => common ++ [(1, 4, 1), (4, 5, 1)]
  | some false => common ++ [(1, 4, 2), (2, 5, 2), (3, 5, 2), (4, 4, 4)]

-- The mines of a tile for the slot `o`, the value `v` and the state `s`.
private def fill (o : Option Bool) (v s : Bool) : List (List Bool) :=
  let p := o == some true
  let n := o == some false
  let e := false
  [[e, e, e, e, v, e, e, e],
   [e, e, e, e, e, e, n && (v || !s), e],
   [e, e, e, e, !v, e, n && (v || s), e],
   [e, e, e, e, e, p && v && !s, p && v && s, e],
   [s, e, !s, s, v, !s && !(p && v), e, s || o == some v],
   [e, e, e, e, !v, e, n && (v || s), e],
   [e, e, e, e, e, n, n && (!v || s), e],
   [e, e, e, e, v, e, e, e]]

private def cell (o : Option Bool) (v s : Bool) (a b : ℕ) : Bool :=
  ((fill o v s).getD a []).getD b false

private theorem tile_bound : ∀ o, ∀ t ∈ tile o, t.1 ≤ 5 ∧ t.2.1 ≤ 5 ∧ t.2.2 ≤ 8 := by
  decide

private theorem obeys_cell : ∀ o v s, ∀ t ∈ tile o, Obeys (cell o v s) t := by
  decide

-- Two more clues, in the first and in the last tile of a row, fix the state there: it is false
-- where the row starts and true where it ends.
private theorem obeys_first : ∀ o v, Obeys (cell o v false) (3, 2, 2) := by
  decide

private theorem obeys_last : ∀ v, Obeys (cell none v true) (3, 4, 1) := by
  decide

-- Every placement that obeys the clues of a tile passes the value of the variable on, and passes
-- the state on as true only if it was true or the slot holds. The two clues above lie on the cells
-- `(4, 3)` and `(4, 5)`, which show the state.
private theorem tile_sound {o : Option Bool} {x : ℕ → ℕ → Bool} (h : ∀ t ∈ tile o, Obeys x t) :
    x 7 4 = x 0 4 ∧ x 4 3 = x 4 0 ∧ (x 4 7 = true → x 4 0 = true ∨ o = some (x 0 4)) ∧
      (o = none → x 4 5 = !x 4 0) := by
  have key : (x 7 4).toNat = (x 0 4).toNat ∧ (x 4 3).toNat = (x 4 0).toNat ∧
      (x 4 7).toNat ≤ (x 4 0).toNat + (o == some (x 0 4)).toNat ∧
      (o = none → (x 4 5).toNat + (x 4 0).toNat = 1) := by
    have hb (r c : ℕ) := Bool.toNat_le (x r c)
    have hp : (some true == some (x 0 4)).toNat = (x 0 4).toNat := by cases x 0 4 <;> rfl
    have hn : (some false == some (x 0 4)).toNat + (x 0 4).toNat = 1 := by
      cases x 0 4 <;> rfl
    rcases o with _ | _ | _ <;>
    · simp only [tile, common, Obeys, around, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        Nat.reduceAdd, Nat.add_eq_zero_iff, Bool.toNat_eq_zero] at h
      grind
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key
  have eq : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  have le : ∀ a b c : Bool, a.toNat ≤ b.toNat + c.toNat → a = true → b = true ∨ c = true := by
    decide
  have ne : ∀ a b : Bool, a.toNat + b.toNat = 1 → a = !b := by decide
  exact ⟨eq _ _ h₁, eq _ _ h₂, by simpa using le _ _ _ h₃, fun ho => ne _ _ (h₄ ho)⟩

/-! ### The board -/

-- The clue `t` of the tile in row `i` and column `j`, at its place on the board.
private def place (i j : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (7 * i + t.1, 7 * j + t.2.1, t.2.2)

-- The clues of the row of tiles of the clause `c`, with the tiles `0` to `k`.
private def rowClues (k i : ℕ) (c : Clause) : Clues :=
  place i 0 (3, 2, 2) :: place i k (3, 4, 1) ::
    (List.range (k + 1)).flatMap fun j => (tile (c.getD j none)).map (place i j)

private def clues (k : ℕ) (φ : CNF) : Clues :=
  (List.range φ.length).flatMap fun i => rowClues k i (φ.getD i [])

private def board (k : ℕ) (φ : CNF) : MinesweeperInstance :=
  (7 * φ.length + 1, 7 * (k + 1) + 1, (clues k φ).map shift)

private theorem mem_clues {k : ℕ} {φ : CNF} {t : ℕ × ℕ × ℕ} :
    t ∈ clues k φ ↔ ∃ i c, φ[i]? = some c ∧
      (t = place i 0 (3, 2, 2) ∨ t = place i k (3, 4, 1) ∨
        ∃ j ≤ k, ∃ u ∈ tile (c.getD j none), place i j u = t) := by
  simp only [clues, List.mem_flatMap, List.mem_range, rowClues, List.mem_cons, List.mem_map,
    Nat.lt_succ_iff]
  refine exists_congr fun i => ⟨fun ⟨hi, h⟩ => ⟨φ[i], List.getElem?_eq_getElem hi, ?_⟩, ?_⟩
  · rwa [List.getD_eq_getElem _ _ hi] at h
  · rintro ⟨c, hi, h⟩
    refine ⟨(List.getElem?_eq_some_iff.1 hi).1, ?_⟩
    rwa [List.getD_eq_getElem?_getD, hi]

private theorem board_wellFormed (k : ℕ) (φ : CNF) : WellFormed (board k φ) := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  obtain ⟨i, c, hi, h⟩ := mem_clues.1 ht
  have hi := (List.getElem?_eq_some_iff.1 hi).1
  simp only [board, shift]
  rcases h with rfl | rfl | ⟨j, hj, t', ht', rfl⟩
  · simp only [place]
    omega
  · simp only [place]
    omega
  · have := tile_bound _ t' ht'
    simp only [place]
    omega

private theorem obeys_place (x : ℕ → ℕ → Bool) (i j : ℕ) (t : ℕ × ℕ × ℕ) :
    Obeys x (place i j t) ↔ Obeys (fun a b => x (7 * i + a) (7 * j + b)) t := Iff.rfl

private theorem Obeys.congr {x y : ℕ → ℕ → Bool} {t : ℕ × ℕ × ℕ} (ht : Obeys y t)
    (h₁ : t.1 ≤ 5) (h₂ : t.2.1 ≤ 5) (h : ∀ a ≤ 7, ∀ b ≤ 7, x a b = y a b) : Obeys x t := by
  obtain ⟨h₃, h₄⟩ := ht
  refine ⟨(h _ (by omega) _ (by omega)).trans h₃, ?_⟩
  rw [← h₄]
  simp only [around]
  rw [h _ (by omega) _ (by omega), h _ (by omega) _ (by omega), h _ (by omega) _ (by omega),
    h _ (by omega) _ (by omega), h _ (by omega) _ (by omega), h _ (by omega) _ (by omega),
    h _ (by omega) _ (by omega), h _ (by omega) _ (by omega)]

/-! ### From a placement to an assignment -/

private theorem sat_of_obeys {k : ℕ} {φ : CNF} (hk : ∀ c ∈ φ, c.length ≤ k) {x : ℕ → ℕ → Bool}
    (h : ∀ t ∈ clues k φ, Obeys x t) : ∃ a, cnfSat φ a := by
  have hT {i : ℕ} {c : Clause} (hi : φ[i]? = some c) {j : ℕ} (hj : j ≤ k) :=
    tile_sound (o := c.getD j none) (x := fun a b => x (7 * i + a) (7 * j + b)) fun t ht =>
      (obeys_place x i j t).1 (h _ (mem_clues.2 ⟨i, c, hi, Or.inr (Or.inr ⟨j, hj, t, ht, rfl⟩)⟩))
  have hV (j : ℕ) (hj : j ≤ k) : ∀ i ≤ φ.length, x (7 * i) (7 * j + 4) = x 0 (7 * j + 4) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (hT (List.getElem?_eq_getElem hi) hj).1.trans (ih (by omega))
  refine ⟨(List.range k).map fun j => x 0 (7 * j + 4), fun c hc => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
  have hi' := (List.getElem?_eq_some_iff.1 hi).1
  suffices hj : ∃ j, c.getD j none = some (x 0 (7 * j + 4)) by
    obtain ⟨j, hj⟩ := hj
    have hj' : c[j]? = some (some (x 0 (7 * j + 4))) := by
      rw [List.getD_eq_getElem?_getD] at hj
      cases hc : c[j]? <;> simp_all
    have hjc := (List.getElem?_eq_some_iff.1 hj').1
    exact ⟨j, _, hj', by simp [hjc.trans_le (hk c hc)]⟩
  by_contra hne
  push Not at hne
  -- The state stays false along the row of tiles.
  have hS : ∀ j ≤ k, x (7 * i + 4) (7 * j) = false := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (hT hi hj).2.1.symm.trans (h _ (mem_clues.2 ⟨i, c, hi, Or.inl rfl⟩)).1
    | succ j ih =>
      intro hj
      by_contra hs
      rcases (hT hi (show j ≤ k by omega)).2.2.1 (Bool.eq_true_of_not_eq_false hs) with h₁ | h₁
      · exact Bool.false_ne_true ((ih (by omega)).symm.trans h₁)
      · exact hne j (h₁.trans (congrArg some (hV j (by omega) i hi'.le)))
  have h₁ := (h _ (mem_clues.2 ⟨i, c, hi, Or.inr (Or.inl rfl)⟩)).1
  have h₂ := (hT hi le_rfl).2.2.2 (List.getD_eq_default _ _ (hk c hc))
  exact Bool.false_ne_true ((h₁.symm.trans h₂).trans (congrArg not (hS k le_rfl)))

/-! ### From an assignment to a placement -/

-- Whether one of the first `j` slots of the clause `c` holds under the assignment `v`.
private def before (v : ℕ → Bool) (c : Clause) (j : ℕ) : Bool :=
  (List.range j).any fun j => c.getD j none == some (v j)

private def mine (φ : CNF) (v : ℕ → Bool) (r c : ℕ) : Bool :=
  cell ((φ.getD (r / 7) []).getD (c / 7) none) (v (c / 7)) (before v (φ.getD (r / 7) []) (c / 7))
    (r % 7) (c % 7)

-- The tiles agree on the cells that they share.
private theorem mine_eq (φ : CNF) (v : ℕ → Bool) (i j : ℕ) {a b : ℕ} (ha : a ≤ 7) (hb : b ≤ 7) :
    mine φ v (7 * i + a) (7 * j + b) =
      cell ((φ.getD i []).getD j none) (v j) (before v (φ.getD i []) j) a b := by
  have hd {i a : ℕ} (ha : a < 7) : (7 * i + a) / 7 = i ∧ (7 * i + a) % 7 = a := by omega
  have hd' (i : ℕ) : (7 * i + 7) / 7 = i + 1 ∧ (7 * i + 7) % 7 = 0 := by omega
  have hs (c : Clause) : before v c (j + 1) = (before v c j || c.getD j none == some (v j)) := by
    simp [before, List.range_succ]
  rcases Nat.lt_or_ge a 7 with ha' | ha' <;> rcases Nat.lt_or_ge b 7 with hb' | hb'
  · rw [mine, (hd ha').1, (hd ha').2, (hd hb').1, (hd hb').2]
  · obtain rfl : b = 7 := by omega
    rw [mine, (hd ha').1, (hd ha').2, (hd' j).1, (hd' j).2, hs]
    interval_cases a <;> rfl
  · obtain rfl : a = 7 := by omega
    rw [mine, (hd' i).1, (hd' i).2, (hd hb').1, (hd hb').2]
    rfl
  · obtain rfl : a = 7 := by omega
    obtain rfl : b = 7 := by omega
    rw [mine, (hd' i).1, (hd' i).2, (hd' j).1, (hd' j).2]
    rfl

private theorem obeys_of_sat {k : ℕ} {φ : CNF} (hk : ∀ c ∈ φ, c.length ≤ k)
    (hφ : ∃ a, cnfSat φ a) :
    ∃ x : ℕ → ℕ → Bool, (∀ r c, x r c = true → r < 7 * φ.length + 1 ∧ c < 7 * (k + 1) + 1) ∧
      ∀ t ∈ clues k φ, Obeys x t := by
  obtain ⟨a, ha⟩ := hφ
  let v (j : ℕ) : Bool := a.getD j false
  let x (r c : ℕ) : Bool :=
    mine φ v r c && (decide (r < 7 * φ.length + 1) && decide (c < 7 * (k + 1) + 1))
  refine ⟨x, fun r c h => ?_, fun t ht => ?_⟩
  · simp only [x, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨i, c, hi, h⟩ := mem_clues.1 ht
  have hi' := (List.getElem?_eq_some_iff.1 hi).1
  have hc : φ.getD i [] = c := by simp [List.getD_eq_getElem?_getD, hi]
  have hcφ : c ∈ φ := List.mem_iff_getElem?.2 ⟨i, hi⟩
  have key (j : ℕ) (hj : j ≤ k) (t : ℕ × ℕ × ℕ) (h₁ : t.1 ≤ 5) (h₂ : t.2.1 ≤ 5)
      (h₃ : Obeys (cell (c.getD j none) (v j) (before v c j)) t) : Obeys x (place i j t) := by
    refine (obeys_place x i j t).2 (h₃.congr h₁ h₂ fun a ha b hb => ?_)
    simp only [x]
    rw [mine_eq φ v i j ha hb, hc, decide_eq_true (show 7 * i + a < 7 * φ.length + 1 by omega),
      decide_eq_true (show 7 * j + b < 7 * (k + 1) + 1 by omega), Bool.and_self, Bool.and_true]
  rcases h with rfl | rfl | ⟨j, hj, u, hu, rfl⟩
  · exact key 0 (Nat.zero_le k) _ (by decide) (by decide) (obeys_first _ _)
  · refine key k le_rfl _ (by decide) (by decide) ?_
    obtain ⟨j, b, hj, hb⟩ := ha c hcφ
    have hjk := (List.getElem?_eq_some_iff.1 hj).1.trans_le (hk c hcφ)
    have hs : before v c k = true := by
      simp only [before, List.any_eq_true, List.mem_range]
      exact ⟨j, hjk, by simp [v, List.getD_eq_getElem?_getD, hj, hb]⟩
    rw [hs, List.getD_eq_default _ _ (hk c hcφ)]
    exact obeys_last _
  · have hu' := tile_bound _ u hu
    exact key j hj u hu'.1 hu'.2.1 (obeys_cell _ _ _ u hu)

private theorem board_feasible_iff {k : ℕ} {φ : CNF} (hk : ∀ c ∈ φ, c.length ≤ k) :
    MinesweeperFeasible (board k φ) ↔ ∃ a, cnfSat φ a := by
  rw [board, feasible_iff]
  exact ⟨fun ⟨_, _, h⟩ => sat_of_obeys hk h, obeys_of_sat hk⟩

/-! ### Polynomial time -/

open PolyRaw (comp pair fst snd const natAdd natMul natSub natDiv)
open FrameLoop (firstFrame afterFrame frameAt)
open DominatingSetPartialGrid.Construction (paddedBits length_padClause getD_paddedBits)
open DominatingSetPartialGrid.PadDense (padDense isPolyTime_padDense decodeCNF_clause_length_le)

-- The number of columns of the padded formula, which bounds the lengths of the clauses of `w`.
private def width (w : List Bool) : ℕ := w.length / 2

private theorem length_le_width (w : List Bool) : ∀ c ∈ decodeCNF w, c.length ≤ width w :=
  decodeCNF_clause_length_le w

-- For a formula with at least one clause, `padDense w` starts with `header w` bits, which hold the
-- numbers of columns and of clauses in unary. Two bits for each clause and column follow: whether
-- the slot holds the variable, and whether it holds its negation.
private def header (w : List Bool) : ℕ := width w + 2 + (decodeCNF w).length

private theorem padDense_eq {w : List Bool} (h : decodeCNF w ≠ []) : ∃ u : List Bool,
    u.length = header w ∧ padDense w = u ++ paddedBits (width w) (decodeCNF w) := by
  refine ⟨List.replicate (width w) true ++ false ::
    (List.replicate (decodeCNF w).length true ++ [false]), ?_, ?_⟩
  · simp [header]
    omega
  · simp [padDense, width, h]

private theorem length_paddedBits {n : ℕ} {φ : CNF} (h : ∀ c ∈ φ, c.length ≤ n) :
    (paddedBits n φ).length = φ.length * (2 * n) := by
  rw [paddedBits, List.length_flatMap, List.map_congr_left fun c hc => length_padClause (h c hc)]
  simp

-- The length of `padDense w` determines the number of clauses.
private theorem clauses_eq (w : List Bool) :
    ((padDense w).length - (width w + 2)) / (2 * width w + 1) = (decodeCNF w).length := by
  by_cases h : decodeCNF w = []
  · simp [padDense, h]
  · obtain ⟨u, hu, hw⟩ := padDense_eq h
    rw [hw, List.length_append, hu, length_paddedBits (length_le_width w), header]
    refine Nat.div_eq_of_eq_mul_left (by omega) ?_
    rw [Nat.mul_add_one]
    omega

-- The clues of the tile in row `i` and column `j`, read off from the padded formula.
private def readTile (w : List Bool) (i j : ℕ) : Clues :=
  let bit (b : ℕ) := (padDense w).getD (header w + (i * (2 * width w) + (2 * j + b))) false
  if decide (j < width w) && bit 0 then tile (some true)
  else if decide (j < width w) && bit 1 then tile (some false)
  else tile none

private theorem readTile_eq {w : List Bool} {i : ℕ} (hi : i < (decodeCNF w).length) (j : ℕ) :
    readTile w i j = tile (((decodeCNF w).getD i []).getD j none) := by
  have hk := length_le_width w
  rw [List.getD_eq_getElem _ _ hi]
  set c := (decodeCNF w)[i]
  by_cases hj : j < width w
  · obtain ⟨u, hu, hw⟩ := padDense_eq (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi))
    have hbit (b : ℕ) (hb : b < 2) :
        (padDense w).getD (header w + (i * (2 * width w) + (2 * j + b))) false = true ↔
          c[j]? = some (some (decide (b = 0))) := by
      rw [hw, ← hu, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        getD_paddedBits hk hi (by omega), show (2 * j + b) / 2 = j by omega,
        show (2 * j + b) % 2 = b by omega]
    simp only [readTile, hj, decide_true, Bool.true_and, hbit 0 (by omega), hbit 1 (by omega)]
    rw [List.getD_eq_getElem?_getD]
    rcases c[j]? with _ | _ | _ | _ <;> simp
  · rw [List.getD_eq_default _ _ ((hk c (List.getElem_mem hi)).trans (not_lt.1 hj))]
    simp [readTile, hj]

private def readRow (w : List Bool) (i : ℕ) : Clues :=
  place i 0 (3, 2, 2) :: place i (width w) (3, 4, 1) ::
    (List.range (width w + 1)).flatMap fun j => (readTile w i j).map (place i j)

private theorem clues_eq (w : List Bool) :
    (List.range (decodeCNF w).length).flatMap (readRow w) = clues (width w) (decodeCNF w) :=
  List.flatMap_congr fun i hi => by
    rw [readRow, rowClues, List.flatMap_congr fun j _ => by
      rw [readTile_eq (List.mem_range.1 hi) j]]

private theorem polyBit {α : Type} [BitstringEncoding α] {l : α → List Bool} {t : α → ℕ}
    (hl : PolyRaw l) (ht : PolyRaw t) : PolyRaw fun a => (l a).getD (t a) false := by
  have h : PolyRaw fun p : List Bool × ℕ => p.1.getD p.2 false := by
    refine ⟨fun x => [(frameAt (afterFrame x) (firstFrame x)).headD false],
      FrameLoop.polyBit (FrameLoop.polyHead (FrameLoop.polyFrameAt FrameLoop.polyAfterFrame
        FrameLoop.polyFirstFrame)), fun ⟨l, t⟩ => ?_⟩
    have hb : undelimitBlocks (bitEncode l) = some (l.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    simp only [PolyRaw.encode_pair, FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit,
      PolyRaw.encode_nat, frameAt, hb, decode_encodeNat, PolyRaw.encode_bool,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[t]? <;> rfl
  exact comp (pair hl ht) h

private theorem polyPlace {α : Type} [BitstringEncoding α] {i j : α → ℕ} {t : α → ℕ × ℕ × ℕ}
    (hi : PolyRaw i) (hj : PolyRaw j) (ht : PolyRaw t) :
    PolyRaw fun a => place (i a) (j a) (t a) :=
  pair (natAdd (natMul (const 7) hi) (comp ht fst))
    (pair (natAdd (natMul (const 7) hj) (comp (comp ht snd) fst)) (comp (comp ht snd) snd))

private theorem polyWidth : PolyRaw width := natDiv PolyRaw.length (const 2)

private theorem polyPadDense : PolyRaw padDense := PolyRaw.of_bits isPolyTime_padDense

private theorem polyClauses : PolyRaw fun w => (decodeCNF w).length :=
  (natDiv (natSub (comp polyPadDense PolyRaw.length) (natAdd polyWidth (const 2)))
    (natAdd (natMul (const 2) polyWidth) (const 1))).congr clauses_eq

private theorem polyHeader : PolyRaw header := natAdd (natAdd polyWidth (const 2)) polyClauses

private theorem polyReadTile :
    PolyRaw fun q : (List Bool × ℕ) × ℕ => readTile q.1.1 q.1.2 q.2 := by
  have hw : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.1 := comp fst fst
  have hi : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.2 := comp fst snd
  have hn : PolyRaw fun q : (List Bool × ℕ) × ℕ => width q.1.1 := comp hw polyWidth
  have hb (b : ℕ) : PolyRaw fun q : (List Bool × ℕ) × ℕ => decide (q.2 < width q.1.1) &&
      (padDense q.1.1).getD (header q.1.1 + (q.1.2 * (2 * width q.1.1) + (2 * q.2 + b))) false :=
    PolyRaw.boolOp Bool.and (comp (pair snd hn) PolyRaw.natLt)
      (polyBit (comp hw polyPadDense) (natAdd (comp hw polyHeader) (natAdd (natMul hi
        (natMul (const 2) hn)) (natAdd (natMul (const 2) snd) (const b)))))
  exact PolyRaw.ite (hb 0) (const _) (PolyRaw.ite (hb 1) (const _) (const _))

private theorem polyReadRow : PolyRaw fun p : List Bool × ℕ => readRow p.1 p.2 := by
  have hr : PolyRaw fun w : List Bool => List.range (width w + 1) :=
    PolyRaw.range (g := fun w => width w + 1) (comp polyWidth PolyRaw.succ) (Polynomial.X + 1)
      fun w => by
        have := PolyRaw.length_le_encode_list w
        simp only [width, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        omega
  have hp : PolyRaw fun r : ((List Bool × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => place r.1.1.2 r.1.2 r.2 :=
    polyPlace (comp (comp fst fst) snd) (comp fst snd) snd
  have ht : PolyRaw fun q : (List Bool × ℕ) × ℕ =>
      (readTile q.1.1 q.1.2 q.2).map (place q.1.2 q.2) :=
    PolyRaw.listMap (h := fun q : (List Bool × ℕ) × ℕ => readTile q.1.1 q.1.2 q.2)
      (f := fun q t => place q.1.2 q.2 t) polyReadTile hp
  have h₁ : PolyRaw fun p : List Bool × ℕ => place p.2 0 (3, 2, 2) :=
    polyPlace snd (const 0) (const (3, 2, 2))
  have h₂ : PolyRaw fun p : List Bool × ℕ => place p.2 (width p.1) (3, 4, 1) :=
    polyPlace snd (comp fst polyWidth) (const (3, 4, 1))
  have h₃ : PolyRaw fun p : List Bool × ℕ => (List.range (width p.1 + 1)).flatMap fun j =>
      (readTile p.1 p.2 j).map (place p.2 j) :=
    PolyRaw.listFlatMap (h := fun p : List Bool × ℕ => List.range (width p.1 + 1))
      (f := fun p j => (readTile p.1 p.2 j).map (place p.2 j))
      (comp (g := fun w => List.range (width w + 1)) fst hr) ht
  exact PolyRaw.cons h₁ (PolyRaw.cons h₂ h₃)

private theorem polyBoard : PolyRaw fun w : List Bool => board (width w) (decodeCNF w) := by
  have hr : PolyRaw fun w : List Bool => List.range (decodeCNF w).length := by
    obtain ⟨p, hp⟩ := IsPolyTime.length_bound isPolyTime_padDense
    refine PolyRaw.range polyClauses p fun w => ?_
    rw [← clauses_eq]
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans
      ((hp w).trans (TM2Composition.eval_mono p (PolyRaw.length_le_encode_list w)))
  have hclues : PolyRaw fun w : List Bool => clues (width w) (decodeCNF w) :=
    (PolyRaw.listFlatMap (f := readRow) hr polyReadRow).congr clues_eq
  have hshift : PolyRaw shift :=
    pair (comp fst PolyRaw.succ) (pair (comp (comp snd fst) PolyRaw.succ) (comp snd snd))
  exact pair (natAdd (natMul (const 7) polyClauses) (const 1))
    (pair (natAdd (natMul (const 7) (comp polyWidth PolyRaw.succ)) (const 1))
      (PolyRaw.listMap (f := fun _ t => shift t) hclues (comp snd hshift)))

/-! ### The reduction -/

private def reduce (w : List Bool) : List Bool := bitEncode (board (width w) (decodeCNF w))

private theorem polyReduce : IsPolyTime reduce :=
  polyBoard.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) : denseSatDec w = minesweeperDec (reduce w) := by
  simp only [reduce, minesweeperDec, bitDecode_bitEncode, denseSatDec]
  exact decide_eq_decide.mpr ((board_feasible_iff (length_le_width w)).symm.trans
    (and_iff_right (board_wellFormed _ _)).symm)

/-- **SAT reduces to MINESWEEPER CONSISTENCY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: R. Kaye, "Minesweeper is NP-complete" (2000). -/
public theorem satDec_polyManyOneRed_minesweeper :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minesweeperDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
