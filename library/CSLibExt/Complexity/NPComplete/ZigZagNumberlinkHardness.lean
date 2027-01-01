/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ZigZagNumberlinkDefs
import CSLibExt.Complexity.NPComplete.BkVPGRecognitionDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases

/-!
# A polynomial-time reduction from SAT to Zig-Zag Numberlink

We use the dense CNF encoding and its existing padding machine. Each variable has two columns,
one per polarity. The first row makes at most one column per variable available. The next rows
carry clause signals to the right only when an available column matches a literal. A final row
of blank gates absorbs the vertical signals.

A grid edge grants access to one of its two tiles. A fixed five-by-five array implements a
crossing by allowing its center to request a corner, which must receive both adjacent signals.
Each small tile becomes a ten-by-ten board with a six-by-six interior and a two-cell frame.
Adjacent tiles share four blank squares. At least one of the facing terminal pairs must cover
some of these squares, so at most one can enter its tile. Conversely the pair not entering its
tile can cover the whole chamber. The outside of the board has half chambers.

The local search enumerates simple paths in the interior. Two implications with opposite
answers on fuel exhaustion are enough to check the finite tables in the kernel.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink

open Cslib.Complexity Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan
open BkVPGRecognition renaming GridAdj → near

private abbrev Lines := ℕ → ℕ → Prop

private structure Ports where
  north : Prop
  east : Prop
  south : Prop
  west : Prop

-- A true edge grants the tile below or to its right, depending on its orientation.
private def grants (v h : Lines) (i j : ℕ) : Ports :=
  ⟨v i j, ¬ h i (j + 1), ¬ v (i + 1) j, h i j⟩

private def Tiled {α : Type} (ok : α → Ports → Prop) (r c : ℕ) (a : ℕ → ℕ → α) : Prop :=
  ∃ v h : Lines, (∀ j < c, ¬ v 0 j ∧ v r j) ∧ (∀ i < r, ¬ h i 0 ∧ h i c) ∧
    ∀ i < r, ∀ j < c, ok (a i j) (grants v h i j)

private inductive Gate where
  | pos | neg | pass | join | blank
  deriving DecidableEq

private def rule : Gate → Ports → Prop
  | .pos, p => p.south ∨ p.east ∨ (p.north ∧ p.west)
  | .neg, p => p.south ∨ p.west ∨ (p.north ∧ p.east)
  | .pass, p => (p.north ∨ p.south) ∧ (p.west ∨ p.east)
  | .join, p => (p.north ∨ p.south) ∧ (p.west ∨ p.east ∨ p.north)
  | .blank, _ => True

private def gate (m n : ℕ) (bits : List Bool) (i j : ℕ) : Gate :=
  if i = 0 then if j % 2 = 0 then .pos else .neg
  else if i = m + 1 then .blank
  else if bits.getD ((i - 1) * (2 * n) + j) false then .join else .pass

-- Columns 2j and 2j + 1 represent the positive and negative literals of variable j.
private def literal (a : ℕ → Bool) (j : ℕ) : Prop := a (j / 2) = decide (j % 2 = 0)

private def hits (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ a : ℕ → Bool, ∀ i < m, ∃ j < 2 * n, literal a j ∧ bits.getD (i * (2 * n) + j) false

private theorem hits_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    hits φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun i : Fin n => a i), fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hjl, hjb⟩ := ha i hi
    refine ⟨j / 2, _, (getD_paddedBits hφ hi hj).mp hjb, ?_⟩
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
    exact congrArg some hjl
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    have hc := List.getElem_mem (l := φ) hi
    obtain ⟨j, b, hj, hb⟩ := ha _ hc
    have hjn := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose (hφ _ hc)
    cases b
    · refine ⟨2 * j + 1, by omega, ?_, (getD_paddedBits hφ hi (by omega)).mpr ?_⟩ <;>
        simp [literal, List.getD_eq_getElem?_getD, show (2 * j + 1) / 2 = j by omega,
          show (2 * j + 1) % 2 = 1 by omega, hb, hj]
    · refine ⟨2 * j, by omega, ?_, (getD_paddedBits hφ hi (by omega)).mpr ?_⟩ <;>
        simp [literal, List.getD_eq_getElem?_getD, hb, hj]

private theorem tile_of_hits {m n : ℕ} {b : List Bool} (hn : 0 < n) (ha : hits m n b) :
    Tiled rule (m + 2) (2 * n) (gate m n b) := by
  obtain ⟨a, ha⟩ := ha
  let v : Lines := fun i j => 0 < i ∧ (i = m + 2 ∨ literal a j)
  let h : Lines := fun i j => j = 2 * n ∨ if i = 0 then j % 2 = 1 ∧ a (j / 2) = false
    else ∃ k < j, literal a k ∧ b.getD ((i - 1) * (2 * n) + k) false
  refine ⟨v, h, fun j _ => by simp [v], fun i _ => by simp [h, hn.ne'], ?_⟩
  intro i hi j hj
  by_cases h0 : i = 0
  · subst i
    by_cases he : j % 2 = 0
    · simp only [gate, ite_true, he, rule, grants, v, h, literal, decide_true]
      have he' : j + 1 ≠ 2 * n := by omega
      rw [show (j + 1) / 2 = j / 2 by omega]
      cases a (j / 2) <;> simp [he']
    · simp only [gate, ite_true, ite_eq_right he, rule, grants, v, h, literal, decide_eq_false he]
      have : j % 2 = 1 := by omega
      cases a (j / 2) <;> simp [this]
  by_cases hl : i = m + 1
  · simp [gate, hl, rule]
  have hv : (grants v h i j).north ∨ (grants v h i j).south := by
    simp [grants, v, hl, show 0 < i by omega, show i ≠ m + 2 by omega, em]
  have hh (he : h i (j + 1)) : h i j ∨ (v i j ∧ b.getD ((i - 1) * (2 * n) + j) false) := by
    simp only [h, ite_eq_right h0] at he ⊢
    have hit : ∃ k < j + 1, literal a k ∧ b.getD ((i - 1) * (2 * n) + k) false := by
      rcases he with he | he
      · rw [he]; exact ha (i - 1) (by omega)
      · exact he
    obtain ⟨k, hk, hak, hbk⟩ := hit
    by_cases heq : k = j
    · subst k; exact .inr ⟨⟨by omega, .inr hak⟩, hbk⟩
    · exact .inl (.inr ⟨k, by omega, hak, hbk⟩)
  simp only [gate, ite_eq_right h0, ite_eq_right hl]
  split <;> refine ⟨hv, ?_⟩ <;> simp only [grants] <;> grind

private theorem hits_of_tile {m n : ℕ} {b : List Bool} (ht : Tiled rule (m + 2) (2 * n)
    (gate m n b)) : hits m n b := by
  classical
  obtain ⟨v, h, hv, hh, hg⟩ := ht
  let a := fun j => decide (v 1 (2 * j))
  have rail (i j : ℕ) (hi : i ≤ m) (hj : j < 2 * n) (hij : v (i + 1) j) : literal a j := by
    induction i with
    | zero =>
      by_cases he : j % 2 = 0
      · simp [literal, a, he, show 2 * (j / 2) = j by omega, hij]
      · have ep := hg 0 (by omega) (j - 1) (by omega)
        have en := hg 0 (by omega) j hj
        simp only [gate, ite_true, ite_eq_right he, show (j - 1) % 2 = 0 by omega, rule, grants,
          show j - 1 + 1 = j by omega, Nat.zero_add] at ep en
        have hp0 := (hv (j - 1) (by omega)).1
        have hn0 := (hv j hj).1
        have hp : ¬v 1 (j - 1) := by tauto
        simp [literal, a, he, show 2 * (j / 2) = j - 1 by omega, hp]
    | succ i ih =>
      apply ih (by omega)
      have e := hg (i + 1) (by omega) j hj
      simp only [gate, ite_eq_right (show i + 1 ≠ 0 by omega),
        ite_eq_right (show i + 1 ≠ m + 1 by omega)] at e
      split at e <;> exact e.1.resolve_right (not_not.mpr hij)
  refine ⟨a, fun i hi => ?_⟩
  have reach (j : ℕ) (hj : j ≤ 2 * n) (he : h (i + 1) j) :
      ∃ k < j, literal a k ∧ b.getD (i * (2 * n) + k) false := by
    induction j with
    | zero => exact ((hh _ (by omega)).1 he).elim
    | succ j ih =>
      by_cases hw : h (i + 1) j
      · obtain ⟨k, hk, ha⟩ := ih (by omega) hw
        exact ⟨k, by omega, ha⟩
      have e := hg (i + 1) (by omega) j (by omega)
      simp only [gate, ite_eq_right (show i + 1 ≠ 0 by omega),
        ite_eq_right (show i + 1 ≠ m + 1 by omega),
        Nat.add_sub_cancel] at e
      split at e
      · rename_i hb
        exact ⟨j, by omega, rail i j hi.le (by omega) ((e.2.resolve_left hw).resolve_left
          (not_not.mpr he)), hb⟩
      · exact ((e.2.resolve_left hw) he).elim
  exact reach (2 * n) le_rfl (hh _ (by omega)).2

/-! ### Crossing and tapping a signal

The four corners around the central OR receive the four external signals. Each corner feeds
its two neighbors. If the center requests a neighbor, that neighbor must have both inputs,
one vertical and one horizontal. A tap lets the northern neighbor use just the north input.
The top row has no north input, so it suffices for its gates to work with that input absent.
-/

private inductive CellKind where
  | free | or4 | ne | se | sw | nw | nES | eSW | sWN | wNE | nEW | eNS | sEW | wNS
  deriving DecidableEq

private def accept : CellKind → Ports → Prop
  | .free, _ => True
  | .or4, p => p.north ∨ p.east ∨ p.south ∨ p.west
  | .ne, p => p.north ∨ p.east
  | .se, p => p.south ∨ p.east
  | .sw, p => p.south ∨ p.west
  | .nw, p => p.north ∨ p.west
  | .nES, p => p.north ∨ p.east ∧ p.south
  | .eSW, p => p.east ∨ p.south ∧ p.west
  | .sWN, p => p.south ∨ p.west ∧ p.north
  | .wNE, p => p.west ∨ p.north ∧ p.east
  | .nEW, p => p.north ∨ p.east ∧ p.west
  | .eNS, p => p.east ∨ p.north ∧ p.south
  | .sEW, p => p.south ∨ p.east ∧ p.west
  | .wNS, p => p.west ∨ p.north ∧ p.south

private def layout (g : Gate) (i j : ℕ) : CellKind :=
  if g = .blank then .free else
  match i, j with
  | 0, 1 => .se
  | 0, 2 => .nw
  | 1, 1 => .nES
  | 1, 2 => if g = .pos then .se else if g = .join then .sw else .sEW
  | 1, 3 => .eSW
  | 1, 4 => .sw
  | 2, 0 => .sw
  | 2, 1 => if g = .neg then .se else .eNS
  | 2, 2 => .or4
  | 2, 3 => if g = .neg then .sw else .wNS
  | 2, 4 => .ne
  | 3, 0 => .ne
  | 3, 1 => .wNE
  | 3, 2 => if g = .pos then .ne else .nEW
  | 3, 3 => .sWN
  | 4, 2 => .se
  | 4, 3 => .nw
  | _, _ => .free

private def rowFlow (g : Gate) (p : Ports) (i j : ℕ) : Prop :=
  match i, j with
  | 0, _ => p.north
  | 5, _ => ¬ p.south
  | 1, 1 | 2, 1 => p.north
  | 2, 2 => if g = .pos then p.east else if g = .join then p.north else p.north ∧ p.east
  | 2, 3 => p.east
  | 2, 4 => ¬ p.east
  | 3, 0 => p.west
  | 3, 1 => ¬ p.west
  | 3, 2 => ¬ (if g = .pos then p.south else p.south ∧ p.west)
  | 3, 3 | 4, 3 => ¬ p.south
  | _, _ => False

private def colFlow (g : Gate) (p : Ports) (i j : ℕ) : Prop :=
  match i, j with
  | _, 0 => p.west
  | _, 5 => ¬ p.east
  | 0, 2 => ¬ p.north
  | 1, 2 => p.north
  | 1, 3 | 1, 4 => ¬ p.east
  | 2, 2 => if g = .neg then p.west else p.north ∧ p.west
  | 2, 3 => ¬ (if g = .neg then p.south else p.east ∧ p.south)
  | 3, 1 | 3, 2 => p.west
  | 3, 3 => ¬ p.south
  | 4, 3 => p.south
  | _, _ => False

set_option maxHeartbeats 3000000 in
-- Check all 25 positions for each of the five gates.
private theorem layout_ok (g : Gate) (p : Ports) (hp : rule g p) (i j : ℕ)
    (hi : i < 5) (hj : j < 5) :
    accept (layout g i j) (grants (rowFlow g p) (colFlow g p) i j) := by
  interval_cases i <;> interval_cases j <;> cases g <;>
    simp [layout, accept, grants, rowFlow, colFlow, rule] at * <;> grind

set_option maxHeartbeats 3000000 in
-- Eliminate the internal edges of the five layouts by propositional reasoning.
private theorem layout_sound (g : Gate) (v h : Lines)
    (hv : ∀ i < 5, ∀ j < 5, accept (layout g i j) (grants v h i j)) :
    rule g ⟨v 0 2, ¬ h 2 5, ¬ v 5 2, h 2 0⟩ := by
  have a := hv 0 (by decide) 1 (by decide)
  have b := hv 0 (by decide) 2 (by decide)
  have c := hv 1 (by decide) 1 (by decide)
  have d := hv 1 (by decide) 2 (by decide)
  have e := hv 1 (by decide) 3 (by decide)
  have f := hv 1 (by decide) 4 (by decide)
  have k := hv 2 (by decide) 0 (by decide)
  have l := hv 2 (by decide) 1 (by decide)
  have mid := hv 2 (by decide) 2 (by decide)
  have m := hv 2 (by decide) 3 (by decide)
  have n := hv 2 (by decide) 4 (by decide)
  have o := hv 3 (by decide) 0 (by decide)
  have q := hv 3 (by decide) 1 (by decide)
  have r := hv 3 (by decide) 2 (by decide)
  have s := hv 3 (by decide) 3 (by decide)
  have t := hv 4 (by decide) 2 (by decide)
  have u := hv 4 (by decide) 3 (by decide)
  clear hv
  cases g <;> simp [layout, accept, grants, rule] at * <;> grind

private def expand (a : ℕ → ℕ → Gate) (i j : ℕ) : CellKind :=
  layout (a (i / 5) (j / 5)) (i % 5) (j % 5)

private theorem expand_iff (a : ℕ → ℕ → Gate) (r c : ℕ) :
    Tiled accept (5 * r) (5 * c) (expand a) ↔ Tiled rule r c a := by
  constructor
  · rintro ⟨v, h, hv, hh, hp⟩
    refine ⟨fun i j => v (5 * i) (5 * j + 2), fun i j => h (5 * i + 2) (5 * j),
      fun j hj => hv _ (by omega), fun i hi => hh _ (by omega), ?_⟩
    intro i hi j hj
    let V := fun x y => v (5 * i + x) (5 * j + y)
    let H := fun x y => h (5 * i + x) (5 * j + y)
    have hblock (x : ℕ) (hx : x < 5) (y : ℕ) (hy : y < 5) :
        accept (layout (a i j) x y) (grants V H x y) := by
      have e := hp (5 * i + x) (by omega) (5 * j + y) (by omega)
      simpa only [expand, show (5 * i + x) / 5 = i by omega, show (5 * j + y) / 5 = j by omega,
        show (5 * i + x) % 5 = x by omega, show (5 * j + y) % 5 = y by omega,
        grants, V, H, Nat.add_assoc] using e
    simpa only [grants, V, H, Nat.add_zero, Nat.mul_succ] using layout_sound (a i j) V H hblock
  · rintro ⟨v, h, hv, hh, hp⟩
    let V : Lines := fun x y => rowFlow (a (x / 5) (y / 5))
      (grants v h (x / 5) (y / 5)) (x % 5) (y % 5)
    let H : Lines := fun x y => colFlow (a (x / 5) (y / 5))
      (grants v h (x / 5) (y / 5)) (x % 5) (y % 5)
    refine ⟨V, H, ?_, ?_, ?_⟩
    · intro j hj
      simpa [V, rowFlow, grants] using hv (j / 5) (by omega)
    · intro i hi
      simpa [H, colFlow, grants] using hh (i / 5) (by omega)
    intro x hx y hy
    have e := layout_ok _ _ (hp (x / 5) (by omega) (y / 5) (by omega))
      (x % 5) (y % 5) (by omega) (by omega)
    have ve : V (x + 1) y ↔ rowFlow (a (x / 5) (y / 5)) (grants v h (x / 5) (y / 5))
        (x % 5 + 1) (y % 5) := by
      by_cases h' : x % 5 = 4
      · simp only [V, show (x + 1) / 5 = x / 5 + 1 by omega, show (x + 1) % 5 = 0 by omega,
          h', rowFlow, grants, not_not]
      · simp only [V, show (x + 1) / 5 = x / 5 by omega, show (x + 1) % 5 = x % 5 + 1 by omega]
    have he : H x (y + 1) ↔ colFlow (a (x / 5) (y / 5)) (grants v h (x / 5) (y / 5))
        (x % 5) (y % 5 + 1) := by
      by_cases h' : y % 5 = 4
      · simp only [H, show (y + 1) / 5 = y / 5 + 1 by omega, show (y + 1) % 5 = 0 by omega,
          h', colFlow, grants, not_not]
      · simp only [H, show (y + 1) / 5 = y / 5 by omega, show (y + 1) % 5 = y % 5 + 1 by omega]
    rw [grants, ve, he]
    exact e

/-! ### Paths inside a tile

A square has index `10 * row + column`. Only the inset squares occur in the search, so adding
or subtracting one cannot wrap between rows. `Cover` removes just the internal vertices of each
path. The terminal positions aren't in the initial set of available vertices.
-/

private def next (x : ℕ) := [x - 10, x - 1, x + 1, x + 10]
private def step (x y : ℕ) : Prop := y ∈ next x
private def cells (q : ℕ) : Set ℕ := {z | q.testBit z}
private def middle (w : List ℕ) : Set ℕ := {z | z ∈ w}

private def Cover : List (ℕ × ℕ) → Set ℕ → Prop
  | [], s => s = ∅
  | (x, y) :: ps, s => ∃ w : List ℕ, (x :: (w ++ [y])).IsChain step ∧ w.Nodup ∧
      middle w ⊆ s ∧ Cover ps (s \ middle w)

private theorem cover_step (x y : ℕ) (ps : List (ℕ × ℕ)) (s : Set ℕ) :
    Cover ((x, y) :: ps) s ↔ (step x y ∧ Cover ps s) ∨
      ∃ z ∈ next x, z ∈ s ∧ Cover ((z, y) :: ps) (s \ {z}) := by
  have diff (z : ℕ) (w : List ℕ) : s \ middle (z :: w) = (s \ {z}) \ middle w := by
    ext t; simp [middle]; tauto
  constructor
  · rintro ⟨w, hw, hn, hs, h⟩
    cases w with
    | nil => exact .inl ⟨by simpa using hw, by simpa [middle] using h⟩
    | cons z w =>
      rw [List.cons_append, List.isChain_cons_cons] at hw
      rw [List.nodup_cons] at hn
      exact .inr ⟨z, hw.1, hs List.mem_cons_self, w, hw.2, hn.2,
        fun t ht => ⟨hs (List.mem_cons_of_mem _ ht), fun he => hn.1 ((show t = z from he) ▸ ht)⟩,
        diff z w ▸ h⟩
  · rintro (⟨e, h⟩ | ⟨z, hz, hs, w, hw, hn, hsub, h⟩)
    · exact ⟨[], by simpa using e, by simp, by simp [middle], by simpa [middle] using h⟩
    · refine ⟨z :: w, ?_, List.nodup_cons.mpr ⟨fun hz => (hsub hz).2 rfl, hn⟩, ?_, ?_⟩
      · rw [List.cons_append, List.isChain_cons_cons]; exact ⟨hz, hw⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact (hsub ht).1
      · rw [diff]; exact h

-- Each step either closes the current path or enters a fresh square and removes it from the mask.
private def search (fallback : Bool) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => fallback
  | _ + 1, q, [] => q == 0
  | f + 1, q, (x, y) :: ps =>
      ((next x).contains y && search fallback f q ps) ||
      (next x).any fun z => q.testBit z && search fallback f (q ^^^ 2^z) ((z, y) :: ps)

private theorem cells_xor (q z : ℕ) (hz : q.testBit z = true) :
    cells (q ^^^ 2^z) = cells q \ {z} := by
  ext t
  by_cases h : t = z
  · subst t; simp [cells, Nat.testBit_xor, Nat.testBit_two_pow, hz]
  · simp [cells, Nat.testBit_xor, Nat.testBit_two_pow, h, Ne.symm h]

private theorem cells_empty (q : ℕ) : cells q = ∅ ↔ q = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have : i ∉ cells q := by simp [h]
    simpa [cells] using this
  · rintro rfl; ext; simp [cells]

private theorem search_sound (f q : ℕ) (ps : List (ℕ × ℕ)) :
    search false f q ps → Cover ps (cells q) := by
  induction f generalizing q ps with
  | zero => simp [search]
  | succ f ih =>
    cases ps with
    | nil => simp [search, Cover, cells_empty]
    | cons p ps =>
      obtain ⟨x, y⟩ := p
      simp only [search, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
        List.any_eq_true, cover_step x y]
      rintro (⟨e, h⟩ | ⟨z, hz, hq, h⟩)
      · exact .inl ⟨e, ih _ _ h⟩
      · exact .inr ⟨z, hz, hq, cells_xor q z hq ▸ ih _ _ h⟩

private theorem search_complete (f q : ℕ) (ps : List (ℕ × ℕ)) :
    Cover ps (cells q) → search true f q ps := by
  induction f generalizing q ps with
  | zero => simp [search]
  | succ f ih =>
    cases ps with
    | nil => simp [search, Cover, cells_empty]
    | cons p ps =>
      obtain ⟨x, y⟩ := p
      simp only [search, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
        List.any_eq_true, cover_step x y]
      rintro (⟨e, h⟩ | ⟨z, hz, hq, h⟩)
      · exact .inl ⟨e, ih _ _ h⟩
      · exact .inr ⟨z, hz, hq, ih _ _ (by rw [cells_xor q z hq]; exact h)⟩

/-! ### The terminal patterns

Each pair has its own label. A port is an adjacent pair in the inner frame. An enabled pair
may take an excursion into the core, or just use its direct edge. The order of the pairs
matters only for the running time of `search`.
-/

private def turnRight (x : ℕ) : ℕ := 10 * (x % 10) + (9 - x / 10)
private def rotate (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ps.map fun (x, y) => (turnRight x, turnRight y)
private def elbows : List (ℕ × ℕ) :=
  [(52, 42), (73, 74), (62, 72), (22, 23), (63, 64), (32, 46),
   (35, 45), (27, 37), (53, 43), (56, 66)]
private def sides : List (ℕ × ℕ) := [(22, 23), (42, 73), (63, 43), (32, 46), (35, 54)]
private def forks : List (ℕ × ℕ) :=
  [(27, 37), (34, 64), (26, 76), (45, 35), (53, 63), (56, 55), (43, 33)]
private def pairs : CellKind → List (ℕ × ℕ)
  | .free => [(22, 23), (24, 25), (26, 27), (32, 33), (34, 35), (36, 37),
      (42, 43), (44, 45), (46, 47), (52, 53), (54, 55), (56, 57),
      (62, 63), (64, 65), (66, 67), (72, 73), (74, 75), (76, 77)]
  | .or4 => [(33, 32), (66, 67), (27, 26), (22, 23), (63, 62), (77, 76), (72, 73), (34, 37),
      (43, 53), (46, 56), (65, 64)]
  | .ne => elbows
  | .se => rotate elbows
  | .sw => rotate (rotate elbows)
  | .nw => rotate (rotate (rotate elbows))
  | .nES => sides
  | .eSW => rotate sides
  | .sWN => rotate (rotate sides)
  | .wNE => rotate (rotate (rotate sides))
  | .eNS => forks
  | .sEW => rotate forks
  | .wNS => rotate (rotate forks)
  | .nEW => rotate (rotate (rotate forks))

private def coreMask (k : CellKind) : ℕ :=
  ((List.range 100).filter fun x => 2 ≤ x / 10 && x / 10 < 8 && 2 ≤ x % 10 && x % 10 < 8 &&
    !((pairs k).any fun (a, b) => x == a || x == b)).foldl (fun q x => q ||| 2^x) 0

-- With no mask supplied, include all four pairs in the frame.
private def portPairs (n : Bool := true) (e : Bool := true) (s : Bool := true)
    (w : Bool := true) : List (ℕ × ℕ) :=
  (if n then [(14, 15)] else []) ++ (if e then [(48, 58)] else []) ++
    (if s then [(84, 85)] else []) ++ (if w then [(41, 51)] else [])

private def enabled (k : CellKind) (n e s w : Bool) : List (ℕ × ℕ) :=
  pairs k ++ portPairs n e s w

private def wanted (k : CellKind) (n e s w : Bool) : Bool :=
  match k with
    | .free => true
    | .or4 => n || e || s || w
    | .ne => n || e
    | .se => s || e
    | .sw => s || w
    | .nw => n || w
    | .nES => n || e && s
    | .eSW => e || s && w
    | .sWN => s || w && n
    | .wNE => w || n && e
    | .nEW => n || e && w
    | .eNS => e || n && s
    | .sEW => s || e && w
    | .wNS => w || n && s

private def test (k : CellKind) (n e s w : Bool) : Bool :=
  let t := wanted k n e s w
  search (!t) 45 (coreMask k) (enabled k n e s w) == t

/-! ### The rectangular board and its numbering -/

-- Every non-port pair in the frame connects directly. Only the eight chamber squares are blank.
private def frame : List (ℕ × ℕ) :=
  [(2, 12), (3, 13), (6, 16), (7, 17), (20, 21), (30, 31), (60, 61), (70, 71),
   (92, 82), (93, 83), (96, 86), (97, 87), (29, 28), (39, 38), (69, 68), (79, 78),
   (0, 1), (10, 11), (8, 9), (18, 19), (80, 81), (90, 91), (88, 89), (98, 99)]

private def terminals (k : CellKind) : List (ℕ × ℕ) := pairs k ++ portPairs ++ frame

private def label (k : CellKind) (x : ℕ) : ℕ :=
  match (terminals k).find? (fun p => p.1 == x || p.2 == x) with
  | none => 0
  | some p => p.1 + 1

private def squareCode (c i j u : ℕ) : ℕ :=
  if u = 0 then 0 else 100 * (i * c + j) + u

private def place (a : ℕ → ℕ → CellKind) (c x y : ℕ) : ℕ :=
  squareCode c (x / 10) (y / 10) (label (a (x / 10) (y / 10)) (10 * (x % 10) + y % 10))

private def board (r c : ℕ) (a : ℕ → ℕ → CellKind) : ZigZagNumberlinkInstance :=
  (List.range (10 * r)).map fun x => (List.range (10 * c)).map (place a c x)

/-! ### Polynomial time on the padded representation -/

open FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyEncode)

private def keepRun (q b : Bool) := (q && b, if q && b then [true] else [])
private def skipRun (q b : Bool) := (q && b, if q then [] else [b])
private def firstRun : Bits → Bits := scan keepRun (fun _ => []) true
private def afterRun : Bits → Bits := scan skipRun (fun _ => []) true

private theorem runs (n : ℕ) (l : Bits) :
    firstRun (List.replicate n true ++ false :: l) = List.replicate n true ∧
    afterRun (List.replicate n true ++ false :: l) = l := by
  induction n with
  | zero =>
    change scan keepRun (fun _ => []) false l = [] ∧ scan skipRun (fun _ => []) false l = l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons b l ih =>
      change scan keepRun (fun _ => []) false l = [] ∧
        b :: scan skipRun (fun _ => []) false l = b :: l
      exact ⟨ih.1, congrArg (b :: ·) ih.2⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private def width (x : Bits) : ℕ :=
  if (firstRun x).length = 0 then 1 else (firstRun x).length
private def height (x : Bits) : ℕ := (firstRun (afterRun x)).length
private def bodyBits (x : Bits) : Bits := afterRun (afterRun x)
private def emit (x : Bits) : ZigZagNumberlinkInstance :=
  board (5 * (height x + 2)) (5 * (2 * width x))
    (expand (gate (height x) (width x) (bodyBits x)))

section
variable {α : Type} [BitstringEncoding α]

private theorem rawCase {f g u v : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun a => if f a = g a then u a else v a) :=
  (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natEq) hu hv).congr fun _ => by simp

private theorem rawBounded {f : α → ℕ} (hf : PolyRaw f) (N : ℕ) (h : ∀ a, f a < N)
    (g : ℕ → α → ℕ) (hg : ∀ i, PolyRaw (g i)) : PolyRaw (fun a => g (f a) a) := by
  suffices ∀ n, PolyRaw (fun a => if f a < n then g (f a) a else 0) from
    (this N).congr fun a => by simp [h a]
  intro n
  induction n with
  | zero => simpa using (PolyRaw.const (α := α) (0 : ℕ))
  | succ n ih =>
    refine (rawCase hf (PolyRaw.const n) (hg n) ih).congr fun a => ?_
    by_cases e : f a = n
    · simp [e]
    · simp [e, show f a < n + 1 ↔ f a < n by omega]

private theorem rawMod {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) :
    PolyRaw (fun a => f a % n) :=
  (hf.pair (PolyRaw.const n)).comp BinaryNatArith.natMod_raw

private theorem rawLabel (g : Gate) {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => label (layout g (x a / 10 % 5) (y a / 10 % 5))
      (10 * (x a % 10) + y a % 10) := by
  refine rawBounded (rawMod (hx.natDiv (PolyRaw.const 10)) 5) 5 (fun _ => by omega)
    (fun i a => label (layout g i (y a / 10 % 5)) (10 * (x a % 10) + y a % 10)) fun i => ?_
  refine rawBounded (rawMod (hy.natDiv (PolyRaw.const 10)) 5) 5 (fun _ => by omega)
    (fun j a => label (layout g i j) (10 * (x a % 10) + y a % 10)) fun j => ?_
  exact rawBounded (((PolyRaw.const 10).natMul (rawMod hx 10)).natAdd (rawMod hy 10))
    100 (fun _ => by omega) (fun k _ => label (layout g i j) k) fun _ => PolyRaw.const _

private theorem rawGate {m n x y : α → ℕ} {b : α → Bits}
    (hm : PolyRaw m) (hn : PolyRaw n) (hb : PolyRaw b) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => place (expand (gate (m a) (n a) (b a))) (5 * (2 * n a)) (x a) (y a) := by
  let i := fun a => x a / 10 / 5
  let j := fun a => y a / 10 / 5
  let f := fun a => label (expand (gate (m a) (n a) (b a)) (x a / 10) (y a / 10))
    (10 * (x a % 10) + y a % 10)
  have hr := hx.natDiv (PolyRaw.const 10)
  have hc := hy.natDiv (PolyRaw.const 10)
  have hi : PolyRaw i := hr.natDiv (PolyRaw.const 5)
  have hj : PolyRaw j := hc.natDiv (PolyRaw.const 5)
  have hf : PolyRaw f := by
    refine (rawCase hi (PolyRaw.const 0)
      (rawCase (rawMod hj 2) (PolyRaw.const 0) (rawLabel .pos hx hy) (rawLabel .neg hx hy))
      (rawCase hi (hm.natAdd (PolyRaw.const 1)) (rawLabel .blank hx hy)
        (PolyRaw.ite ((hb.pair (((hi.natSub (PolyRaw.const 1)).natMul
          ((PolyRaw.const 2).natMul hn)).natAdd hj)).comp (BinaryNatGcd.raw_getD false))
          (rawLabel .join hx hy) (rawLabel .pass hx hy)))).congr fun a => ?_
    simp only [f, expand, gate, i, j]
    split_ifs <;> rfl
  exact rawCase hf (PolyRaw.const 0) (PolyRaw.const 0) (((PolyRaw.const 100).natMul
    ((hr.natMul ((PolyRaw.const 5).natMul ((PolyRaw.const 2).natMul hn))).natAdd hc)).natAdd hf)
end

set_option maxHeartbeats 1000000 in
-- Elaborating the nested maps requires normalizing the two encoded loop bounds.
private theorem emit_poly : IsPolyTime emit := by
  have hf : PolyRaw firstRun := PolyRaw.of_bits (polyScan _ _ _)
  have hr : PolyRaw afterRun := PolyRaw.of_bits (polyScan _ _ _)
  have hl := hf.comp PolyRaw.length
  have hw : PolyRaw width := rawCase hl (PolyRaw.const 0) (PolyRaw.const 1) hl
  have hh : PolyRaw height := hr.comp hl
  have hb : PolyRaw bodyBits := hr.comp hr
  have bound (x : Bits) : (firstRun x).length ≤ x.length ∧ (afterRun x).length ≤ x.length := by
    unfold firstRun afterRun
    generalize true = q
    induction x generalizing q with
    | nil => simp [scan]
    | cons b l ih =>
      have h := ih (q && b)
      simp only [scan, List.length_append, List.length_cons]
      have h1 : (keepRun q b).2.length ≤ 1 := by cases q <;> cases b <;> decide
      have h2 : (skipRun q b).2.length ≤ 1 := by cases q <;> cases b <;> decide
      change (scan keepRun (fun _ => []) (q && b) l).length ≤ _ ∧
        (scan skipRun (fun _ => []) (q && b) l).length ≤ _ at h
      rw [show (keepRun q b).1 = (q && b) from rfl, show (skipRun q b).1 = (q && b) from rfl]
      omega
  have rowsRaw : PolyRaw (fun x => List.range (10 * (5 * (height x + 2)))) := by
    refine PolyRaw.range ((PolyRaw.const 10).natMul ((PolyRaw.const 5).natMul
      (hh.natAdd (PolyRaw.const 2)))) (Polynomial.C 50 * (Polynomial.X + Polynomial.C 2)) ?_
    intro x
    have h := (bound (afterRun x)).1.trans (bound x).2
    have := PolyRaw.length_le_encode_list x
    simp [height]; omega
  have colsRaw : PolyRaw (fun x => List.range (10 * (5 * (2 * width x)))) := by
    refine PolyRaw.range ((PolyRaw.const 10).natMul ((PolyRaw.const 5).natMul
      ((PolyRaw.const 2).natMul hw))) (Polynomial.C 100 * (Polynomial.X + 1)) ?_
    intro x
    have h := (bound x).1
    have := PolyRaw.length_le_encode_list x
    simp [width]; split <;> omega
  let cell := fun (x : Bits) (i j : ℕ) => place (expand (gate (height x) (width x) (bodyBits x)))
    (5 * (2 * width x)) i j
  apply PolyRaw.isPolyTime
  refine PolyRaw.listMap (f := fun x i => (List.range (10 * (5 * (2 * width x)))).map
    (cell x i)) rowsRaw ?_
  refine PolyRaw.listMap (f := fun p => cell p.1 p.2) (PolyRaw.fst.comp colsRaw) ?_
  have x : PolyRaw (fun p : (Bits × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  exact rawGate (x.comp hh) (x.comp hw) (x.comp hb) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

/-! ### Recovering the endpoints from a label -/

private def loc (i j z : ℕ) : ℕ × ℕ := (10 * i + z / 10, 10 * j + z % 10)
private def index (p : ℕ × ℕ) := 10 * (p.1 % 10) + p.2 % 10
private def inside (r c : ℕ) (p : ℕ × ℕ) := p.1 < 10 * r ∧ p.2 < 10 * c
private def xy (a : ℕ → ℕ → CellKind) (c : ℕ) (p : ℕ × ℕ) := place a c p.1 p.2
private def color (c i j x : ℕ) := 100 * (i * c + j) + (x + 1)

private theorem loc_index (p : ℕ × ℕ) : loc (p.1 / 10) (p.2 / 10) (index p) = p := by
  ext <;> simp only [loc, index] <;> omega

private theorem index_lt (p : ℕ × ℕ) : index p < 100 := by unfold index; omega
private theorem inside_loc {r c i j x : ℕ} (hi : i < r) (hj : j < c) (hx : x < 100) :
    inside r c (loc i j x) := by simp only [inside, loc]; omega
private theorem index_loc (i j x : ℕ) (hx : x < 100) : index (loc i j x) = x := by
  simp only [index, loc]; omega
private theorem xy_loc (a : ℕ → ℕ → CellKind) (c i j x : ℕ) (hx : x < 100) :
    xy a c (loc i j x) = squareCode c i j (label (a i j) x) := by
  change squareCode c ((10*i+x/10)/10) ((10*j+x%10)/10)
    (label (a ((10*i+x/10)/10) ((10*j+x%10)/10)) (index (loc i j x))) = _
  rw [index_loc _ _ _ hx, show (10*i+x/10)/10 = i by omega, show (10*j+x%10)/10 = j by omega]

set_option maxHeartbeats 3000000 in
-- Compute the labels at both endpoints of every pair in all orientations.
private theorem ends_valid (k : CellKind) : ∀ p ∈ terminals k,
    p.1 < 100 ∧ p.2 < 100 ∧ p.1 ≠ p.2 ∧ label k p.1 = p.1 + 1 ∧ label k p.2 = p.1 + 1 := by
  cases k <;> decide +kernel

private theorem label_some (k : CellKind) (z : ℕ) (h : label k z ≠ 0) :
    ∃ p ∈ terminals k, label k z = p.1 + 1 ∧ (z = p.1 ∨ z = p.2) := by
  unfold label at *
  split at h
  · contradiction
  · rename_i p he
    refine ⟨p, List.mem_of_find?_eq_some he, rfl, ?_⟩
    have hmem := List.find?_some he
    change (p.1 == z || p.2 == z) = true at hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    exact hmem.imp Eq.symm Eq.symm

set_option maxHeartbeats 3000000 in
-- Compare every two pairs of each terminal pattern.
private theorem end_unique (k : CellKind) : ∀ p ∈ terminals k, ∀ q ∈ terminals k,
    p.1 = q.1 → p.2 = q.2 := by
  cases k <;> decide +kernel

private theorem color_inj {c i j x u v y : ℕ} (hj : j < c) (hv : v < c)
    (hx : x < 100) (hy : y < 100) (he : color c i j x = color c u v y) :
    i = u ∧ j = v ∧ x = y := by
  unfold color at he
  have : i = u := by
    rcases lt_trichotomy i u with h|h|h
    · have := Nat.mul_le_mul_right c h
      rw [Nat.succ_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right c h
      rw [Nat.succ_mul] at this; omega
  subst u; omega

private theorem xy_pos {r c : ℕ} {a : ℕ → ℕ → CellKind} {p : ℕ × ℕ} (hp : inside r c p)
    (h : 0 < xy a c p) :
    ∃ i < r, ∃ j < c, ∃ t ∈ terminals (a i j), xy a c p = color c i j t.1 ∧
      (p = loc i j t.1 ∨ p = loc i j t.2) := by
  let i := p.1 / 10
  let j := p.2 / 10
  have e : xy a c p = squareCode c i j (label (a i j) (index p)) := rfl
  have hz : label (a i j) (index p) ≠ 0 := by
    intro he; rw [e, he] at h; simp [squareCode] at h
  obtain ⟨t, ht, ht', hq⟩ := label_some _ _ hz
  unfold inside at hp
  refine ⟨i, by unfold i; omega, j, by unfold j; omega, t, ht, ?_, ?_⟩
  · rw [e, squareCode, ite_eq_right hz, ht']; rfl
  · have hd : p = loc i j (index p) := (loc_index _).symm
    rcases hq with hq|hq
    · exact .inl (hd.trans (congrArg _ hq))
    · exact .inr (hd.trans (congrArg _ hq))

private theorem xy_iff {r c i j : ℕ} {a : ℕ → ℕ → CellKind} {t p : ℕ × ℕ}
    (hj : j < c) (ht : t ∈ terminals (a i j)) (hp : inside r c p) :
    xy a c p = color c i j t.1 ↔ p = loc i j t.1 ∨ p = loc i j t.2 := by
  obtain ⟨hx, hy, _, e₁, e₂⟩ := ends_valid _ _ ht
  constructor
  · intro he
    obtain ⟨u, _, v, hv, q, hq, eq, hp'⟩ := xy_pos hp
      (show 0 < xy a c p by rw [he]; unfold color; omega)
    obtain ⟨rfl, rfl, heq⟩ := color_inj hj hv hx (ends_valid _ _ hq).1 (he.symm.trans eq)
    rwa [heq, end_unique _ _ ht _ hq heq]
  · rintro (rfl|rfl)
    · simp [xy_loc _ _ _ _ _ hx, e₁, squareCode, color]
    · simp [xy_loc _ _ _ _ _ hy, e₂, squareCode, color]

private def point {i : ZigZagNumberlinkInstance} (x : Fin (rows i) × Fin (cols i)) : ℕ × ℕ :=
  (x.1, x.2)

private theorem point_inj {i : ZigZagNumberlinkInstance} : Function.Injective (point (i := i)) :=
  Fin.val_injective.prodMap Fin.val_injective

private theorem rowCount {r c : ℕ} (a : ℕ → ℕ → CellKind) : rows (board r c a) = 10 * r := by
  simp [rows, board]
private theorem colCount {r c : ℕ} (hr : 0 < r) (a : ℕ → ℕ → CellKind) :
    cols (board r c a) = 10 * c := by
  have e : (board r c a).headD [] = (List.range (10 * c)).map (place a c 0) := by
    rw [List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 0 < (board r c a).length by simp [board, hr])]
    simp [board]
  rw [cols, e, List.length_map, List.length_range]

private theorem inBoard {r c : ℕ} {a : ℕ → ℕ → CellKind} (hr : 0 < r)
    (x : Fin (rows (board r c a)) × Fin (cols (board r c a))) : inside r c (point x) := by
  exact ⟨(rowCount _ ▸ x.1.isLt), (colCount hr _ ▸ x.2.isLt)⟩

private def atPos {r c : ℕ} (a : ℕ → ℕ → CellKind) (hr : 0 < r) (p : ℕ × ℕ) (hp : inside r c p) :
    Fin (rows (board r c a)) × Fin (cols (board r c a)) :=
  (⟨p.1, by rw [rowCount]; exact hp.1⟩, ⟨p.2, by rw [colCount hr]; exact hp.2⟩)

private theorem square_xy {r c : ℕ} {a : ℕ → ℕ → CellKind} (hr : 0 < r)
    (x : Fin (rows (board r c a)) × Fin (cols (board r c a))) : square _ x = xy a c (point x) := by
  have hx := inBoard hr x
  simp only [inside, point] at hx
  simp only [square, board, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, hx.1, hx.2, Option.map_some, Option.getD_some,
    xy, point]

private theorem countBoard {r c : ℕ} (hr : 0 < r) (a : ℕ → ℕ → CellKind) (d : ℕ) :
    (board r c a).flatten.count d =
      (Finset.univ.filter fun x : Fin (rows (board r c a)) × Fin (cols (board r c a)) =>
        square _ x = d).card := by
  let b := board r c a
  have row (i : Fin (rows b)) : List.ofFn (fun j : Fin (cols b) => square b (i, j)) = b[i.val] := by
    have hi : (b[i.val]).length = cols b := by
      unfold b; rw [colCount hr]; simp [board]
    apply List.ext_getElem
    · simp [hi]
    intro j _ hj
    rw [List.getElem_ofFn]
    simp only [square, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ hj]
  change b.flatten.count d = _
  conv_lhs => rw [List.count_flatten, ← List.ofFn_get b, List.map_ofFn, List.sum_ofFn]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change b[i.val].count d = _
  rw [← row i, List.count_ofFn, Finset.card_filter]

private theorem board_wf {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (a : ℕ → ℕ → CellKind) :
    WellFormed (board r c a) := by
  refine ⟨by rw [rowCount]; omega, by rw [colCount hr]; omega, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    rw [colCount hr]; simp
  intro d hd hpos
  have hcard := List.count_pos_iff.mpr hd
  rw [countBoard hr] at hcard ⊢
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard
  have ds := (Finset.mem_filter.mp hs).2
  rw [square_xy hr] at ds
  subst d
  obtain ⟨i, hi, j, hj, t, ht, he, _⟩ := xy_pos (inBoard hr s) hpos
  rw [he]
  obtain ⟨hx, hy, hn, _, _⟩ := ends_valid _ _ ht
  let u := atPos a hr _ (inside_loc hi hj hx)
  let v := atPos a hr _ (inside_loc hi hj hy)
  refine Finset.card_eq_two.mpr ⟨u, v, ?_, ?_⟩
  · intro huv
    have h : loc i j t.1 = loc i j t.2 := congrArg point huv
    apply hn
    simpa only [index_loc i j _ hx, index_loc i j _ hy] using congrArg index h
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, square_xy hr, xy_iff hj ht (inBoard hr x)]
    exact or_congr (point_inj.eq_iff (a := x) (b := u)) (point_inj.eq_iff (a := x) (b := v))

/-! ### Removing the endpoints from the paths

`Routed` records ownership only for blank squares, in natural coordinates. The endpoints are
fixed by `terminals`. The next two lemmas translate to and from walks on the finite grid.
-/

private def allowed (r c : ℕ) (a : ℕ → ℕ → CellKind) (d : ℕ) :=
  ∃ i < r, ∃ j < c, ∃ t ∈ terminals (a i j), d = color c i j t.1

private def Routed (r c : ℕ) (a : ℕ → ℕ → CellKind) : Prop :=
  ∃ f : ℕ × ℕ → ℕ,
    (∀ p, inside r c p → xy a c p = 0 → allowed r c a (f p)) ∧
    ∀ i < r, ∀ j < c, ∀ t ∈ terminals (a i j), ∃ w : List (ℕ × ℕ),
      (loc i j t.1 :: (w ++ [loc i j t.2])).IsChain near ∧ w.Nodup ∧
      ∀ p, p ∈ w ↔ inside r c p ∧ xy a c p = 0 ∧ f p = color c i j t.1

private theorem near_iff {b : ZigZagNumberlinkInstance} (x y : Fin (rows b) × Fin (cols b)) :
    near (point x) (point y) ↔ (Grid b).Adj x y := by
  simp only [near, point, Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
  tauto

private theorem list_inside {r c : ℕ} (a : ℕ → ℕ → CellKind) (hr : 0 < r)
    {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, inside r c p) :
    ∃ t : List (Fin (rows (board r c a)) × Fin (cols (board r c a))), t.map point = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p l ih =>
    obtain ⟨t, rfl⟩ := ih fun q hq => h _ (List.mem_cons_of_mem p hq)
    exact ⟨atPos a hr p (h _ List.mem_cons_self) :: t, rfl⟩

private theorem routed_feasible {r c : ℕ} {a : ℕ → ℕ → CellKind} (hr : 0 < r)
    (h : Routed r c a) : ZigZagNumberlinkFeasible (board r c a) := by
  obtain ⟨f, hcov, paths⟩ := h
  let b := board r c a
  let owner := fun x : Fin (rows b) × Fin (cols b) =>
    if xy a c (point x) = 0 then f (point x) else xy a c (point x)
  have path (i : ℕ) (hi : i < r) (j : ℕ) (hj : j < c) (t : ℕ × ℕ) (ht : t ∈ terminals (a i j))
      (s u : Fin (rows b) × Fin (cols b))
      (hs : point s = loc i j t.1) (hu : point u = loc i j t.2) :
      ∃ w : (Grid b).Walk s u, w.IsPath ∧ ∀ x, x ∈ w.support ↔ owner x = color c i j t.1 := by
    obtain ⟨p, hp, hn, hem⟩ := paths i hi j hj t ht
    obtain ⟨l, rfl⟩ := list_inside a hr (l := p) fun z hz => ((hem _).mp hz).1
    rw [← hs, ← hu] at hp
    have ch : (s :: (l ++ [u])).IsChain (Grid b).Adj := by
      refine List.isChain_of_isChain_map point (fun x y => (near_iff x y).mp) ?_
      simpa only [List.map_cons, List.map_append, List.map_nil] using hp
    have eq (x : Fin (rows b) × Fin (cols b)) :
        xy a c (point x) = color c i j t.1 ↔ x = s ∨ x = u := by
      rw [xy_iff hj ht (inBoard hr x), ← hs, ← hu, point_inj.eq_iff, point_inj.eq_iff]
    have mem (x : Fin (rows b) × Fin (cols b)) :
        x ∈ l ↔ xy a c (point x) = 0 ∧ f (point x) = color c i j t.1 := by
      simpa only [List.mem_map_of_injective point_inj, inBoard hr x, true_and] using hem (point x)
    have pos : color c i j t.1 ≠ 0 := by unfold color; omega
    have hs' : s ∉ l := fun h => pos (((eq s).mpr (.inl rfl)).symm.trans ((mem s).mp h).1)
    have hu' : u ∉ l := fun h => pos (((eq u).mpr (.inr rfl)).symm.trans ((mem u).mp h).1)
    obtain ⟨hx, hy, hne, _, _⟩ := ends_valid _ _ ht
    have ne : s ≠ u := by
      intro e
      have hh := congrArg index (hs.symm.trans ((congrArg point e).trans hu))
      rw [index_loc _ _ _ hx, index_loc _ _ _ hy] at hh
      exact hne hh
    let w := SimpleGraph.Walk.ofSupport (s :: (l ++ [u])) (List.cons_ne_nil _ _) ch
    let w' : (Grid b).Walk s u := w.copy rfl (by simp)
    have supp : w'.support = s :: (l ++ [u]) := by
      unfold w' w
      erw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    refine ⟨w', ?_⟩
    rw [SimpleGraph.Walk.isPath_def, supp]
    refine ⟨List.nodup_cons.mpr ⟨by simp [hs', ne], List.nodup_append_comm.mp
      (List.nodup_cons.mpr ⟨hu', hn.of_map _⟩ : ([u] ++ l).Nodup)⟩, fun x => ?_⟩
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, mem, owner]
    by_cases hz : xy a c (point x) = 0
    · have he := eq x; rw [hz] at he
      have hne : ¬ (x = s ∨ x = u) := fun h => pos (he.mpr h).symm
      simp only [hz, ite_true, true_and]
      tauto
    · rw [ite_eq_right hz, eq]; tauto
  refine ⟨owner, ?_, ?_⟩
  · intro x
    by_cases hz : xy a c (point x) = 0
    · obtain ⟨i, hi, j, hj, t, ht, he⟩ := hcov _ (inBoard hr x) hz
      let s := atPos a hr _ (inside_loc hi hj (ends_valid _ _ ht).1)
      have hs : square b s = color c i j t.1 := by
        rw [square_xy hr]; exact (xy_iff hj ht (inBoard hr s)).mpr (.inl rfl)
      refine ⟨s, ?_, ?_⟩
      · rw [hs]; unfold color; omega
      · simp only [owner, hz, ite_true, he]; exact hs
    · exact ⟨x, by rw [square_xy hr]; omega, by simp [owner, square_xy hr, hz]⟩
  · intro s u hs he hne
    rw [square_xy hr] at hs
    rw [square_xy hr, square_xy hr] at he
    obtain ⟨i, hi, j, hj, t, ht, hd, hs'⟩ := xy_pos (inBoard hr s) hs
    have hu' := (xy_iff hj ht (inBoard hr u)).mp (he.trans hd)
    rw [square_xy hr, hd]
    rcases hs' with hs' | hs' <;> rcases hu' with hu' | hu'
    · exact (hne (point_inj (hs'.trans hu'.symm))).elim
    · exact path i hi j hj t ht s u hs' hu'
    · obtain ⟨w, hw, hm⟩ := path i hi j hj t ht u s hu' hs'
      exact ⟨w.reverse, hw.reverse, fun x => by simpa using hm x⟩
    · exact (hne (point_inj (hs'.trans hu'.symm))).elim

private theorem feasible_routed {r c : ℕ} {a : ℕ → ℕ → CellKind} (hr : 0 < r)
    (h : ZigZagNumberlinkFeasible (board r c a)) : Routed r c a := by
  classical
  obtain ⟨f, hf, hp⟩ := h
  let own : ℕ × ℕ → ℕ := fun p => if h : inside r c p then f (atPos a hr p h) else 0
  have own_eq (x : Fin (rows (board r c a)) × Fin (cols (board r c a))) : own (point x) = f x := by
    rw [show own (point x) = _ from dite_eq_left (inBoard hr x)]
    rfl
  have terminal (x : Fin (rows (board r c a)) × Fin (cols (board r c a)))
      (hpos : 0 < square _ x) : f x = square _ x := by
    rw [square_xy hr] at hpos ⊢
    obtain ⟨i, hi, j, hj, t, ht, he, hx⟩ := xy_pos (inBoard hr x) hpos
    obtain ⟨hx₁, hx₂, hne, _, _⟩ := ends_valid _ _ ht
    let u := atPos a hr _ (inside_loc hi hj hx₁)
    let v := atPos a hr _ (inside_loc hi hj hx₂)
    have hu : square _ u = color c i j t.1 := by
      rw [square_xy hr]; exact (xy_iff hj ht (inBoard hr u)).mpr (.inl rfl)
    have hv : square _ v = color c i j t.1 := by
      rw [square_xy hr]; exact (xy_iff hj ht (inBoard hr v)).mpr (.inr rfl)
    have ne : u ≠ v := by
      intro e
      have hh : loc i j t.1 = loc i j t.2 := congrArg point e
      exact hne (by simpa only [index_loc i j _ hx₁, index_loc i j _ hx₂] using congrArg index hh)
    obtain ⟨w, _, hw⟩ := hp u v (by rw [hu]; unfold color; omega) (hv.trans hu.symm) ne
    rw [he, ← hu, ← hw]
    rcases hx with hx | hx
    · rw [show x = u from point_inj hx]; exact w.start_mem_support
    · rw [show x = v from point_inj hx]; exact w.end_mem_support
  refine ⟨own, ?_, ?_⟩
  · intro p hin _
    let x := atPos a hr p hin
    obtain ⟨s, hs, hs'⟩ := hf x
    rw [square_xy hr] at hs hs'
    obtain ⟨i, hi, j, hj, t, ht, he, _⟩ := xy_pos (inBoard hr s) hs
    exact ⟨i, hi, j, hj, t, ht, (own_eq x).trans (hs'.symm.trans he)⟩
  intro i hi j hj t ht
  obtain ⟨hx, hy, hne, _, _⟩ := ends_valid _ _ ht
  let u := atPos a hr _ (inside_loc hi hj hx)
  let v := atPos a hr _ (inside_loc hi hj hy)
  have hu : square _ u = color c i j t.1 := by
    rw [square_xy hr]; exact (xy_iff hj ht (inBoard hr u)).mpr (.inl rfl)
  have hv : square _ v = color c i j t.1 := by
    rw [square_xy hr]; exact (xy_iff hj ht (inBoard hr v)).mpr (.inr rfl)
  have ne : u ≠ v := by
    intro e
    have hh : loc i j t.1 = loc i j t.2 := congrArg point e
    exact hne (by simpa only [index_loc i j _ hx, index_loc i j _ hy] using congrArg index hh)
  obtain ⟨w, hw, hm⟩ := hp u v (by rw [hu]; unfold color; omega) (hv.trans hu.symm) ne
  have he' {x y : Fin (rows (board r c a)) × Fin (cols (board r c a))}
      (p : (Grid (board r c a)).Walk x y) (hxy : x ≠ y) :
      ∃ l, p.support = x :: (l ++ [y]) := by
    cases p with
    | nil => exact (hxy rfl).elim
    | cons e p => exact ⟨p.support.dropLast, by rw [p.dropLast_support_concat]; rfl⟩
  obtain ⟨l, he⟩ := he' w ne
  rw [SimpleGraph.Walk.isPath_def, he, List.nodup_cons] at hw
  have hnd := (List.nodup_cons.mp (List.nodup_append_comm.mp hw.2 : ([v] ++ l).Nodup))
  refine ⟨l.map point, ?_, hnd.2.map point_inj, ?_⟩
  · have hchain := List.isChain_map_of_isChain point (fun x y => (near_iff x y).mpr)
      w.isChain_adj_support
    rw [he, List.map_cons, List.map_append, List.map_cons, List.map_nil] at hchain
    exact hchain
  intro p
  constructor
  · intro hmem
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hmem
    have fx := (hm x).mp (by rw [he]; simp [hx'])
    rw [hu] at fx
    refine ⟨inBoard hr x, ?_, (own_eq x).trans fx⟩
    by_contra hz
    have heq : xy a c (point x) = color c i j t.1 := by
      rw [← square_xy hr] at hz ⊢
      exact (terminal x (Nat.pos_of_ne_zero hz)).symm.trans fx
    rcases (xy_iff hj ht (inBoard hr x)).mp heq with e | e
    · exact hw.1 (by rw [← show x = u from point_inj e]; simp [hx'])
    · exact hnd.1 ((show x = v from point_inj e) ▸ hx')
  · rintro ⟨hin, hz, ho⟩
    let x := atPos a hr p hin
    have hfx := (own_eq x).symm.trans (ho.trans hu.symm)
    have hx' := (hm x).mpr hfx
    rw [he, List.mem_cons, List.mem_append, List.mem_singleton] at hx'
    have hz' : square _ x = 0 := (square_xy hr x).trans hz
    rcases hx' with e | e | e
    · rw [e, hu] at hz'; unfold color at hz'; omega
    · exact List.mem_map.mpr ⟨x, e, rfl⟩
    · rw [e, hv] at hz'; unfold color at hz'; omega

/-! ### Isolation of the chambers

A coordinate in band `2 * i + 1` lies inside tile `i`. Band `2 * i` spans the last line of
one tile and the first line of its successor. Blank squares avoid the separating lines, so
all internal vertices of a path have the same pair of bands.
-/

private def inner (z : ℕ) := 2 ≤ z / 10 ∧ z / 10 ≤ 7 ∧ 2 ≤ z % 10 ∧ z % 10 ≤ 7
private def gap (z : ℕ) := z ∈ [4, 5, 40, 50, 49, 59, 94, 95]
private def band (x : ℕ) := (x + 1) / 10 + (x + 9) / 10
private def zone (p : ℕ × ℕ) : ℕ × ℕ := (band p.1, band p.2)
private def center (i j : ℕ) : ℕ × ℕ := (2*i+1, 2*j+1)
private def across (i j : ℕ) : ℕ × ℕ := (2*i, 2*j+1)
private def down (i j : ℕ) : ℕ × ℕ := (2*i+1, 2*j)
private def blank (p : ℕ × ℕ) := inner (index p) ∨ gap (index p)

private instance innerDec (x : ℕ) : Decidable (inner x) := by unfold inner; infer_instance
private instance gapDec (x : ℕ) : Decidable (gap x) := by unfold gap; infer_instance

set_option maxHeartbeats 3000000 in
-- Compute label and mask membership on all 100 squares for each tile.
private theorem local_zero (k : CellKind) : ∀ z : Fin 100,
    (label k z = 0 ↔ (coreMask k).testBit z = true ∨ gap z) ∧
    ((coreMask k).testBit z = true → inner z) := by cases k <;> decide +kernel

private theorem zero_loc {a : ℕ → ℕ → CellKind} {c i j z : ℕ} (hz : z < 100) :
    xy a c (loc i j z) = 0 ↔ z ∈ cells (coreMask (a i j)) ∨ gap z := by
  rw [xy_loc _ _ _ _ _ hz, squareCode]
  have e := (local_zero (a i j) ⟨z, hz⟩).1
  change (label (a i j) z = 0 ↔ z ∈ cells (coreMask (a i j)) ∨ gap z) at e
  rw [← e]
  split <;> omega

private theorem blank_of_zero {a : ℕ → ℕ → CellKind} {c : ℕ} {p : ℕ × ℕ} (hp : xy a c p = 0) :
    blank p := by
  have e := (zero_loc (a := a) (c := c) (i := p.1 / 10) (j := p.2 / 10) (index_lt p)).mp
    (by rw [loc_index]; exact hp)
  exact e.imp (local_zero _ ⟨index p, index_lt p⟩).2 id

private def safeAxis (x : ℕ) := x % 10 ≠ 1 ∧ x % 10 ≠ 8
private theorem safe {p : ℕ × ℕ} (h : blank p) : safeAxis p.1 ∧ safeAxis p.2 := by
  have e₁ : index p / 10 = p.1 % 10 := by unfold index; omega
  have e₂ : index p % 10 = p.2 % 10 := by unfold index; omega
  rcases h with h | h
  · unfold inner at h; rw [e₁, e₂] at h; unfold safeAxis; omega
  · have e : ∀ z : Fin 100, gap z → (z.val / 10 ≠ 1 ∧ z.val / 10 ≠ 8) ∧
        (z.val % 10 ≠ 1 ∧ z.val % 10 ≠ 8) := by decide
    have ht := e ⟨index p, index_lt p⟩ h
    simpa only [e₁, e₂, safeAxis] using ht
private theorem band_eq {x y : ℕ} (hx : safeAxis x) (hy : safeAxis y)
    (h : x + 1 = y ∨ y + 1 = x) : band x = band y := by
  unfold safeAxis at hx hy; unfold band; omega
private theorem zone_eq {p q : ℕ × ℕ} (hp : blank p) (hq : blank q) (e : near p q) :
    zone p = zone q := by
  rcases e with ⟨e, h⟩ | ⟨e, h⟩
  · exact Prod.ext (congrArg band e) (band_eq (safe hp).2 (safe hq).2 h)
  · exact Prod.ext (band_eq (safe hp).1 (safe hq).1 h) (congrArg band e)

private theorem zone_end {x y : ℕ × ℕ} {w : List (ℕ × ℕ)}
    (ch : (x :: (w ++ [y])).IsChain near) (hb : ∀ p ∈ w, blank p) {z : ℕ × ℕ} (hz : z ∈ w) :
    (∃ p ∈ w, near x p ∧ zone p = zone z) ∧ (∃ p ∈ w, near p y ∧ zone p = zone z) := by
  induction w generalizing x z with
  | nil => contradiction
  | cons a w ih =>
    rw [List.cons_append, List.isChain_cons_cons] at ch
    have ha := hb a List.mem_cons_self
    have hw (p) (hp : p ∈ w) := hb p (List.mem_cons_of_mem _ hp)
    by_cases hn : w = []
    · subst w; simp only [List.mem_singleton] at hz; subst z
      exact ⟨⟨a, by simp, ch.1, rfl⟩, ⟨a, by simp, by simpa using ch.2, rfl⟩⟩
    obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil w hn
    have he : zone a = zone z := by
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      obtain ⟨p, hp, he, hz'⟩ := (ih ch.2 hw hz).1
      exact (zone_eq ha (hw _ hp) he).trans hz'
    obtain ⟨⟨p, hp, e, hp'⟩, ⟨q, hq, d, hq'⟩⟩ := ih ch.2 hw hb'
    exact ⟨⟨a, List.mem_cons_self, ch.1, he⟩, ⟨q, List.mem_cons_of_mem _ hq, d,
      hq'.trans (((zone_eq ha (hw _ hp) e).trans hp').symm.trans he)⟩⟩

/-! ### Reading a path cover as an ownership function -/

private def Local (ps : List (ℕ × ℕ)) (s : Set ℕ) (f : ℕ → ℕ) :=
  (∀ z ∈ s, ∃ t ∈ ps, f z = t.1) ∧
  ∀ t ∈ ps, ∃ w : List ℕ, (t.1 :: (w ++ [t.2])).IsChain step ∧ w.Nodup ∧
    ∀ z, z ∈ w ↔ z ∈ s ∧ f z = t.1

private theorem local_iff (ps : List (ℕ × ℕ)) (s : Set ℕ) (hnd : (ps.map Prod.fst).Nodup) :
    Cover ps s ↔ ∃ f, Local ps s f := by
  induction ps generalizing s with
  | nil => simp [Local, Cover, Set.eq_empty_iff_forall_notMem]
  | cons t ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ne (p) (hp : p ∈ ps) : p.1 ≠ t.1 := fun h => hnd.1 (List.mem_map.mpr ⟨p, hp, h⟩)
    constructor
    · rintro ⟨w, hw, hn, hs, hc⟩
      obtain ⟨g, hcov, hg⟩ := (ih _ hnd.2).mp hc
      let f := fun z => if z ∈ w then t.1 else g z
      refine ⟨f, ?_, ?_⟩
      · intro z hz
        by_cases h : z ∈ w
        · exact ⟨t, List.mem_cons_self, by simp [f, h]⟩
        obtain ⟨p, hp, e⟩ := hcov z ⟨hz, h⟩
        exact ⟨p, List.mem_cons_of_mem _ hp, by simp [f, h, e]⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · refine ⟨w, hw, hn, fun z => ?_⟩
          by_cases h : z ∈ w
          · exact iff_of_true h ⟨hs h, by simp [f, h]⟩
          refine iff_of_false h fun ⟨hz, e⟩ => ?_
          obtain ⟨q, hq, eq⟩ := hcov z ⟨hz, h⟩
          simp only [f, ite_eq_right h] at e
          exact ne q hq (eq.symm.trans e)
        · obtain ⟨l, hl, hln, hm⟩ := hg p hp
          refine ⟨l, hl, hln, fun z => ?_⟩
          rw [hm]
          by_cases h : z ∈ w <;> simp [f, h, middle, (ne p hp).symm]
    · rintro ⟨f, hcov, hp⟩
      obtain ⟨w, hw, hn, hm⟩ := hp t List.mem_cons_self
      refine ⟨w, hw, hn, fun z hz => ((hm z).mp hz).1, (ih _ hnd.2).mpr ⟨f,?_,?_⟩⟩
      · rintro z ⟨hz, hz'⟩
        obtain ⟨p, hp, e⟩ := hcov z hz
        rcases List.mem_cons.mp hp with rfl|hp
        · exact (hz' ((hm _).mpr ⟨hz, e⟩)).elim
        · exact ⟨p, hp, e⟩
      · intro p h
        obtain ⟨l, hl, hln, he⟩ := hp _ (List.mem_cons_of_mem t h)
        refine ⟨l, hl, hln, fun z => ?_⟩
        rw [he]
        exact ⟨fun ⟨hz, e⟩ => ⟨⟨hz, fun h' => ne p h (e.symm.trans ((hm _).mp h').2)⟩, e⟩,
          fun ⟨hz, e⟩ => ⟨hz.1, e⟩⟩

private theorem enabled_nd (k : CellKind) : ∀ n e s w : Bool,
    ((enabled k n e s w).map Prod.fst).Nodup := by cases k <;> decide +kernel
private theorem mask_lt (k : CellKind) : coreMask k < 2^100 := by cases k <;> decide +kernel
private theorem mask_mem {k : CellKind} {z : ℕ} (h : z ∈ cells (coreMask k)) :
    z < 100 ∧ inner z := by
  have hz : z < 100 := by
    by_contra! he
    have h' := Nat.testBit_lt_two_pow ((mask_lt k).trans_le (Nat.pow_le_pow_right (by decide) he))
    exact Bool.false_ne_true (h'.symm.trans h)
  exact ⟨hz, (local_zero k ⟨z, hz⟩).2 h⟩

private theorem zone_one {x y : ℕ × ℕ} {w : List (ℕ × ℕ)}
    (ch : (x :: (w ++ [y])).IsChain near) (hb : ∀ p ∈ w, blank p) {z t : ℕ × ℕ}
    (hz : z ∈ w) (ht : t ∈ w) : zone z = zone t := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have all (u) (hu : u ∈ a :: w) : zone a = zone u := by
      rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      have hw (p) (hp : p ∈ w) := hb p (List.mem_cons_of_mem _ hp)
      obtain ⟨p, hp, e, hp'⟩ := (zone_end (List.isChain_cons_cons.mp ch).2 hw hu).1
      exact (zone_eq (hb a List.mem_cons_self) (hw _ hp) e).trans hp'
    exact (all z hz).symm.trans (all t ht)

private theorem zone_core {z : ℕ} (i j : ℕ) (h : inner z) : zone (loc i j z) = center i j := by
  unfold inner at h
  simp only [zone, band, loc, center, Prod.mk.injEq]; omega

private theorem in_core {p : ℕ × ℕ} {i j : ℕ} (hp : blank p) (hz : zone p = center i j) :
    p = loc i j (index p) ∧ inner (index p) := by
  have ⟨hx, hy⟩ := safe hp
  unfold safeAxis at hx hy
  simp only [zone, band, center, Prod.mk.injEq] at hz
  rw [show i = p.1 / 10 by omega, show j = p.2 / 10 by omega, loc_index]
  refine ⟨rfl, ?_⟩
  unfold inner index; omega

private theorem cross_shape {p : ℕ × ℕ} {i j : ℕ} (hp : blank p) (hz : zone p = across i j) :
    (p.1 = 10*i ∨ p.1+1 = 10*i) ∧ (p.2 = 10*j+4 ∨ p.2 = 10*j+5) := by
  simp only [zone, band, across, Prod.mk.injEq] at hz
  have h := hp
  simp [blank, inner, gap, index] at h
  omega

private theorem down_shape {p : ℕ × ℕ} {i j : ℕ} (hp : blank p) (hz : zone p = down i j) :
    (p.2 = 10*j ∨ p.2+1 = 10*j) ∧ (p.1 = 10*i+4 ∨ p.1 = 10*i+5) := by
  simp only [zone, band, down, Prod.mk.injEq] at hz
  simp [blank, inner, gap, index] at hp
  omega

private theorem core_touch {u v i j : ℕ} {t p : ℕ × ℕ} {k : CellKind} (ht : t ∈ terminals k)
    (hp : blank p) (he : near (loc u v t.1) p) (hz : zone p = center i j) :
    u = i ∧ v = j ∧ (t ∈ pairs k ∨ t ∈ portPairs) := by
  have h : ∀ q ∈ terminals k,
      (1 ≤ q.1 / 10 ∧ q.1 / 10 ≤ 8 ∧ 1 ≤ q.1 % 10 ∧ q.1 % 10 ≤ 8 ∧
        (2 ≤ q.1 / 10 ∧ q.1 / 10 ≤ 7 ∨ 2 ≤ q.1 % 10 ∧ q.1 % 10 ≤ 7)) →
        q ∈ pairs k ∨ q ∈ portPairs := by cases k <;> decide +kernel
  obtain ⟨hp', hi⟩ := in_core hp hz
  rw [hp'] at he
  have hx := (ends_valid _ _ ht).1
  simp only [near, loc] at he
  unfold inner at hi
  exact ⟨by omega, by omega, h _ ht (by omega)⟩

private theorem cross_touch {u v i j : ℕ} {t p : ℕ × ℕ} {k : CellKind} (ht : t ∈ terminals k)
    (hp : blank p) (he : near p (loc u v t.2)) (hz : zone p = across i j) :
    v = j ∧ ((u = i ∧ t = (14, 15)) ∨ (u+1 = i ∧ t = (84, 85))) := by
  have h : ∀ q ∈ terminals k,
      (((q.2 / 10 ≤ 1 ∨ 8 ≤ q.2 / 10) ∧ 4 ≤ q.2 % 10 ∧ q.2 % 10 ≤ 5) ∨
        ((q.2 / 10 = 0 ∨ q.2 / 10 = 9) ∧ 3 ≤ q.2 % 10 ∧ q.2 % 10 ≤ 6)) →
        q = (14, 15) ∨ q = (84, 85) := by cases k <;> decide +kernel
  have hs := cross_shape hp hz
  have hy := (ends_valid _ _ ht).2.1
  simp only [near, loc] at he
  rcases h _ ht (by omega) with rfl | rfl
  · exact ⟨by omega, .inl ⟨by omega, rfl⟩⟩
  · exact ⟨by omega, .inr ⟨by omega, rfl⟩⟩

private theorem down_touch {u v i j : ℕ} {t p : ℕ × ℕ} {k : CellKind} (ht : t ∈ terminals k)
    (hp : blank p) (he : near p (loc u v t.2)) (hz : zone p = down i j) :
    u = i ∧ ((v = j ∧ t = (41, 51)) ∨ (v+1 = j ∧ t = (48, 58))) := by
  have h : ∀ q ∈ terminals k,
      (((q.2 % 10 ≤ 1 ∨ 8 ≤ q.2 % 10) ∧ 4 ≤ q.2 / 10 ∧ q.2 / 10 ≤ 5) ∨
        ((q.2 % 10 = 0 ∨ q.2 % 10 = 9) ∧ 3 ≤ q.2 / 10 ∧ q.2 / 10 ≤ 6)) →
        q = (41, 51) ∨ q = (48, 58) := by cases k <;> decide +kernel
  have hs := down_shape hp hz
  have hy := (ends_valid _ _ ht).2.1
  simp only [near, loc] at he
  rcases h _ ht (by omega) with rfl | rfl
  · exact ⟨by omega, .inl ⟨by omega, rfl⟩⟩
  · exact ⟨by omega, .inr ⟨by omega, rfl⟩⟩

private theorem core_only {z : ℕ} (h : inner z) : ¬ gap z := by
  unfold inner at h; simp [gap]; omega

private theorem gap_zero {a : ℕ → ℕ → CellKind} {c : ℕ} {p : ℕ × ℕ} (h : gap (index p)) :
    xy a c p = 0 := by
  have e := (zero_loc (a := a) (c := c) (i := p.1 / 10) (j := p.2 / 10) (index_lt p)).mpr (.inr h)
  rwa [loc_index] at e

private theorem inner_near {i j x y : ℕ} (hx : 1 ≤ x / 10 ∧ x / 10 ≤ 8 ∧ 1 ≤ x % 10 ∧ x % 10 ≤ 8)
    (hy : 1 ≤ y / 10 ∧ y / 10 ≤ 8 ∧ 1 ≤ y % 10 ∧ y % 10 ≤ 8) :
    near (loc i j x) (loc i j y) ↔ step x y := by
  simp [near, loc, step, next]; omega

private def inset (x : ℕ) := 1 ≤ x / 10 ∧ x / 10 ≤ 8 ∧ 1 ≤ x % 10 ∧ x % 10 ≤ 8
private instance insetDec (x : ℕ) : Decidable (inset x) := by unfold inset; infer_instance
private theorem inset_ends (k : CellKind) : ∀ t ∈ pairs k ++ portPairs, inset t.1 ∧ inset t.2 := by
  cases k <;> decide +kernel
private theorem inner_inset {z : ℕ} (h : inner z) : inset z := by
  unfold inner at h; unfold inset; omega

private theorem chain_map_iff {i j : ℕ} {w : List ℕ} (h : ∀ z ∈ w, inset z) :
    (w.map (loc i j)).IsChain near ↔ w.IsChain step := by
  rw [List.isChain_map, List.isChain_iff_getElem, List.isChain_iff_getElem]
  exact forall_congr' fun k => forall_congr' fun hk =>
    inner_near (h _ (List.getElem_mem _)) (h _ (List.getElem_mem _))

private theorem interior_point {a : ℕ → ℕ → CellKind} {c i j : ℕ} {p : ℕ × ℕ}
    (hp : xy a c p = 0) (hz : zone p = center i j) :
    p = loc i j (index p) ∧ index p ∈ cells (coreMask (a i j)) := by
  obtain ⟨he, hi⟩ := in_core (blank_of_zero hp) hz
  exact ⟨he, ((zero_loc (a := a) (c := c) (i := i) (j := j) (index_lt p)).mp
    (by rw [← he]; exact hp)).resolve_right (core_only hi)⟩

/-! ### Reading edge grants from a board solution -/

private def usesCore (r c : ℕ) (a : ℕ → ℕ → CellKind) (f : ℕ × ℕ → ℕ) (i j x : ℕ) : Prop :=
  ∃ p : ℕ × ℕ, inside r c p ∧ xy a c p = 0 ∧ zone p = center i j ∧ f p = color c i j x

private def Tracks (r c : ℕ) (a : ℕ → ℕ → CellKind) (f : ℕ × ℕ → ℕ) : Prop :=
  ∀ i < r, ∀ j < c, ∀ t ∈ terminals (a i j), ∃ w : List (ℕ × ℕ),
    (loc i j t.1 :: (w ++ [loc i j t.2])).IsChain near ∧ w.Nodup ∧
    ∀ p, p ∈ w ↔ inside r c p ∧ xy a c p = 0 ∧ f p = color c i j t.1

private def Covers (r c : ℕ) (a : ℕ → ℕ → CellKind) (f : ℕ × ℕ → ℕ) : Prop :=
  ∀ p, inside r c p → xy a c p = 0 → allowed r c a (f p)

section
variable {r c : ℕ} {a : ℕ → ℕ → CellKind} {f : ℕ × ℕ → ℕ}

private theorem outside_owner (tr : Tracks r c a f) (cv : Covers r c a f)
    {p : ℕ × ℕ} (hp : inside r c p) (hz : xy a c p = 0)
    (hne : ∀ i j, zone p ≠ center i j) :
    ∃ u < r, ∃ v < c, ∃ t ∈ terminals (a u v), ¬ usesCore r c a f u v t.1 ∧
      ∃ q, blank q ∧ near q (loc u v t.2) ∧ zone q = zone p := by
  obtain ⟨u, hu, v, hv, t, ht, he⟩ := cv p hp hz
  obtain ⟨w, ch, _, hm⟩ := tr u hu v hv t ht
  have hb (x) (hx : x ∈ w) := blank_of_zero ((hm x).mp hx).2.1
  have hw := (hm p).mpr ⟨hp, hz, he⟩
  obtain ⟨q, hq, hq', e⟩ := (zone_end ch hb hw).2
  refine ⟨u, hu, v, hv, t, ht,?_, q, hb q hq, hq', e⟩
  rintro ⟨x, hx, hz', e', hx'⟩
  exact hne u v ((zone_one ch hb hw ((hm x).mpr ⟨hx, hz', hx'⟩)).trans e')

-- The owner of one chamber square suffices to rule out one of the two competing requests.
private theorem horizontal_seam (hr : 0 < r) (tr : Tracks r c a f) (cv : Covers r c a f)
    {i j : ℕ} (hi : i ≤ r) (hj : j < c) :
    (0 < i ∧ ¬ usesCore r c a f (i-1) j 84) ∨ (i < r ∧ ¬ usesCore r c a f i j 14) := by
  let p : ℕ × ℕ := (10*i-1, 10*j+4)
  have hp : inside r c p := by simp only [inside, p]; omega
  have hgap : gap (index p) := by
    simp [gap, index, p]; omega
  have ez : zone p = across i j := by simp only [zone, band, p, across, Prod.mk.injEq]; omega
  have hne (u v) : zone p ≠ center u v := by rw [ez]; simp [across, center]; omega
  obtain ⟨u, hu, v, hv, t, ht, hno, q, hq, e, e'⟩ := outside_owner tr cv hp (gap_zero hgap) hne
  obtain ⟨rfl, he⟩ := cross_touch ht hq e (e'.trans ez)
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨hu, hno⟩
  · exact .inl ⟨by omega, hno⟩

private theorem vertical_seam (hc : 0 < c) (tr : Tracks r c a f) (cv : Covers r c a f)
    {i j : ℕ} (hi : i < r) (hj : j ≤ c) :
    (0 < j ∧ ¬ usesCore r c a f i (j-1) 48) ∨ (j < c ∧ ¬ usesCore r c a f i j 41) := by
  let p : ℕ × ℕ := (10*i+4, 10*j-1)
  have hp : inside r c p := by simp only [inside, p]; omega
  have hgap : gap (index p) := by simp [gap, index, p]; omega
  have ez : zone p = down i j := by simp only [zone, band, p, down, Prod.mk.injEq]; omega
  have hne (u v) : zone p ≠ center u v := by rw [ez]; simp [down, center]; omega
  obtain ⟨u, hu, v, hv, t, ht, hno, q, hq, e, e'⟩ := outside_owner tr cv hp (gap_zero hgap) hne
  obtain ⟨rfl, he⟩ := down_touch ht hq e (e'.trans ez)
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨hv, hno⟩
  · exact .inl ⟨by omega, hno⟩

private theorem core_owner (tr : Tracks r c a f) (cv : Covers r c a f)
    {i j z : ℕ} (hi : i < r) (hj : j < c) (hz : z ∈ cells (coreMask (a i j))) :
    ∃ t ∈ pairs (a i j) ++ portPairs,
      f (loc i j z) = color c i j t.1 ∧ usesCore r c a f i j t.1 := by
  have h := mask_mem hz
  have hp := inside_loc hi hj h.1
  have he : xy a c (loc i j z) = 0 := (zero_loc h.1).mpr (.inl hz)
  obtain ⟨u, hu, v, hv, t, ht, hf⟩ := cv _ hp he
  obtain ⟨w, ch, _, hm⟩ := tr u hu v hv t ht
  have hb (x) (hx : x ∈ w) := blank_of_zero ((hm _).mp hx).2.1
  obtain ⟨q, hq, hq', e⟩ := (zone_end ch hb ((hm _).mpr ⟨hp, he, hf⟩)).1
  have ez := zone_core i j h.2
  obtain ⟨rfl, rfl, hor⟩ := core_touch ht (hb _ hq) hq' (e.trans ez)
  exact ⟨t, List.mem_append.mpr hor, hf, _, hp, he, ez, hf⟩

private theorem strip_path (tr : Tracks r c a f) {i j : ℕ} {t : ℕ × ℕ}
    (hi : i < r) (hj : j < c) (ht : t ∈ pairs (a i j) ++ portPairs) :
    ∃ w : List ℕ, (t.1 :: (w ++ [t.2])).IsChain step ∧ w.Nodup ∧
      ∀ z, z ∈ w ↔ z ∈ cells (coreMask (a i j)) ∧ f (loc i j z) = color c i j t.1 := by
  obtain ⟨w, ch, hn, hm⟩ := tr i hi j hj t (List.mem_append.mpr (.inl ht))
  have hb (x) (hx : x ∈ w) := blank_of_zero ((hm _).mp hx).2.1
  obtain ⟨ha, hb'⟩ := inset_ends _ t ht
  by_cases hu : usesCore r c a f i j t.1
  · obtain ⟨p, hp, hp', ez, ep⟩ := hu
    have ht' (x) (hx : x ∈ w) := interior_point ((hm _).mp hx).2.1
      ((zone_one ch hb hx ((hm _).mpr ⟨hp, hp', ep⟩)).trans ez)
    have remap : (w.map index).map (loc i j) = w := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun x hx => (ht' x hx).1.symm)).trans (List.map_id _)
    refine ⟨w.map index, ?_, List.Nodup.of_map (loc i j) (by rwa [remap]), ?_⟩
    · have hsub : ∀ z ∈ t.1 :: (w.map index ++ [t.2]), inset z := by
        intro z hz
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | ⟨x, hx, rfl⟩ | rfl
        · exact ha
        · exact inner_inset (mask_mem (ht' x hx).2).2
        · exact hb'
      apply (chain_map_iff (i := i) (j := j) hsub).mp
      simpa only [List.map_cons, List.map_append, remap, List.map_nil] using ch
    · intro z
      constructor
      · rintro hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact ⟨(ht' _ hx).2, by rw [← (ht' _ hx).1]; exact ((hm x).mp hx).2.2⟩
      · rintro ⟨hz, e⟩
        have hz' := (mask_mem hz).1
        exact List.mem_map.mpr ⟨_, (hm _).mpr ⟨inside_loc hi hj hz',
          (zero_loc hz').mpr (.inl hz), e⟩, index_loc _ _ _ hz'⟩
  · refine ⟨[], ?_, by simp, fun z => iff_of_false (by simp) ?_⟩
    · by_cases hp : t ∈ portPairs
      · have h : ∀ p ∈ portPairs, p.2 ∈ next p.1 := by decide
        simpa only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] using
          (show step t.1 t.2 from h t hp)
      have hk := List.mem_append.mp ht |>.resolve_right hp
      have hin : ∀ p ∈ pairs (a i j), inner p.1 := by
        generalize a i j = k; cases k <;> decide +kernel
      have hw : w = [] := by
        cases w with
        | nil => rfl
        | cons x w =>
          have hnx := (List.isChain_cons_cons.mp ch).1
          have hz := ((hm x).mp List.mem_cons_self)
          have ec := zone_eq (show blank (loc i j t.1) from .inl (by
            rw [index_loc _ _ _ (by have := hin t hk; unfold inner at this; omega)]
            exact hin t hk))
            (blank_of_zero hz.2.1) hnx
          exact (hu ⟨x, hz.1, hz.2.1, ec.symm.trans (zone_core i j (hin t hk)), hz.2.2⟩).elim
      subst w; simpa using (inner_near ha hb').mp (by simpa using ch)
    · rintro ⟨hz, e⟩
      have h := mask_mem hz
      exact hu ⟨_, inside_loc hi hj h.1, (zero_loc h.1).mpr (.inl hz), zone_core i j h.2, e⟩
end

private noncomputable def active (k : CellKind) (p : Ports) : List (ℕ × ℕ) := by
  classical
  exact enabled k (decide p.north) (decide p.east) (decide p.south) (decide p.west)

private theorem active_iff (k : CellKind) (p : Ports) (t : ℕ × ℕ) :
    t ∈ active k p ↔ t ∈ pairs k ∨ t = (14, 15) ∧ p.north ∨ t = (48, 58) ∧ p.east ∨
      t = (84, 85) ∧ p.south ∨ t = (41, 51) ∧ p.west := by
  classical
  simp only [active, enabled, portPairs, List.mem_append, decide_eq_true_eq]
  split_ifs <;> simp <;> tauto

private theorem active_subset {k : CellKind} {p : Ports} {t : ℕ × ℕ} (h : t ∈ active k p) :
    t ∈ pairs k ++ portPairs := by
  rw [active_iff] at h
  simp [portPairs]; tauto

private def tileModel : Prop := ∀ k p, accept k p ↔ ∃ f, Local (active k p) (cells (coreMask k)) f

private theorem routed_tiled {r c : ℕ} {a : ℕ → ℕ → CellKind} (hr : 0 < r) (hc : 0 < c)
    (hm : tileModel) (h : Routed r c a) : Tiled accept r c a := by
  obtain ⟨f, cv, tr⟩ := h
  let use := usesCore r c a f
  let v : Lines := fun i j => i = r ∨ use i j 14
  let l : Lines := fun i j => j = c ∨ use i j 41
  refine ⟨v, l,?_,?_,?_⟩
  · intro j hj
    have h0 := horizontal_seam hr tr cv (i := 0) (by omega) hj
    exact ⟨fun h => h.elim hr.ne (fun hu => h0.elim (fun he => (Nat.lt_irrefl _ he.1).elim)
      (fun he => he.2 hu)), .inl rfl⟩
  · intro i hi
    have h0 := vertical_seam hc tr cv hi (j := 0) (by omega)
    exact ⟨fun h => h.elim hc.ne (fun hu => h0.elim (fun he => (Nat.lt_irrefl _ he.1).elim)
      (fun he => he.2 hu)), .inl rfl⟩
  intro i hi j hj
  let q := grants v l i j
  have hs (h : use i j 84) : q.south := by
    rcases horizontal_seam hr tr cv (i := i+1) hi hj with ⟨_, e⟩ | ⟨e, h'⟩
    · exact (e h).elim
    · exact fun hv => hv.elim e.ne (fun hu => h' hu)
  have he (h : use i j 48) : q.east := by
    rcases vertical_seam hc tr cv hi (j := j+1) hj with ⟨_, e⟩ | ⟨e, h'⟩
    · exact (e h).elim
    · exact fun hv => hv.elim e.ne (fun hu => h' hu)
  let g := fun z => (f (loc i j z) - 1) % 100
  have key (z : ℕ) (hz : z ∈ cells (coreMask (a i j))) :
      ∃ t ∈ active (a i j) q, f (loc i j z) = color c i j t.1 ∧ g z = t.1 := by
    obtain ⟨t, ht, hf, hu⟩ := core_owner tr cv hi hj hz
    have hlt := (ends_valid (a i j) t (List.mem_append.mpr (.inl ht))).1
    refine ⟨t, ?_, hf, by unfold g; rw [hf]; unfold color; omega⟩
    rw [active_iff]
    simp only [List.mem_append, portPairs, ite_true, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | rfl | rfl | rfl
    · exact .inl ht
    · exact .inr (.inl ⟨rfl,.inr hu⟩)
    · exact .inr (.inr (.inl ⟨rfl, he hu⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, hs hu⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl,.inr hu⟩)))
  apply (hm _ q).mpr
  refine ⟨g, fun z hz => ?_, ?_⟩
  · obtain ⟨t, ht, _, e⟩ := key z hz
    exact ⟨t, ht, e⟩
  intro t ht
  obtain ⟨w, ch, hn, hw⟩ := strip_path tr hi hj (active_subset ht)
  refine ⟨w, ch, hn, fun z => ?_⟩
  rw [hw]
  refine and_congr_right fun hz => ?_
  obtain ⟨s, _, es, eg⟩ := key z hz
  rw [es, eg]; unfold color; omega

/-! ### Building a board solution from edge grants -/

private def wallZone (i j x : ℕ) : ℕ × ℕ :=
  if x = 14 then across i j else if x = 84 then across (i + 1) j
  else if x = 41 then down i j else down i (j + 1)

private def Assignment (r c : ℕ) (a : ℕ → ℕ → CellKind) (v h : Lines)
    (g : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ j < c, ¬ v 0 j ∧ v r j) ∧ (∀ i < r, ¬ h i 0 ∧ h i c) ∧
    ∀ i < r, ∀ j < c, Local (active (a i j) (grants v h i j)) (cells (coreMask (a i j))) (g i j)

private noncomputable def assign (c : ℕ) (v h : Lines) (g : ℕ → ℕ → ℕ → ℕ) (p : ℕ × ℕ) : ℕ := by
  classical
  let i := (zone p).1 / 2
  let j := (zone p).2 / 2
  exact if (zone p).1 % 2 = 0 then
    if v i j then color c (i-1) j 84 else color c i j 14
  else if (zone p).2 % 2 = 0 then
    if h i j then color c i (j-1) 48 else color c i j 41
  else color c i j (g i j (index p))

private def region (k : CellKind) (v h : Lines) (g : ℕ → ℕ → ℕ → ℕ) (i j : ℕ) (t p : ℕ × ℕ) :=
  (t ∈ active k (grants v h i j) ∧ zone p = center i j ∧ g i j (index p) = t.1) ∨
    (t ∉ active k (grants v h i j) ∧ t ∈ portPairs ∧ zone p = wallZone i j t.1)

private theorem port_not_core (k : CellKind) : ∀ t ∈ portPairs, t ∉ pairs k := by
  cases k <;> decide +kernel

section
variable {r c : ℕ} {a : ℕ → ℕ → CellKind} {v h : Lines} {g : ℕ → ℕ → ℕ → ℕ}

private theorem zone_cases (p : ℕ × ℕ) (hp : blank p) :
    (∃ i j, zone p = center i j) ∨ (∃ i j, zone p = across i j) ∨ (∃ i j, zone p = down i j) := by
  rcases hp with hi | hg
  · exact .inl ⟨p.1/10, p.2/10, by simpa only [loc_index] using zone_core (p.1/10) (p.2/10) hi⟩
  have hx : index p / 10 = p.1 % 10 := by unfold index; omega
  have hy : index p % 10 = p.2 % 10 := by unfold index; omega
  simp [gap] at hg
  right
  by_cases e : p.1%10 = 0 ∨ p.1%10 = 9
  · left; refine ⟨(p.1+1)/10, p.2/10,?_⟩; simp only [zone, across, band, Prod.mk.injEq]; omega
  · right; refine ⟨p.1/10, (p.2+1)/10,?_⟩; simp only [zone, down, band, Prod.mk.injEq]; omega

private theorem assigned (ha : Assignment r c a v h g) {p : ℕ × ℕ} (hp : inside r c p)
    (hz : xy a c p = 0) :
    ∃ i < r, ∃ j < c, ∃ t ∈ terminals (a i j), assign c v h g p = color c i j t.1 ∧
      region (a i j) v h g i j t p := by
  have hb := blank_of_zero hz
  unfold inside at hp
  rcases zone_cases p hb with ⟨i, j, e⟩ | ⟨i, j, e⟩ | ⟨i, j, e⟩
  · obtain ⟨ep, hm⟩ := interior_point hz e
    have hsz := index_lt p
    have hi : i < r := by rw [ep] at hp; simp only [loc] at hp; omega
    have hj : j < c := by rw [ep] at hp; simp only [loc] at hp; omega
    obtain ⟨t, ht, he⟩ := (ha.2.2 i hi j hj).1 (index p) hm
    refine ⟨i, hi, j, hj, t, List.mem_append.mpr (.inl (active_subset ht)),?_,.inl ⟨ht, e, he⟩⟩
    simp [assign, e, center, he, show (2*i+1)/2 = i by omega, show (2*j+1)/2 = j by omega]
  · have hs := cross_shape hb e
    have hj : j < c := by omega
    by_cases he : v i j
    · have hi : 0 < i := Nat.pos_of_ne_zero (fun h0 => (ha.1 j hj).1 (h0 ▸ he))
      have hn : (84, 85) ∉ pairs (a (i-1) j) := port_not_core _ _ (by decide)
      refine ⟨i-1, by omega, j, hj, (84, 85), by simp [terminals, portPairs],?_,
        .inr ⟨?_, by decide, by simpa [wallZone, Nat.sub_add_cancel hi] using e⟩⟩
      · simp [assign, e, across, he, show (2*j+1)/2 = j by omega]
      · simp [active_iff, grants, hn, Nat.sub_add_cancel hi, he]
    · have hi : i < r := lt_of_le_of_ne (by omega) (fun e => he (e.symm ▸ (ha.1 j hj).2))
      have hn : (14, 15) ∉ pairs (a i j) := port_not_core _ _ (by decide)
      refine ⟨i, hi, j, hj, (14, 15), by simp [terminals, portPairs],?_,.inr ⟨?_, by decide, e⟩⟩
      · simp [assign, e, across, he, show (2*j+1)/2 = j by omega]
      · simp [active_iff, grants, hn, he]
  · have hs := down_shape hb e
    have hi : i < r := by omega
    by_cases he : h i j
    · have hj : 0 < j := Nat.pos_of_ne_zero (fun h0 => (ha.2.1 i hi).1 (h0 ▸ he))
      have hn : (48, 58) ∉ pairs (a i (j-1)) := port_not_core _ _ (by decide)
      refine ⟨i, hi, j-1, by omega, (48, 58), by simp [terminals, portPairs],?_,
        .inr ⟨?_, by decide, by simpa [wallZone, Nat.sub_add_cancel hj] using e⟩⟩
      · simp [assign, e, down, he, show (2*i+1)/2 = i by omega]
      · simp [active_iff, grants, hn, Nat.sub_add_cancel hj, he]
    · have hj : j < c := lt_of_le_of_ne (by omega) (fun e => he (e.symm ▸ (ha.2.1 i hi).2))
      have hn : (41, 51) ∉ pairs (a i j) := port_not_core _ _ (by decide)
      refine ⟨i, hi, j, hj, (41, 51), by simp [terminals, portPairs],?_,.inr ⟨?_, by decide, e⟩⟩
      · simp [assign, e, down, he, show (2*i+1)/2 = i by omega]
      · simp [active_iff, grants, hn, he]

private theorem assigned_iff (ha : Assignment r c a v h g) {p t : ℕ × ℕ} {i j : ℕ} (hj : j < c)
    (ht : t ∈ terminals (a i j)) (hp : inside r c p) (hz : xy a c p = 0) :
    assign c v h g p = color c i j t.1 ↔ region (a i j) v h g i j t p := by
  constructor
  · intro he
    obtain ⟨k, _, l, hl, s, hs, eq, hreg⟩ := assigned ha hp hz
    obtain ⟨rfl, rfl, hx⟩ := color_inj hj hl (ends_valid _ _ ht).1 (ends_valid _ _ hs).1
      (he.symm.trans eq)
    have : t = s := Prod.ext hx (end_unique _ _ ht _ hs hx)
    rwa [this]
  · rintro (⟨_, e, he⟩ | ⟨hna, hs, e⟩)
    · simp [assign, e, center, he, show (2*i+1)/2 = i by omega, show (2*j+1)/2 = j by omega]
    · simp only [portPairs, ite_true, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl <;>
        simp [active_iff, grants] at hna <;>
        simp [assign, e, wallZone, down, across, hna, show (2*i+1)/2 = i by omega,
          show (2*j+1)/2 = j by omega]
end

private theorem across_iff (a : ℕ → ℕ → CellKind) (c i j : ℕ) (p : ℕ × ℕ) :
    xy a c p = 0 ∧ zone p = across i j ↔
    (p.1 = 10*i ∨ p.1+1 = 10*i) ∧ (p.2 = 10*j+4 ∨ p.2 = 10*j+5) := by
  refine ⟨fun ⟨hz, e⟩ => cross_shape (blank_of_zero hz) e, fun h => ⟨gap_zero ?_,?_⟩⟩
  · simp [gap, index]; omega
  · simp only [zone, band, across, Prod.mk.injEq]; omega

private theorem down_iff (a : ℕ → ℕ → CellKind) (c i j : ℕ) (p : ℕ × ℕ) :
    xy a c p = 0 ∧ zone p = down i j ↔
    (p.2 = 10*j ∨ p.2+1 = 10*j) ∧ (p.1 = 10*i+4 ∨ p.1 = 10*i+5) := by
  refine ⟨fun ⟨hz, e⟩ => down_shape (blank_of_zero hz) e, fun h => ⟨gap_zero ?_,?_⟩⟩
  · simp [gap, index]; omega
  · simp only [zone, band, down, Prod.mk.injEq]; omega

set_option maxHeartbeats 2000000 in
-- The side without a grant fills all four squares, or just two at the edge of the board.
private theorem seam_path (a : ℕ → ℕ → CellKind) {r c i j : ℕ} (hi : i < r) (hj : j < c)
    {t : ℕ × ℕ} (ht : t ∈ portPairs) :
    ∃ w : List (ℕ × ℕ), (loc i j t.1 :: (w ++ [loc i j t.2])).IsChain near ∧ w.Nodup ∧
      ∀ p, p ∈ w ↔ inside r c p ∧ xy a c p = 0 ∧ zone p = wallZone i j t.1 := by
  simp only [portPairs, ite_true, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · by_cases h : i = 0
    · refine ⟨[(10*i, 10*j+4), (10*i, 10*j+5)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]
      · simp
      · intro p
        simp [wallZone, across_iff]
        simp only [inside, Prod.ext_iff]
        omega
    · refine ⟨[(10*i, 10*j+4), (10*i-1, 10*j+4), (10*i-1, 10*j+5), (10*i, 10*j+5)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]; omega
      · simp; omega
      · intro p
        simp [wallZone, across_iff]
        simp only [inside, Prod.ext_iff]
        omega
  · by_cases h : j+1 = c
    · refine ⟨[(10*i+4, 10*j+9), (10*i+5, 10*j+9)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]
      · simp
      · intro p
        simp [wallZone, down_iff]
        simp only [inside, Prod.ext_iff]
        omega
    · refine ⟨[(10*i+4, 10*j+9), (10*i+4, 10*j+10), (10*i+5, 10*j+10), (10*i+5, 10*j+9)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]
      · simp
      · intro p
        simp [wallZone, down_iff]
        simp only [inside, Prod.ext_iff]
        omega
  · by_cases h : i+1 = r
    · refine ⟨[(10*i+9, 10*j+4), (10*i+9, 10*j+5)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]
      · simp
      · intro p
        simp [wallZone, across_iff]
        simp only [inside, Prod.ext_iff]
        omega
    · refine ⟨[(10*i+9, 10*j+4), (10*i+10, 10*j+4), (10*i+10, 10*j+5), (10*i+9, 10*j+5)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]
      · simp
      · intro p
        simp [wallZone, across_iff]
        simp only [inside, Prod.ext_iff]
        omega
  · by_cases h : j = 0
    · refine ⟨[(10*i+4, 10*j), (10*i+5, 10*j)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]
      · simp
      · intro p
        simp [wallZone, down_iff]
        simp only [inside, Prod.ext_iff]
        omega
    · refine ⟨[(10*i+4, 10*j), (10*i+4, 10*j-1), (10*i+5, 10*j-1), (10*i+5, 10*j)], ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [loc, near, List.isChain_cons_cons]; omega
      · simp; omega
      · intro p
        simp [wallZone, down_iff]
        simp only [inside, Prod.ext_iff]
        omega

private theorem frame_near {t : ℕ × ℕ} (ht : t ∈ frame) (i j : ℕ) :
    near (loc i j t.1) (loc i j t.2) := by
  have e : ∀ q ∈ frame, near (loc 0 0 q.1) (loc 0 0 q.2) := by
    unfold near; decide
  have h := e _ ht
  simp only [near, loc] at h ⊢; omega

private theorem build_tracks {r c : ℕ} {a : ℕ → ℕ → CellKind} {v h : Lines} {g : ℕ → ℕ → ℕ → ℕ}
    (ha : Assignment r c a v h g) : Tracks r c a (assign c v h g) := by
  intro i hi j hj t ht
  have he (p : ℕ × ℕ) : (inside r c p ∧ xy a c p = 0 ∧ assign c v h g p = color c i j t.1) ↔
      inside r c p ∧ xy a c p = 0 ∧ region (a i j) v h g i j t p := by
    exact and_congr_right fun hp => and_congr_right fun hz => assigned_iff ha hj ht hp hz
  by_cases active' : t ∈ active (a i j) (grants v h i j)
  · obtain ⟨w, ch, hn, hm⟩ := (ha.2.2 i hi j hj).2 t active'
    have sub (z : ℕ) (hz : z ∈ w) := mask_mem ((hm _).mp hz).1
    have hmap : (w.map (loc i j)).map index = w := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun z hz => index_loc i j z (sub _ hz).1)).trans
        (List.map_id _)
    refine ⟨w.map (loc i j), ?_, List.Nodup.of_map index (by rwa [hmap]), ?_⟩
    · obtain ⟨hx, hy⟩ := inset_ends _ _ (active_subset active')
      have hin : ∀ z ∈ t.1 :: (w ++ [t.2]), inset z := by
        intro z hz
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl|hz|rfl
        · exact hx
        · exact inner_inset (sub _ hz).2
        · exact hy
      simpa only [List.map_cons, List.map_append, List.map_nil] using
        (chain_map_iff (i := i) (j := j) hin).mpr ch
    · intro p
      rw [he]
      simp only [region, active', true_and, not_true_eq_false, false_and, or_false]
      constructor
      · intro hp
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
        obtain ⟨h₁, h₂⟩ := sub _ hz
        refine ⟨inside_loc hi hj h₁, (zero_loc h₁).mpr (.inl ((hm z).mp hz).1), zone_core i j h₂,?_⟩
        rw [index_loc _ _ _ h₁]; exact ((hm z).mp hz).2
      · rintro ⟨_, hz, ez, e⟩
        obtain ⟨hp, hm'⟩ := interior_point hz ez
        exact List.mem_map.mpr ⟨_, (hm _).mpr ⟨hm', e⟩, hp.symm⟩
  by_cases hport : t ∈ portPairs
  · obtain ⟨w, ch, hn, hm⟩ := seam_path a hi hj hport
    refine ⟨w, ch, hn, fun p => ?_⟩
    rw [he]; simpa [region, active', hport] using hm p
  · have hfr : t ∈ frame := by
      have hn : t ∉ pairs (a i j) := fun h' => active' ((active_iff _ _ _).mpr (.inl h'))
      simpa [terminals, hn, hport] using ht
    refine ⟨[], by simpa using frame_near hfr i j, by simp, fun p => ?_⟩
    rw [he]; simp [region, active', hport]

private theorem tiled_routed {r c : ℕ} {a : ℕ → ℕ → CellKind} (hm : tileModel)
    (ht : Tiled accept r c a) : Routed r c a := by
  classical
  obtain ⟨v, h, hv, hh, good⟩ := ht
  have localExists (i j : ℕ) : ∃ f, i < r → j < c →
      Local (active (a i j) (grants v h i j)) (cells (coreMask (a i j))) f := by
    by_cases hi : i < r
    · by_cases hj : j < c
      · obtain ⟨f, hf⟩ := (hm _ _).mp (good _ hi _ hj)
        exact ⟨f, fun _ _ => hf⟩
      · exact ⟨fun _ => 0, fun _ h => (hj h).elim⟩
    · exact ⟨fun _ => 0, fun h => (hi h).elim⟩
  choose g hg using localExists
  have ha : Assignment r c a v h g := ⟨hv, hh, fun i hi j hj => hg i j hi hj⟩
  refine ⟨assign c v h g, ?_, build_tracks ha⟩
  intro p hp hz
  obtain ⟨i, hi, j, hj, t, ht, he, _⟩ := assigned ha hp hz
  exact ⟨i, hi, j, hj, t, ht, he⟩

/-! ### Checking the finite tables and composing the reductions -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
-- The kernel evaluates the path search for 14 patterns and 16 grant masks per pattern.
private theorem all_cases (k : CellKind) : ∀ n e s w : Bool, test k n e s w = true := by
  cases k <;> decide +kernel

private theorem verified (k : CellKind) (n e s w : Bool) :
    Cover (enabled k n e s w) (cells (coreMask k)) ↔ accept k ⟨n, e, s, w⟩ := by
  have h := all_cases k n e s w
  have hw : wanted k n e s w ↔ accept k ⟨n, e, s, w⟩ := by
    cases k <;> simp [wanted, accept, or_assoc]
  rw [← hw]
  simp only [test, beq_iff_eq] at h
  cases he : wanted k n e s w <;> rw [he] at h
  · exact iff_of_false (fun hc => Bool.false_ne_true (h.symm.trans (search_complete _ _ _ hc)))
      Bool.false_ne_true
  · exact iff_of_true (search_sound _ _ _ h) rfl

private theorem modeled : tileModel := by
  classical
  rintro k ⟨n, e, s, w⟩
  have h := (verified k (decide n) (decide e) (decide s) (decide w)).symm.trans
    (local_iff _ _ (enabled_nd k _ _ _ _))
  simpa only [decide_eq_true_eq, active] using h

private theorem board_iff (r c : ℕ) (hr : 0 < r) (hc : 0 < c) (a : ℕ → ℕ → CellKind) :
    WellFormed (board r c a) ∧ ZigZagNumberlinkFeasible (board r c a) ↔ Tiled accept r c a :=
  ⟨fun h => routed_tiled hr hc modeled (feasible_routed hr h.2),
    fun h => ⟨board_wf hr hc a, routed_feasible hr (tiled_routed modeled h)⟩⟩

private theorem emit_correct (w : Bits) :
    denseSatDec w = zigZagNumberlinkDec (bitEncode (emit (padDense w))) := by
  classical
  let x := padDense w
  let φ := decodeCNF w
  have npos : 0 < width x := by unfold width; split <;> omega
  have norm : height x = φ.length ∧ bodyBits x = paddedBits (width x) φ ∧
      ∀ c ∈ φ, c.length ≤ width x := by
    by_cases hem : φ = []
    · have hx : x = [] := by simp [x, padDense, show decodeCNF w = [] from hem]
      simp [hem, hx, height, bodyBits, afterRun, firstRun, scan, paddedBits]
    obtain ⟨_, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [show decodeCNF w ≠ [] from hem])
    let tail := List.replicate φ.length true ++ false :: paddedBits (w.length / 2) φ
    have hx : x = List.replicate (w.length / 2) true ++ false :: tail := by
      simp [x, padDense, tail, φ, show decodeCNF w ≠ [] from hem]
    have r₁ := runs (w.length / 2) tail
    have r₂ := runs φ.length (paddedBits (w.length / 2) φ)
    have wn : width x = w.length / 2 := by simp [width, hx, r₁.1, hn.ne']
    rw [wn]
    refine ⟨?_, ?_, decodeCNF_clause_length_le w⟩
    · rw [height, hx, r₁.2, show firstRun tail = _ from r₂.1, List.length_replicate]
    · rw [bodyBits, hx, r₁.2]; exact r₂.2
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, zigZagNumberlinkDec, bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ a, cnfSat φ a) ↔ WellFormed (emit x) ∧ ZigZagNumberlinkFeasible (emit x)
  rw [emit, board_iff _ _ (by omega) (by omega), expand_iff, norm.1, norm.2.1, ← hits_iff norm.2.2]
  exact ⟨tile_of_hits npos, hits_of_tile⟩

/-- **SAT reduces to ZIG-ZAG NUMBERLINK.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Adcock, Demaine, Demaine, O'Brien, Reidl, Sánchez
Villaamil, and Sullivan (2015), Theorem 1. -/
public theorem satDec_polyManyOneRed_zigZagNumberlink :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec zigZagNumberlinkDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => bitEncode (emit (padDense w)),
      (isPolyTime_padDense.comp emit_poly).comp polyEncode, emit_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink
