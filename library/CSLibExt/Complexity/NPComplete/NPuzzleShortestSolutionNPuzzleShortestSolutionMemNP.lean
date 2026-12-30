/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Logic.Equiv.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# NP membership for the shortest sliding-puzzle problem

`MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution.nPuzzleShortestSolution_mem_NP`
uses a certificate that lists the boards of a run of moves, both endpoints included. The verifier
checks the shape and labels of the two given boards, both endpoints of the run, each move and the
move budget. The move budget is written in binary, so the proof shows that a yes-instance has a
run within the budget whose number of moves is polynomial in the side of the board. To get one, it
decomposes an even permutation fixing a corner into three-cycles. Tracking the hole and three
marked cells bounds the walk needed to realize each cycle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution

/-- An instance: the board side `n`, two lists of rows of naturals, read as the start
configuration `s` and the target configuration `t` (row by row, `0` for the hole), and the
move bound `k`. The configurations are raw: they need not have `n` rows of length `n` or list
each label `0, …, n² − 1` exactly once, so a raw board may have no hole or several; `n ≥ 1`,
the shapes and the labels belong to `WellFormed`. -/
abbrev NPuzzleShortestSolutionInstance := ℕ × List (List ℕ) × List (List ℕ) × ℕ

/-- Well-formedness: `n ≥ 1`, both configurations have `n` rows of length `n`, and each lists
every label `0, …, n² − 1` exactly once. -/
def WellFormed (i : NPuzzleShortestSolutionInstance) : Prop :=
  1 ≤ i.1 ∧ i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
    i.2.1.flatten.Perm (List.range (i.1 * i.1)) ∧ i.2.2.1.length = i.1 ∧
    (∀ row ∈ i.2.2.1, row.length = i.1) ∧ i.2.2.1.flatten.Perm (List.range (i.1 * i.1))

/-- The configuration given row by row, as a labelling of the cells `Fin n × Fin n`. -/
def config (n : ℕ) (rows : List (List ℕ)) : Fin n × Fin n → ℕ :=
  fun x => (rows.getD x.1 []).getD x.2 0

/-- One move takes the labelling `a` to `b`: some cell `x` with `a x = 0` and a cell `y` that
shares a side with `x` exchange their labels. The move requires neither a unique zero cell nor a
nonzero label at `y`, so any zero cell may move; boards with `n < 2` have no two side-adjacent
cells and so no move. On configurations with one hole, a move slides a square into the
hole. -/
def Move (n : ℕ) (a b : Fin n × Fin n → ℕ) : Prop :=
  ∃ x y : Fin n × Fin n, (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj x y ∧
    a x = 0 ∧ b = a ∘ Equiv.swap x y

/-- Some sequence of at most `k` moves converts `s` into `t`. -/
def NPuzzleShortestSolutionFeasible (i : NPuzzleShortestSolutionInstance) : Prop :=
  ∃ m ≤ i.2.2.2, ∃ f : ℕ → Fin i.1 × Fin i.1 → ℕ,
    f 0 = config i.1 i.2.1 ∧ f m = config i.1 i.2.2.1 ∧ ∀ j < m, Move i.1 (f j) (f (j + 1))

open Classical in
/-- (n²−1)-PUZZLE SHORTEST SOLUTION as a decision problem over bitstrings. -/
noncomputable def nPuzzleShortestSolutionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NPuzzleShortestSolutionInstance) x with
  | some i => decide (WellFormed i ∧ NPuzzleShortestSolutionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The verifier on decoded values -/

/-- A cell given by its natural-number coordinates. -/
private def coords {n : ℕ} (x : Fin n × Fin n) : ℕ × ℕ := (x.1, x.2)

private theorem coords_injective {n : ℕ} : Function.Injective (coords (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- The label of a board, given row by row, at a cell; `0` outside the board. -/
private def label (a : List (List ℕ)) (z : ℕ × ℕ) : ℕ := (a.getD z.1 []).getD z.2 0

/-- All pairs of indices below the number of rows. -/
private def cells (a : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range a.length).flatMap fun r => (List.range a.length).map fun c => (r, c)

private theorem mem_cells {n : ℕ} {a : List (List ℕ)} (h : a.length = n) (z : ℕ × ℕ) :
    z ∈ cells a ↔ ∃ x : Fin n × Fin n, coords x = z := by
  subst h
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, c, hc, e⟩ => ⟨(⟨r, hr⟩, ⟨c, hc⟩), e⟩,
    fun ⟨x, e⟩ => ⟨x.1, x.1.isLt, x.2, x.2.isLt, e⟩⟩

/-- Two cells share a side: one coordinate agrees and the other differs by one. -/
private def adjacent (x y : ℕ × ℕ) : Bool :=
  (decide (x.1 = y.1) && (decide (x.2 + 1 = y.2) || decide (y.2 + 1 = x.2))) ||
    (decide (x.2 = y.2) && (decide (x.1 + 1 = y.1) || decide (y.1 + 1 = x.1)))

/-- At every cell of `cs`, the board `b` has the label that `a` has once the labels at `x` and `y`
are exchanged. For `x = y` this compares `a` with `b`. -/
private def swapped (cs : List (ℕ × ℕ)) (a b : List (List ℕ)) (x y : ℕ × ℕ) : Bool :=
  cs.all fun z => decide (label b z = label a (if z = x then y else if z = y then x else z))

/-- For some cell of `cs` labelled `0` in `a` and some adjacent cell of `cs`, exchanging their two
labels in `a` gives the labels of `b` at every cell of `cs`. -/
private def slide (cs : List (ℕ × ℕ)) (a b : List (List ℕ)) : Bool :=
  cs.any fun x => cs.any fun y => adjacent x y && decide (label a x = 0) && swapped cs a b x y

/-- The board `a` has `n` rows of length `n` that list each number below `n * n` exactly once
and no other number. -/
private def boardOK (n : ℕ) (a : List (List ℕ)) : Bool :=
  decide (a.length = n) && a.all (fun row => decide (row.length = n)) &&
    decide (a.flatten.dedup = a.flatten) && a.flatten.all (fun v => decide (v < n * n)) &&
    (List.range (cells a).length).all fun v => decide (v ∈ a.flatten)

/-- The check on an instance and a list of boards. The side is positive and both boards of the
instance pass `boardOK`. The first and last board of the list have the labels of the start and of
the target at every cell, where an empty list is read as starting and ending with a board without
rows. Every board of the list but the first results from the one before by a `slide`, and the
number of these slides is at most the move bound. -/
private def check (z : NPuzzleShortestSolutionInstance × List (List (List ℕ))) : Bool :=
  decide (0 < z.1.1) && boardOK z.1.1 z.1.2.1 && boardOK z.1.1 z.1.2.2.1 &&
    decide ((z.2.drop 1).length ≤ z.1.2.2.2) &&
    swapped (cells z.1.2.1) z.1.2.1 (z.2.getD 0 []) (0, 0) (0, 0) &&
    swapped (cells z.1.2.1) z.1.2.2.1 (z.2.getD (z.2.drop 1).length []) (0, 0) (0, 0) &&
    (List.range (z.2.drop 1).length).all fun j =>
      slide (cells z.1.2.1) (z.2.getD j []) (z.2.getD (j + 1) [])

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check boardOK slide swapped adjacent label cells
  fun_prop

private theorem boardOK_iff {n : ℕ} {a : List (List ℕ)} :
    boardOK n a = true ↔ a.length = n ∧ (∀ row ∈ a, row.length = n) ∧
      a.flatten.Perm (List.range (n * n)) := by
  simp only [boardOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
    List.mem_range, and_assoc]
  refine and_congr_right fun hl => and_congr_right fun _ => ?_
  have hc : (cells a).length = n * n := by simp [cells, hl]
  rw [hc]
  constructor
  · rintro ⟨hd, hlt, hm⟩
    exact (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr fun v =>
      ⟨fun h => List.mem_range.mpr (hlt v h), fun h => hm v (List.mem_range.mp h)⟩
  · intro h
    exact ⟨h.nodup_iff.mpr List.nodup_range, fun v hv => List.mem_range.mp (h.mem_iff.mp hv),
      fun v hv => h.mem_iff.mpr (List.mem_range.mpr hv)⟩

private theorem swapped_iff {n : ℕ} {s a b : List (List ℕ)} (h : s.length = n)
    (x y : Fin n × Fin n) :
    swapped (cells s) a b (coords x) (coords y) = true ↔
      config n b = config n a ∘ Equiv.swap x y := by
  simp only [swapped, List.all_eq_true, mem_cells h, forall_exists_index,
    forall_apply_eq_imp_iff, decide_eq_true_eq, funext_iff, Function.comp_apply]
  refine forall_congr' fun z => ?_
  rw [← Equiv.swap_apply_def, ← coords_injective.map_swap]
  rfl

private theorem slide_iff {n : ℕ} {s a b : List (List ℕ)} (h : s.length = n) :
    slide (cells s) a b = true ↔ Move n (config n a) (config n b) := by
  simp only [slide, List.any_eq_true, mem_cells h, Bool.and_eq_true, decide_eq_true_eq]
  have adj (x y : Fin n × Fin n) : adjacent (coords x) (coords y) = true ↔
      (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj x y := by
    simp only [adjacent, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    dsimp only [coords]
    tauto
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, ⟨hadj, hz⟩, hs⟩
    exact ⟨x, y, (adj x y).mp hadj, hz, (swapped_iff h x y).mp hs⟩
  · rintro ⟨x, y, hadj, hz, hs⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, ⟨(adj x y).mpr hadj, hz⟩, (swapped_iff h x y).mpr hs⟩

private theorem check_iff {i : NPuzzleShortestSolutionInstance} {w : List (List (List ℕ))} :
    check (i, w) = true ↔ WellFormed i ∧ w.length - 1 ≤ i.2.2.2 ∧
      config i.1 (w.getD 0 []) = config i.1 i.2.1 ∧
      config i.1 (w.getD (w.length - 1) []) = config i.1 i.2.2.1 ∧
      ∀ j < w.length - 1, Move i.1 (config i.1 (w.getD j [])) (config i.1 (w.getD (j + 1) [])) := by
  have h (hw : WellFormed i) (a b : List (List ℕ)) :
      swapped (cells i.2.1) a b (0, 0) (0, 0) = true ↔ config i.1 b = config i.1 a := by
    let x : Fin i.1 × Fin i.1 := (⟨0, hw.1⟩, ⟨0, hw.1⟩)
    have h := swapped_iff (a := a) (b := b) hw.2.1 x x
    rw [Equiv.swap_self] at h
    exact h
  have hwf : ((0 < i.1 ∧ boardOK i.1 i.2.1 = true) ∧ boardOK i.1 i.2.2.1 = true) ↔
      WellFormed i := by
    simp only [boardOK_iff, WellFormed, and_assoc, Nat.succ_le_iff]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hwf, List.length_drop, and_assoc]
  refine and_congr_right fun hw => ?_
  simp only [h hw, List.all_eq_true, List.mem_range, slide_iff hw.2.1]

private theorem check_sound {i : NPuzzleShortestSolutionInstance} {w : List (List (List ℕ))}
    (h : check (i, w) = true) : WellFormed i ∧ NPuzzleShortestSolutionFeasible i := by
  obtain ⟨hw, hk, h₀, h₁, hm⟩ := check_iff.mp h
  exact ⟨hw, w.length - 1, hk, fun j => config i.1 (w.getD j []), h₀, h₁, hm⟩

/-- The rows of a configuration. -/
private def rowsOf {n : ℕ} (a : Fin n × Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun r => List.ofFn fun c => a (r, c)

private theorem config_rowsOf {n : ℕ} (a : Fin n × Fin n → ℕ) : config n (rowsOf a) = a := by
  funext x
  simp [config, rowsOf, List.getD]

/-- In a board with `n` rows of length `n`, every label of the configuration is an entry of some
row. -/
private theorem config_mem {n : ℕ} {a : List (List ℕ)} (hl : a.length = n)
    (hr : ∀ row ∈ a, row.length = n) (x : Fin n × Fin n) :
    ∃ row ∈ a, config n a x ∈ row := by
  have h₁ : x.1.val < a.length := hl ▸ x.1.isLt
  have h₂ : x.2.val < a[x.1.val].length := by
    rw [hr _ (List.getElem_mem h₁)]
    exact x.2.isLt
  refine ⟨a[x.1.val], List.getElem_mem h₁, ?_⟩
  rw [config, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
  exact List.getElem_mem h₂

private theorem start_length_le (i : NPuzzleShortestSolutionInstance) :
    (bitEncode i.2.1).length ≤ (bitEncode i).length :=
  (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)

private theorem side_le {i : NPuzzleShortestSolutionInstance} (hw : WellFormed i) :
    i.1 ≤ (bitEncode i).length :=
  hw.2.1.symm.le.trans ((PolyRaw.length_le_encode_list i.2.1).trans (start_length_le i))

/-- For a well-formed instance, let `m` moves lead from its start to its target, with `m` at most
its move bound. Then some list of boards passes `check` and has an encoding of length at most the
stated polynomial in `m` and the length of the encoded instance. -/
private theorem check_complete {i : NPuzzleShortestSolutionInstance} (hw : WellFormed i) {m : ℕ}
    (hm : m ≤ i.2.2.2) {f : ℕ → Fin i.1 × Fin i.1 → ℕ} (h₀ : f 0 = config i.1 i.2.1)
    (h₁ : f m = config i.1 i.2.2.1) (hf : ∀ j < m, Move i.1 (f j) (f (j + 1))) :
    ∃ w, check (i, w) = true ∧ (bitEncode w).length ≤ (m + 1) *
      (2 * ((bitEncode i).length *
        (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1)) + 1) := by
  let w := (List.range (m + 1)).map fun j => rowsOf (f j)
  have hlen : w.length - 1 = m := by simp [w]
  have hget (j : ℕ) (hj : j ≤ m) : config i.1 (w.getD j []) = f j := by
    have : w.getD j [] = rowsOf (f j) := by
      simp [w, List.getD, List.getElem?_range (Nat.lt_succ_of_le hj)]
    rw [this, config_rowsOf]
  have hval (j : ℕ) (hj : j ≤ m) (x) : ∃ y, f j x = config i.1 i.2.1 y := by
    induction j generalizing x with
    | zero => exact ⟨x, congrFun h₀ x⟩
    | succ j ih =>
      obtain ⟨u, v, -, -, h⟩ := hf j hj
      rw [h]
      exact ih (Nat.le_of_succ_le hj) _
  have hs := start_length_le i
  have hn := side_le hw
  refine ⟨w, check_iff.mpr ⟨hw, ?_⟩, ?_⟩
  · rw [hlen]
    exact ⟨hm, (hget 0 m.zero_le).trans h₀, (hget m le_rfl).trans h₁, fun j hj => by
      rw [hget j hj.le, hget (j + 1) hj]
      exact hf j hj⟩
  · refine (PolyRaw.length_encode_list_le w _ fun b hb => ?_).trans
      (Nat.mul_le_mul_right _ (by simp [w]))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    refine (PolyRaw.length_encode_list_le _ _ fun row hrow => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [rowsOf] using hn))
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    refine (PolyRaw.length_encode_list_le _ _ fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨y, hy⟩ := hval j (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) (r, c)
    obtain ⟨row, hr, hmem⟩ := config_mem hw.2.1 hw.2.2.1 y
    rw [hy]
    exact (PolyRaw.length_encode_mem_le hmem).trans ((PolyRaw.length_encode_mem_le hr).trans hs)

/-- In a well-formed instance, distinct cells of the start have distinct labels, and some cell of
the start has label `0`. -/
private theorem start_labels {i : NPuzzleShortestSolutionInstance} (hw : WellFormed i) :
    Function.Injective (config i.1 i.2.1) ∧ ∃ x, config i.1 i.2.1 x = 0 := by
  obtain ⟨hn, hl, hr, hp, -⟩ := hw
  have hs (v : ℕ) (hv : v < i.1 * i.1) : ∃ x, config i.1 i.2.1 x = v := by
    obtain ⟨row, hrow, hv⟩ := List.mem_flatten.mp (hp.mem_iff.mpr (List.mem_range.mpr hv))
    obtain ⟨r, hr', rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
    refine ⟨(⟨r, hl ▸ hr'⟩, ⟨c, hr _ hrow ▸ hc⟩), ?_⟩
    rw [config, List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hc]
  refine ⟨?_, hs 0 (Nat.mul_pos hn hn)⟩
  have hinj := Finset.injOn_of_surjOn_of_card_le (s := Finset.univ)
    (t := Finset.range (i.1 * i.1)) (config i.1 i.2.1) (fun x _ => ?_) (fun v hv => ?_) (by simp)
  · simpa using hinj
  · obtain ⟨row, hrow, hx⟩ := config_mem hl hr x
    simpa using hp.mem_iff.mp (List.mem_flatten.mpr ⟨row, hrow, hx⟩)
  · obtain ⟨x, hx⟩ := hs v (by simpa using hv)
    exact ⟨x, by simp, hx⟩

/-- An exact move count, with induction exposing the first move. -/
private inductive Steps (n : ℕ) : ℕ → (Fin n × Fin n → ℕ) → (Fin n × Fin n → ℕ) → Prop
  | nil (a) : Steps n 0 a a
  | cons {m a b c} : Move n a b → Steps n m b c → Steps n (m + 1) a c

private theorem steps_iff {n m : ℕ} {a b : Fin n × Fin n → ℕ} :
    Steps n m a b ↔ ∃ f : ℕ → Fin n × Fin n → ℕ,
      f 0 = a ∧ f m = b ∧ ∀ j < m, Move n (f j) (f (j + 1)) := by
  constructor
  · intro h
    induction h with
    | nil a => exact ⟨fun _ => a, rfl, rfl, by omega⟩
    | @cons m a b c hab _ ih =>
      obtain ⟨f, h₀, hm, hmove⟩ := ih
      let g : ℕ → Fin n × Fin n → ℕ
        | 0 => a
        | j + 1 => f j
      refine ⟨g, rfl, hm, fun j hj => ?_⟩
      cases j with
      | zero => simpa only [g, h₀] using hab
      | succ j => exact hmove j (Nat.lt_of_succ_lt_succ hj)
  · induction m generalizing a with
    | zero =>
      rintro ⟨f, h₀, h₁, _⟩
      rw [← h₀, ← h₁]
      exact .nil _
    | succ m ih =>
      rintro ⟨f, h₀, hm, hmove⟩
      have hfirst : Move n a (f 1) := h₀ ▸ hmove 0 (Nat.zero_lt_succ _)
      exact .cons hfirst (ih ⟨fun j => f (j + 1), rfl, hm,
        fun j hj => hmove (j + 1) (Nat.succ_lt_succ hj)⟩)

/-! ### Bounded walks of the hole -/

open SimpleGraph

private abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) := pathGraph n □ pathGraph n

/-- The permutation pulling the labels at the end of a walk back to their initial cells. -/
private def pullback {n : ℕ} {u v : Fin n × Fin n} : (grid n).Walk u v → Equiv.Perm (Fin n × Fin n)
  | .nil => 1
  | .cons (v := w) _ p => Equiv.swap u w * pullback p

private theorem pullback_append {n : ℕ} {u v w : Fin n × Fin n}
    (p : (grid n).Walk u v) (q : (grid n).Walk v w) :
    pullback (p.append q) = pullback p * pullback q := by
  induction p with
  | nil => simp [pullback]
  | cons h p ih => simp [pullback, ih, mul_assoc]

private theorem pullback_reverse {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    pullback p.reverse = (pullback p)⁻¹ := by
  induction p with
  | nil => simp [pullback]
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons, pullback_append, ih]
    simp [pullback, mul_inv_rev, Equiv.swap_comm v u]

private theorem pullback_hole {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    pullback p v = u := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [pullback, Equiv.Perm.mul_apply, ih]

private theorem pullback_fixed {n : ℕ} {u v z : Fin n × Fin n} (p : (grid n).Walk u v)
    (hz : z ∉ p.support) : pullback p z = z := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    have hz₁ : z ≠ u := by
      rintro rfl
      exact hz (Walk.cons h p).start_mem_support
    have hz₂ : z ∉ p.support := fun hm => hz (List.mem_cons_of_mem u hm)
    have hz₃ : z ≠ v := fun e => hz₂ (e ▸ p.start_mem_support)
    simp [pullback, Equiv.Perm.mul_apply, ih hz₂, Equiv.swap_apply_of_ne_of_ne hz₁ hz₃]

private theorem steps_of_walk {n : ℕ} {u v : Fin n × Fin n} {a : Fin n × Fin n → ℕ}
    (p : (grid n).Walk u v) (hz : a u = 0) :
    Steps n p.length a (a ∘ pullback p) := by
  induction p generalizing a with
  | nil => exact .nil _
  | @cons u v w h p ih =>
    let b := a ∘ Equiv.swap u v
    have hb : b v = 0 := by simpa [b] using hz
    exact .cons ⟨u, v, h, hz, rfl⟩ (ih hb)

private theorem walk_of_steps {n m : ℕ} {a b : Fin n × Fin n → ℕ} (h : Steps n m a b)
    (ha : Function.Injective a) {u : Fin n × Fin n} (hz : a u = 0) :
    ∃ (v : Fin n × Fin n) (p : (grid n).Walk u v), p.length = m ∧ b = a ∘ pullback p := by
  induction h generalizing u with
  | nil a => exact ⟨u, .nil, rfl, rfl⟩
  | @cons m a b c hab _ ih =>
    obtain ⟨x, y, hadj, hx, he⟩ := hab
    have hxu : x = u := ha (hx.trans hz.symm)
    have hy : b y = 0 := by simpa [he] using hx
    have hb : Function.Injective b := he ▸ ha.comp (Equiv.swap x y).injective
    obtain ⟨v, p, hlen, hp⟩ := ih hb hy
    subst u
    refine ⟨v, .cons hadj p, by simp [hlen], ?_⟩
    rw [hp, he]
    rfl

private theorem length_parity {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    (u.1.val + u.2.val + p.length) % 2 = (v.1.val + v.2.val) % 2 := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    simp only [grid, boxProd_adj, pathGraph_adj, Fin.ext_iff] at h
    have he : (u.1.val + u.2.val + 1) % 2 = (v.1.val + v.2.val) % 2 := by omega
    rw [Walk.length_cons]
    omega

private theorem pullback_sign {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    Equiv.Perm.sign (pullback p) = (-1) ^ p.length := by
  induction p with
  | nil => simp [pullback]
  | cons h p ih =>
    rw [pullback, map_mul, Equiv.Perm.sign_swap h.ne, ih, Walk.length_cons, pow_succ, mul_comm]

private theorem pullback_loop_even {n : ℕ} {u : Fin n × Fin n} (p : (grid n).Walk u u) :
    Equiv.Perm.sign (pullback p) = 1 := by
  have hp := length_parity p
  have h : p.length = 2 * (p.length / 2) := by omega
  rw [pullback_sign, h, pow_mul]
  norm_num

/-- Move upwards in the numerical order on the vertices of a path graph. -/
private theorem increasing_walk {n : ℕ} (a b : Fin n) (hab : a.val ≤ b.val) :
    ∃ p : (pathGraph n).Walk a b, p.length = b.val - a.val ∧
      ∀ x ∈ p.support, a.val ≤ x.val ∧ x.val ≤ b.val := by
  suffices h : ∀ d (b : Fin n), b.val = a.val + d →
      ∃ p : (pathGraph n).Walk a b, p.length = d ∧
        ∀ x ∈ p.support, a.val ≤ x.val ∧ x.val ≤ b.val from
    h _ _ (by omega)
  intro d
  induction d with
  | zero =>
    intro b hb
    obtain rfl : b = a := Fin.ext (by simpa using hb)
    exact ⟨.nil, rfl, by simp⟩
  | succ d ih =>
    intro b hb
    let z : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
    have hz : z.val + 1 = b.val := by simpa [z, Nat.add_assoc] using hb.symm
    obtain ⟨p, hlen, hs⟩ := ih z rfl
    let e : (pathGraph n).Adj z b := pathGraph_adj.mpr (Or.inl hz)
    refine ⟨p.concat e, by simp [hlen], fun x hx => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have h := hs x hx
      omega
    · omega

private abbrev corner {n : ℕ} (hn : 0 < n) : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)

/-- Traverse the top row, then descend the column of the destination. -/
private theorem corner_walk {n : ℕ} (hn : 0 < n) (x : Fin n × Fin n) :
    ∃ p : (grid n).Walk (corner hn) x, p.length = x.1.val + x.2.val ∧
      ∀ z ∈ p.support, (z.1.val = 0 ∧ z.2.val ≤ x.2.val) ∨
        (z.2 = x.2 ∧ z.1.val ≤ x.1.val) := by
  let zero : Fin n := ⟨0, hn⟩
  let across : pathGraph n →g grid n :=
    ⟨fun c => (zero, c), fun h => boxProd_adj_right.mpr h⟩
  let down : pathGraph n →g grid n :=
    ⟨fun r => (r, x.2), fun h => boxProd_adj_left.mpr h⟩
  obtain ⟨p, hp, hps⟩ := increasing_walk zero x.2 (Nat.zero_le _)
  obtain ⟨q, hq, hqs⟩ := increasing_walk zero x.1 (Nat.zero_le _)
  refine ⟨(p.map across).append (q.map down), ?_, ?_⟩
  · rw [Walk.length_append, Walk.length_map, Walk.length_map, hp, hq]
    change x.2.val - 0 + (x.1.val - 0) = x.1.val + x.2.val
    omega
  · intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rw [Walk.support_map] at hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      exact Or.inl ⟨rfl, (hps c hc).2⟩
    · rw [Walk.support_map] at hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      exact Or.inr ⟨rfl, (hqs r hr).2⟩

private abbrev MarkedTiles (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)

/-- Apply a cell permutation to three marked cells. -/
private def mark {n : ℕ} (p : Equiv.Perm (Fin n × Fin n)) (x : MarkedTiles n) :
    MarkedTiles n := (p x.1, p x.2.1, p x.2.2)

private theorem mark_mul {n : ℕ} (p q : Equiv.Perm (Fin n × Fin n)) (x : MarkedTiles n) :
    mark (p * q) x = mark p (mark q x) := rfl

/-- The finite graph tracking just the hole and three particular tiles. -/
private def markedGrid (n : ℕ) : SimpleGraph ((Fin n × Fin n) × MarkedTiles n) where
  Adj x y := (grid n).Adj x.1 y.1 ∧ mark (Equiv.swap x.1 y.1) y.2 = x.2
  symm.symm := by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rw [← h.2, Equiv.swap_comm y.1 x.1]
    simp [mark, Equiv.swap_apply_self]
  loopless.irrefl := by
    intro x h
    exact (grid n).loopless.irrefl x.1 h.1

private theorem walk_marks {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v)
    (x : MarkedTiles n) :
    (markedGrid n).Reachable (u, mark (pullback p) x) (v, x) := by
  induction p with
  | nil => exact .rfl
  | @cons u v w h p ih =>
    have e : (markedGrid n).Adj (u, mark (pullback (.cons h p)) x) (v, mark (pullback p) x) :=
      ⟨h, rfl⟩
    exact e.reachable.trans ih

private theorem unmark_walk {n : ℕ} {x y : (Fin n × Fin n) × MarkedTiles n}
    (p : (markedGrid n).Walk x y) :
    ∃ q : (grid n).Walk x.1 y.1, q.length = p.length ∧ mark (pullback q) y.2 = x.2 := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons h p ih =>
    obtain ⟨q, hlen, hmark⟩ := ih
    refine ⟨.cons h.1 q, by simp [hlen], ?_⟩
    rw [pullback, mark_mul, hmark]
    exact h.2

/-- Shorten a walk while preserving its action on three marked cells. -/
private theorem short_marked_walk {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v)
    (x : MarkedTiles n) :
    ∃ q : (grid n).Walk u v, q.length ≤ n ^ 8 ∧ mark (pullback q) x = mark (pullback p) x := by
  obtain ⟨w⟩ := walk_marks p x
  obtain ⟨q, hq, hm⟩ := unmark_walk w.toPath.val
  have hl := w.toPath.property.length_lt
  have hc : Fintype.card ((Fin n × Fin n) × MarkedTiles n) = n ^ 8 := by
    simp only [MarkedTiles, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨q, by rw [hq]; exact (hl.trans_eq hc).le, hm⟩

/-- The cycle sending the first marked cell to the second, then the third. -/
private def rotation {n : ℕ} (a b c : Fin n × Fin n) : Equiv.Perm (Fin n × Fin n) :=
  Equiv.swap a b * Equiv.swap b c

private theorem rotation_first {n : ℕ} {a b c : Fin n × Fin n} (hab : a ≠ b) (hac : a ≠ c) :
    rotation a b c a = b := by
  simp [rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]

private theorem rotation_fixed {n : ℕ} {a b c x : Fin n × Fin n} (ha : x ≠ a) (hb : x ≠ b)
    (hc : x ≠ c) : rotation a b c x = x := by
  simp [rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

private theorem rotation_cycle {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rotation a b c = rotation b c a := by
  apply Equiv.ext
  intro x
  by_cases h₁ : x = a <;> by_cases h₂ : x = b <;> by_cases h₃ : x = c <;>
    simp_all [rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Ne.symm]

private theorem rotation_inverse {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (rotation a b c)⁻¹ = rotation a c b := by
  rw [rotation_cycle hac hab hbc.symm]
  unfold rotation
  rw [mul_inv_rev]
  simp [Equiv.swap_comm a b, Equiv.swap_comm b c]

private theorem rotation_conj {n : ℕ} (p : Equiv.Perm (Fin n × Fin n)) (a b c : Fin n × Fin n) :
    p * rotation a b c * p⁻¹ = rotation (p a) (p b) (p c) := by
  apply Equiv.ext
  intro x
  obtain ⟨z, rfl⟩ := p.surjective x
  simp only [rotation, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    p.injective.swap_apply]

/-- A rotation occurs by conjugating a short loop with a loop at the same corner. -/
private def HasRotation {n : ℕ} (root a b c : Fin n × Fin n) : Prop :=
  ∃ (x y z : Fin n × Fin n) (p q : (grid n).Walk root root),
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p.length ≤ 4 * n + 4 ∧
    pullback p = rotation x y z ∧
    pullback q x = a ∧ pullback q y = b ∧ pullback q z = c

private theorem HasRotation.cycle {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    HasRotation r b c a := by
  obtain ⟨x, y, z, p, q, hxy, hxz, hyz, hlen, hp, ha, hb, hc⟩ := h
  exact ⟨y, z, x, p, q, hyz, hxy.symm, hxz.symm, hlen,
    hp.trans (rotation_cycle hxy hxz hyz), hb, hc, ha⟩

private theorem HasRotation.flip {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    HasRotation r a c b := by
  obtain ⟨x, y, z, p, q, hxy, hxz, hyz, hlen, hp, ha, hb, hc⟩ := h
  exact ⟨x, z, y, p.reverse, q, hxz, hxy, hyz.symm, by simpa using hlen,
    by rw [pullback_reverse, hp, rotation_inverse hxy hxz hyz], ha, hc, hb⟩

private theorem HasRotation.swap_first {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    HasRotation r b a c := h.flip.cycle.cycle

private theorem HasRotation.short {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    ∃ w : (grid n).Walk r r, w.length ≤ 2 * n ^ 8 + (4 * n + 4) ∧
      pullback w = rotation a b c := by
  obtain ⟨x, y, z, p, q, _, _, _, hlen, hp, ha, hb, hc⟩ := h
  obtain ⟨q', hq', hm⟩ := short_marked_walk q (x, y, z)
  obtain ⟨he, he'⟩ := Prod.mk.inj hm
  obtain ⟨hf, hg⟩ := Prod.mk.inj he'
  refine ⟨(q'.append p).append q'.reverse, ?_, ?_⟩
  · simp only [Walk.length_append, Walk.length_reverse]
    omega
  · rw [pullback_append, pullback_append, pullback_reverse, hp, rotation_conj]
    change pullback q' x = pullback q x at he
    change pullback q' y = pullback q y at hf
    change pullback q' z = pullback q z at hg
    rw [he, hf, hg, ha, hb, hc]

private theorem HasRotation.conj {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c)
    (p : (grid n).Walk r r) :
    HasRotation r (pullback p a) (pullback p b) (pullback p c) := by
  obtain ⟨x, y, z, w, q, hxy, hxz, hyz, hlen, hw, ha, hb, hc⟩ := h
  exact ⟨x, y, z, w, p.append q, hxy, hxz, hyz, hlen, hw,
    by simp [pullback_append, Equiv.Perm.mul_apply, ha],
    by simp [pullback_append, Equiv.Perm.mul_apply, hb],
    by simp [pullback_append, Equiv.Perm.mul_apply, hc]⟩

/-- All rotations among distinct members of the set are available. -/
private def Filled {n : ℕ} (root : Fin n × Fin n) (s : Finset (Fin n × Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → HasRotation root a b c

private theorem fill_three {n : ℕ} {r a b c : Fin n × Fin n}
    (h : HasRotation r a b c) : Filled r ({a, b, c} : Finset (Fin n × Fin n)) := by
  intro x hx y hy z hz hxy hxz hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | contradiction | exact h | exact h.cycle | exact h.cycle.cycle |
      exact h.flip | exact h.flip.cycle | exact h.flip.cycle.cycle

private theorem fill_insert {n : ℕ} {r x a b : Fin n × Fin n} {s : Finset (Fin n × Fin n)}
    (hs : Filled r s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hx : x ∉ s)
    (h : HasRotation r x a b) : Filled r (insert x s) := by
  have spread {i j k : Fin n × Fin n} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hrot : HasRotation r x i j) :
      HasRotation r x i k := by
    obtain ⟨p, _, hp⟩ := (hs i hi k hk j hj hik hij hjk.symm).short
    have hxi : x ≠ i := fun h => hx (h ▸ hi)
    have hxj : x ≠ j := fun h => hx (h ▸ hj)
    have hxk : x ≠ k := fun h => hx (h ▸ hk)
    have heq : rotation i k j j = i := by
      simp [rotation, Equiv.Perm.mul_apply]
    have hmove := hrot.conj p
    rw [hp, rotation_fixed hxi hxk hxj, rotation_first hik hij, heq] at hmove
    exact hmove.flip
  have join (i : Fin n × Fin n) (hi : i ∈ s) (j : Fin n × Fin n) (hj : j ∈ s) (hij : i ≠ j) :
      HasRotation r x i j := by
    by_cases hia : i = a
    · subst i
      by_cases hjb : j = b
      · simpa [hjb] using h
      · exact spread ha hb hj hab hij (Ne.symm hjb) h
    · have hxi : HasRotation r x i a := by
        by_cases hib : i = b
        · simpa [hib] using h.flip
        · exact (spread ha hb hi hab (Ne.symm hia) (Ne.symm hib) h).flip
      by_cases hja : j = a
      · simpa [hja] using hxi
      · exact spread hi ha hj hia hij (Ne.symm hja) hxi
  intro i hi j hj k hk hij hik hjk
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · exact join j ((Finset.mem_insert.mp hj).resolve_left hij.symm) k
      ((Finset.mem_insert.mp hk).resolve_left hik.symm) hjk
  · rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (join i hi' k ((Finset.mem_insert.mp hk).resolve_left hjk.symm) hik).swap_first
    · rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact (join i hi' j hj' hij).cycle
      · exact hs i hi' j hj' k hk' hij hik hjk

private theorem fill_join {n : ℕ} {r x a b : Fin n × Fin n} {s : Finset (Fin n × Fin n)}
    (hs : Filled r s) (hcard : 2 < s.card) (hx : x ∈ s)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) (h : HasRotation r x a b) :
    Filled r (insert b (insert a s)) := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    by_cases hb : b ∈ s
    · simpa only [Finset.insert_eq_of_mem hb] using hs
    · exact fill_insert hs hx ha hxa hb h.cycle.cycle
  · by_cases hb : b ∈ s
    · have hmem : b ∈ insert a s := Finset.mem_insert_of_mem hb
      rw [Finset.insert_eq_of_mem hmem]
      exact fill_insert hs hb hx hxb.symm ha h.cycle
    · have herase : 1 < (s.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp herase
      obtain ⟨hux, hu⟩ := Finset.mem_erase.mp hu
      obtain ⟨hvx, hv⟩ := Finset.mem_erase.mp hv
      have hua : u ≠ a := fun e => ha (e ▸ hu)
      have hub : u ≠ b := fun e => hb (e ▸ hu)
      have hva : v ≠ a := fun e => ha (e ▸ hv)
      have hvb : v ≠ b := fun e => hb (e ▸ hv)
      obtain ⟨p, _, hp⟩ := h.short
      have hnew := (hs x hx u hu v hv hux.symm hvx.symm huv).conj p
      rw [hp, rotation_first hxa hxb, rotation_fixed hux hua hub,
        rotation_fixed hvx hva hvb] at hnew
      exact fill_insert (fill_insert hs hu hv huv ha hnew) (Finset.mem_insert_of_mem hx)
        (Finset.mem_insert_self _ _) hxa (fun h => (Finset.mem_insert.mp h).elim hab.symm hb)
        h.cycle.cycle

private abbrev cell {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) : Fin n × Fin n :=
  (⟨i, hi⟩, ⟨j, hj⟩)

private abbrev squareTopRight {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Fin n × Fin n := cell i (j + 1) (by omega) hj

private abbrev squareBottomRight {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Fin n × Fin n := cell (i + 1) (j + 1) hi hj

private abbrev squareBottomLeft {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Fin n × Fin n := cell (i + 1) j hi (by omega)

private theorem square_rotation {n : ℕ} (hn : 0 < n) (i j : ℕ)
    (hi : i + 1 < n) (hj : j + 1 < n) :
    HasRotation (corner hn) (squareTopRight i j hi hj) (squareBottomRight i j hi hj)
      (squareBottomLeft i j hi hj) := by
  let u : Fin n × Fin n := cell i j (by omega) (by omega)
  let a := squareTopRight i j hi hj
  let b := squareBottomRight i j hi hj
  let c := squareBottomLeft i j hi hj
  have hua : u ≠ a := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.2.val) h
    change j = j + 1 at this
    omega
  have hub : u ≠ b := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have huc : u ≠ c := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have hac : a ≠ c := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have hbc : b ≠ c := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.2.val) h
    change j + 1 = j at this
    omega
  have e₁ : (grid n).Adj u a := boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have e₂ : (grid n).Adj a b := boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have e₃ : (grid n).Adj b c := boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inr rfl))
  have e₄ : (grid n).Adj c u := boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inr rfl))
  let q : (grid n).Walk u u := .cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil)))
  have he : pullback q = rotation a b c := by
    apply Equiv.ext
    intro x
    by_cases h₁ : x = u
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hua, hub, huc]
    by_cases h₂ : x = a
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hua, hub, hab, hac, Ne.symm]
    by_cases h₃ : x = b
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hub, huc, hac, hbc, Ne.symm]
    by_cases h₄ : x = c
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hua, hub, huc]
    simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      h₁, h₂, h₃, h₄]
  obtain ⟨p, hlen, hs⟩ := corner_walk hn u
  have ha : a ∉ p.support := by
    intro hm
    rcases hs a hm with ⟨_, h⟩ | ⟨h, _⟩
    · change j + 1 ≤ j at h
      omega
    · have he := congrArg Fin.val h
      change j + 1 = j at he
      omega
  have hb : b ∉ p.support := by
    intro hm
    rcases hs b hm with ⟨h, _⟩ | ⟨_, h⟩
    · change i + 1 = 0 at h
      omega
    · change i + 1 ≤ i at h
      omega
  have hc : c ∉ p.support := by
    intro hm
    rcases hs c hm with ⟨h, _⟩ | ⟨_, h⟩
    · change i + 1 = 0 at h
      omega
    · change i + 1 ≤ i at h
      omega
  refine ⟨a, b, c, (p.append q).append p.reverse, .nil, hab, hac, hbc, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [Walk.length_append, Walk.length_reverse, hlen]
    change i + j + 4 + (i + j) ≤ 4 * n + 4
    omega
  · rw [pullback_append, pullback_append, pullback_reverse, he, rotation_conj,
      pullback_fixed p ha, pullback_fixed p hb, pullback_fixed p hc]

private theorem square_distinct {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    squareTopRight i j hi hj ≠ squareBottomRight i j hi hj ∧
    squareTopRight i j hi hj ≠ squareBottomLeft i j hi hj ∧
    squareBottomRight i j hi hj ≠ squareBottomLeft i j hi hj := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at h
    omega
  · intro h
    have h := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at h
    omega
  · intro h
    have h := congrArg (fun x : Fin n × Fin n => x.2.val) h
    change j + 1 = j at h
    omega

/-- Square rotations generate all rotations of three cells other than the corner. -/
private theorem all_rotations {n : ℕ} (hn : 0 < n) (h₂ : 2 ≤ n) :
    Filled (corner hn) (Finset.univ.erase (corner hn)) := by
  classical
  let a := squareTopRight 0 0 (by omega) (by omega : 0 + 1 < n)
  let b := squareBottomRight 0 0 (by omega) (by omega : 0 + 1 < n)
  let c := squareBottomLeft 0 0 (by omega) (by omega : 0 + 1 < n)
  let candidates := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter fun s =>
    a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ 2 < s.card ∧ Filled (corner hn) s
  have hinit : ({a, b, c} : Finset (Fin n × Fin n)) ∈ candidates := by
    obtain ⟨hab, hac, hbc⟩ := square_distinct 0 0 (by omega) (by omega : 0 + 1 < n)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp, by simp, ?_, ?_⟩
    · exact Finset.two_lt_card.mpr ⟨a, by simp, b, by simp, c, by simp, hab, hac, hbc⟩
    · exact fill_three (square_rotation hn 0 0 (by omega) (by omega))
  obtain ⟨s, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_, hinit⟩
  obtain ⟨ha, hb, hc, hcard, hfill⟩ := (Finset.mem_filter.mp hS).2
  have close {x y z : Fin n × Fin n} (hx : x ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hrot : HasRotation (corner hn) x y z) : y ∈ s ∧ z ∈ s := by
    let t := insert z (insert y s)
    have hst : s ⊆ t := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    have ht : t ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hst ha, hst hb, hst hc, hcard.trans_le (Finset.card_le_card hst),
        fill_join hfill hcard hx hxy hxz hyz hrot⟩
    have he := Finset.eq_of_subset_of_card_le hst (hmax t ht)
    rw [he]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
  have squares (d : ℕ) : ∀ i j (hi : i + 1 < n) (hj : j + 1 < n), i + j = d →
      squareTopRight i j hi hj ∈ s ∧ squareBottomRight i j hi hj ∈ s ∧
        squareBottomLeft i j hi hj ∈ s := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hi hj hd
      obtain ⟨h₁, h₂, h₃⟩ := square_distinct i j hi hj
      have hrot := square_rotation hn i j hi hj
      cases j with
      | zero =>
        cases i with
        | zero => exact ⟨ha, hb, hc⟩
        | succ i =>
          have hm := (ih (i + 0) (by omega) i 0 (by omega) hj rfl).2.1
          obtain ⟨hb', hc'⟩ := close hm h₁ h₂ h₃ hrot
          exact ⟨hm, hb', hc'⟩
      | succ j =>
        have hm := (ih (i + j) (by omega) i j hi (by omega) rfl).2.1
        obtain ⟨ha', hb'⟩ := close hm h₂.symm h₃.symm h₁ hrot.cycle.cycle
        exact ⟨ha', hb', hm⟩
  have covers : ∀ x : Fin n × Fin n, x ≠ corner hn → x ∈ s := by
    rintro ⟨i, j⟩ h
    have hi := i.isLt
    have hj := j.isLt
    by_cases his : i.val + 1 < n
    · by_cases hjz : j.val = 0
      · have hiz : i.val ≠ 0 := by
          intro hz
          exact h (Prod.ext (Fin.ext hz) (Fin.ext hjz))
        have hip : i.val - 1 + 1 < n := by omega
        have hjp : 0 + 1 < n := by omega
        have he : squareBottomLeft (i.val - 1) 0 hip hjp = (i, j) :=
          Prod.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega)) (Fin.ext hjz.symm)
        rw [← he]
        exact (squares _ _ _ hip hjp rfl).2.2
      · have hjp : j.val - 1 + 1 < n := by omega
        have he : squareTopRight i.val (j.val - 1) his hjp = (i, j) :=
          Prod.ext rfl (Fin.ext (by change j.val - 1 + 1 = j.val; omega))
        rw [← he]
        exact (squares _ _ _ his hjp rfl).1
    · have hip : i.val - 1 + 1 < n := by omega
      by_cases hjz : j.val = 0
      · have hjp : 0 + 1 < n := by omega
        have he : squareBottomLeft (i.val - 1) 0 hip hjp = (i, j) :=
          Prod.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega)) (Fin.ext hjz.symm)
        rw [← he]
        exact (squares _ _ _ hip hjp rfl).2.2
      · have hjp : j.val - 1 + 1 < n := by omega
        have he : squareBottomRight (i.val - 1) (j.val - 1) hip hjp = (i, j) :=
          Prod.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega))
            (Fin.ext (by change j.val - 1 + 1 = j.val; omega))
        rw [← he]
        exact (squares _ _ _ hip hjp rfl).2.1
  intro x hx y hy z hz
  exact hfill x (covers x (Finset.mem_erase.mp hx).1) y (covers y (Finset.mem_erase.mp hy).1)
    z (covers z (Finset.mem_erase.mp hz).1)

/-- The bound for one rotated triple includes an outward and a return walk. -/
private def rotationBound (n : ℕ) : ℕ := 2 * n ^ 8 + (4 * n + 4)

/-- Every even permutation fixing the corner can be performed using a bounded number of moves. -/
private theorem even_walk {n : ℕ} {r : Fin n × Fin n}
    (hfill : Filled r (Finset.univ.erase r)) (p : Equiv.Perm (Fin n × Fin n))
    (hroot : p r = r) (heven : Equiv.Perm.sign p = 1) :
    ∃ w : (grid n).Walk r r, w.length ≤ p.support.card * rotationBound n ∧ pullback w = p := by
  suffices h : ∀ k (p : Equiv.Perm (Fin n × Fin n)), p.support.card = k → p r = r →
      Equiv.Perm.sign p = 1 →
      ∃ w : (grid n).Walk r r, w.length ≤ p.support.card * rotationBound n ∧ pullback w = p from
    h _ p rfl hroot heven
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hk hroot heven
    by_cases hp : p = 1
    · subst p
      exact ⟨.nil, by simp, rfl⟩
    have hcard : 2 < p.support.card := by
      have h₂ := Equiv.Perm.two_le_card_support_of_ne_one hp
      by_contra h
      have he : p.support.card = 2 := by omega
      have hsign := (Equiv.Perm.card_support_eq_two.mp he).sign_eq
      exact (by decide : (-1 : ℤˣ) ≠ 1) (hsign.symm.trans heven)
    obtain ⟨x, hx, _, _, _, _, _, _, _⟩ := Finset.two_lt_card.mp hcard
    let y := p x
    have hy : y ∈ p.support := Equiv.Perm.apply_mem_support.mpr hx
    have hxy : x ≠ y := (Equiv.Perm.mem_support.mp hx).symm
    have hye : y ∈ p.support.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hpos : 0 < ((p.support.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem hye, Finset.card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hzy, hzx, hz⟩ := by
      simpa only [Finset.mem_erase, and_assoc] using hz
    have notRoot {z} (hz : z ∈ p.support) : z ≠ r := by
      rintro rfl
      exact (Equiv.Perm.mem_support.mp hz) hroot
    have mem {z} (hz : z ∈ p.support) : z ∈ Finset.univ.erase r := by
      simp [notRoot hz]
    obtain ⟨q, hq, hqperm⟩ := (hfill y (mem hy) x (mem hx) z (mem hz)
      hxy.symm hzy.symm hzx.symm).short
    let p' := rotation y x z * p
    have hsign : Equiv.Perm.sign p' = 1 := by
      simp [p', rotation, Equiv.Perm.sign_swap hxy.symm, Equiv.Perm.sign_swap hzx.symm, heven]
    have hfix : p' r = r := by
      simp [p', Equiv.Perm.mul_apply, hroot,
        rotation_fixed (notRoot hy).symm (notRoot hx).symm (notRoot hz).symm]
    have hsub : p'.support ⊆ p.support := by
      intro u hu
      by_contra h
      have hfixu : p u = u := by simpa [Equiv.Perm.mem_support] using h
      have ne {v} (hv : v ∈ p.support) : u ≠ v := fun e => h (e ▸ hv)
      exact (Equiv.Perm.mem_support.mp hu) (by
        simp [p', Equiv.Perm.mul_apply, hfixu, rotation_fixed (ne hy) (ne hx) (ne hz)])
    have hstrict : p'.support.card < p.support.card := by
      refine Finset.card_lt_card ⟨hsub, fun h => ?_⟩
      have hxm := h hx
      exact (Equiv.Perm.mem_support.mp hxm) (by
        change rotation y x z y = x
        exact rotation_first hxy.symm hzy.symm)
    obtain ⟨w, hw, hwperm⟩ := ih _ (hstrict.trans_eq hk) p' rfl hfix hsign
    refine ⟨q.reverse.append w, ?_, ?_⟩
    · rw [Walk.length_append, Walk.length_reverse]
      calc
        q.length + w.length ≤ rotationBound n + p'.support.card * rotationBound n :=
          Nat.add_le_add hq hw
        _ = (p'.support.card + 1) * rotationBound n := by simp [Nat.add_mul, Nat.add_comm]
        _ ≤ p.support.card * rotationBound n := Nat.mul_le_mul_right _ hstrict
    · rw [pullback_append, pullback_reverse, hqperm, hwperm]
      simp [p']

private def moveBound (n : ℕ) : ℕ := n * n * rotationBound n + 4 * n

/-- Replace a walk by one with the same total permutation and polynomial length. -/
private theorem shorten_walk {n : ℕ} (hn : 1 ≤ n) {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    ∃ q : (grid n).Walk u v, q.length ≤ moveBound n ∧ pullback q = pullback p := by
  by_cases h₂ : 2 ≤ n
  · obtain ⟨a, ha, _⟩ := corner_walk hn u
    obtain ⟨b, hb, _⟩ := corner_walk hn v
    let w := (a.append p).append b.reverse
    obtain ⟨w', hwlen, hw⟩ :=
      even_walk (all_rotations hn h₂) (pullback w) (pullback_hole w) (pullback_loop_even w)
    have hs : (pullback w).support.card ≤ n * n := by
      simpa using (Finset.card_le_univ (pullback w).support)
    have hl := hwlen.trans (Nat.mul_le_mul_right (rotationBound n) hs)
    refine ⟨(a.reverse.append w').append b, ?_, ?_⟩
    · simp only [moveBound, Walk.length_append, Walk.length_reverse, ha, hb]
      have := u.1.isLt
      have := u.2.isLt
      have := v.1.isLt
      have := v.2.isLt
      omega
    · simp only [pullback_append, pullback_reverse, hw, w]
      group
  · have h : n = 1 := by omega
    subst n
    have hp : p.length = 0 := Walk.length_eq_zero_iff.mpr p.nil_of_subsingleton
    exact ⟨p, by simp [hp], rfl⟩

/-- A feasible well-formed pair has a run of moves within both the budget and the board-size
bound. -/
private theorem short_run {i : NPuzzleShortestSolutionInstance} (hw : WellFormed i)
    (hf : NPuzzleShortestSolutionFeasible i) :
    ∃ m ≤ i.2.2.2, m ≤ moveBound i.1 ∧ ∃ f : ℕ → Fin i.1 × Fin i.1 → ℕ,
      f 0 = config i.1 i.2.1 ∧ f m = config i.1 i.2.2.1 ∧ ∀ j < m, Move i.1 (f j) (f (j + 1)) := by
  obtain ⟨m, hk, hf⟩ := hf
  by_cases h : m ≤ moveBound i.1
  · exact ⟨m, hk, h, hf⟩
  obtain ⟨hi, x, hzero⟩ := start_labels hw
  obtain ⟨v, p, hp, hperm⟩ := walk_of_steps (steps_iff.mpr hf) hi hzero
  obtain ⟨q, hqlen, hqperm⟩ := shorten_walk hw.1 p
  have hsteps := steps_of_walk q hzero
  rw [hqperm, ← hperm] at hsteps
  exact ⟨q.length, (hqlen.trans (Nat.le_of_lt (Nat.lt_of_not_ge h))).trans hk, hqlen,
    steps_iff.mp hsteps⟩

private theorem moveBound_mono : Monotone moveBound := by
  intro a b h
  unfold moveBound rotationBound
  gcongr

/-- **(n²−1)-PUZZLE SHORTEST SOLUTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem nPuzzleShortestSolution_mem_NP :
    nPuzzleShortestSolutionDec ∈ Cslib.Complexity.NP
    := by
  let X : Polynomial ℕ := Polynomial.X
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cb := polyCanonical_list (polyCanonical_list cn)
  have db := polyDecodable_list (polyDecodable_list dn)
  let X : Polynomial ℕ := Polynomial.X
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cb (polyCanonical_prod cb cn)))
    (polyDecodable_prod dn (polyDecodable_prod db (polyDecodable_prod db dn)))
    (polyCanonical_list cb) (polyDecodable_list db)
    (P := fun i => WellFormed i ∧ NPuzzleShortestSolutionFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound)
    ((X * X * (2 * X ^ 8 + (4 * X + 4)) + 4 * X + 1) *
      (2 * (X * (2 * (X * (2 * X + 1)) + 1)) + 1)) fun i ⟨hw, hf⟩ => ?_
  · unfold nPuzzleShortestSolutionDec
    cases bitDecode (α := NPuzzleShortestSolutionInstance) x <;> simp
  · obtain ⟨m, hk, hm, f, h₀, h₁, hmove⟩ := short_run hw hf
    obtain ⟨w, hc, hlen⟩ := check_complete hw hk h₀ h₁ hmove
    have hb := Nat.succ_le_succ (hm.trans (moveBound_mono (side_le hw)))
    exact ⟨w, hc, (hlen.trans (Nat.mul_le_mul_right _ hb)).trans
      (by simp [X, moveBound, rotationBound])⟩

end MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution
