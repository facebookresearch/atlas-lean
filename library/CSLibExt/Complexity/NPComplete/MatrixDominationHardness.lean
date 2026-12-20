/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatrixDominationDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Prod

/-!
# SAT reduces to MATRIX DOMINATION

Start with the loopless graph produced by the SAT to three-colorability reduction.
Each block of eleven rows and columns accommodates a vertex and an edge. We use one more
block than the length of the unary graph encoding: extra vertices are isolated and extra
edge gadgets have no links to vertices. Two columns and three rows per block have private
leaves, so the budget forces exactly one selection per such center. The two vertex selections
leave at least one of three color rows free.
For each edge and color, the corresponding center can cover at most one of two endpoint
columns. Joining these columns to the respective color rows rules out both endpoints
leaving that color free.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDomination

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Computability

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

-- Row offsets 0..2 are colors, 3..4 are leaves, 5..7 are centers, 8..10 are unused.
-- Column offsets 0..1 are centers, 2..4 and 5..7 are endpoints, 8..10 are leaves.
private def localCell (a b : ℕ) : Bool :=
  decide ((b < 2 ∧ (a < 3 ∨ a = b + 3)) ∨
    (5 ≤ a ∧ a < 8 ∧ (b + 3 = a ∨ b = a ∨ b = a + 3)))

private def cell (es : Edges) (r c : ℕ) : Bool :=
  (decide (r / 11 = c / 11) && localCell (r % 11) (c % 11)) ||
    (decide (r % 11 < 3) && decide (c / 11 < es.length) &&
      ((decide (c % 11 = r % 11 + 2) && decide (r / 11 = (es.getD (c / 11) (0, 0)).1)) ||
       (decide (c % 11 = r % 11 + 5) && decide (r / 11 = (es.getD (c / 11) (0, 0)).2))))

private def table (d : ℕ) (f : ℕ → ℕ → Bool) : List Bits :=
  (List.range d).map fun r => (List.range d).map (f r)

private def target (N : ℕ) (es : Edges) : MatrixDominationInstance :=
  (11 * N, table (11 * N) (cell es), 5 * N)

private theorem entry_iff (N : ℕ) (es : Edges) (r c : ℕ) :
    Entry (target N es) r c ↔ r < 11 * N ∧ c < 11 * N ∧ cell es r c = true := by
  by_cases hr : r < 11 * N <;> by_cases hc : c < 11 * N <;>
    simp [Entry, target, table, List.getD, hr, hc]

private theorem cell_iff (es : Edges) (r c : ℕ) :
    cell es r c = true ↔
    (r / 11 = c / 11 ∧ ((c % 11 < 2 ∧ (r % 11 < 3 ∨ r % 11 = c % 11 + 3)) ∨
      (5 ≤ r % 11 ∧ r % 11 < 8 ∧
        (c % 11 + 3 = r % 11 ∨ c % 11 = r % 11 ∨ c % 11 = r % 11 + 3)))) ∨
    (r % 11 < 3 ∧ c / 11 < es.length) ∧
      ((c % 11 = r % 11 + 2 ∧ r / 11 = (es.getD (c / 11) (0, 0)).1) ∨
       (c % 11 = r % 11 + 5 ∧ r / 11 = (es.getD (c / 11) (0, 0)).2)) := by
  simp only [cell, localCell, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private def centers (N : ℕ) := Finset.range N ×ˢ Finset.range 5

private theorem mem_centers {N i j : ℕ} : (i, j) ∈ centers N ↔ i < N ∧ j < 5 := by
  simp [centers]

private theorem card_centers (N : ℕ) : (centers N).card = 5 * N := by
  simp [centers, Nat.mul_comm]

-- Centers 0 and 1 take the two colors other than f i. Center j = a + 2 takes the
-- left endpoint column if the left vertex has color a, and the right column otherwise.
private def pick (es : Edges) (f : ℕ → Fin 3) (q : ℕ × ℕ) : ℕ × ℕ :=
  let i := q.1
  let j := q.2
  if j < 2 then (11 * i + (if j < (f i).val then j else j + 1), 11 * i + j)
  else (11 * i + j + 3, 11 * i + (if (f (es.getD i (0, 0)).1).val + 2 = j then j else j + 3))

private theorem feasible_of_color {N : ℕ} {es : Edges} {f : ℕ → Fin 3} (hf : ColProper f es) :
    MatrixDominationFeasible (target N es) := by
  let C := (centers N).image (pick es f)
  refine ⟨C, Finset.card_image_le.trans (card_centers N).le, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨i, j⟩, h, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi, hj⟩ := mem_centers.mp h
    rw [entry_iff, cell_iff]
    refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> simp only [pick] <;> split_ifs <;> simp only <;>
      first | rfl | omega
  · have hit (i j : ℕ) (hi : i < N) (hj : j < 5) : pick es f (i, j) ∈ C :=
      Finset.mem_image_of_mem _ (mem_centers.mpr ⟨hi, hj⟩)
    have row (r : ℕ) (hr : r < 11 * N) (ha : r % 11 < 3)
        (hn : (f (r / 11)).val ≠ r % 11) : ∃ p ∈ C, p.1 = r := by
      let j := if r % 11 < (f (r / 11)).val then r % 11 else r % 11 - 1
      have hj : j < 2 := by unfold j; split <;> omega
      refine ⟨_, hit (r / 11) j (by omega) (by omega), ?_⟩
      simp only [pick, ite_eq_left hj]
      unfold j
      split_ifs <;> omega
    intro r c h
    obtain ⟨hr, hc, hcell⟩ := (entry_iff ..).mp h
    rcases (cell_iff ..).mp hcell with ⟨he, ⟨hb, _⟩ | ⟨ha, ha', _⟩⟩ | ⟨⟨ha, he⟩, hx⟩
    · refine ⟨_, hit (c / 11) (c % 11) (by omega) (by omega), Or.inr ?_⟩
      simp only [pick, ite_eq_left hb]; omega
    · refine ⟨_, hit (r / 11) (r % 11 - 3) (by omega) (by omega), Or.inl ?_⟩
      simp only [pick, ite_eq_right (show ¬ r % 11 - 3 < 2 by omega)]; omega
    · by_cases hn : (f (r / 11)).val ≠ r % 11
      · obtain ⟨p, hp, hpr⟩ := row r hr ha hn
        exact ⟨p, hp, Or.inl hpr⟩
      refine ⟨_, hit (c / 11) (r % 11 + 2) (by omega) (by omega), Or.inr ?_⟩
      have hmem : es.getD (c / 11) (0, 0) ∈ es := by
        simp [List.getD, List.getElem?_eq_getElem he]
      have hne := mt Fin.ext (hf _ hmem)
      simp only [pick, ite_eq_right (show ¬ r % 11 + 2 < 2 by omega)]
      rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hn <;> split <;> omega

-- Every center has a private leaf. Its dominating entry must lie on that center.
private def onCenter (i j : ℕ) (p : ℕ × ℕ) : Prop :=
  (j < 2 ∧ p.2 = 11 * i + j ∧ p.1 / 11 = i ∧ p.1 % 11 < 5) ∨
  (2 ≤ j ∧ p.1 = 11 * i + j + 3 ∧ p.2 / 11 = i ∧
    (p.2 % 11 = j ∨ p.2 % 11 = j + 3 ∨ p.2 % 11 = j + 6))

private theorem color_of_feasible {N : ℕ} {es : Edges} (he : es.length ≤ N)
    (hb : ∀ e ∈ es, e.1 < N ∧ e.2 < N)
    (hf : MatrixDominationFeasible (target N es)) : ∃ f, ColProper f es := by
  obtain ⟨C, hcard, hvalid, hdom⟩ := hf
  have force (q : ℕ × ℕ) (hq : q ∈ centers N) : ∃ p ∈ C, onCenter q.1 q.2 p := by
    obtain ⟨i, j⟩ := q
    obtain ⟨hi, hj⟩ := mem_centers.mp hq
    by_cases h : j < 2
    · obtain ⟨p, hp, hor⟩ := hdom (11 * i + j + 3) (11 * i + j)
        (by rw [entry_iff, cell_iff]; exact ⟨by omega, by omega, Or.inl (by omega)⟩)
      have hv := (cell_iff ..).mp ((entry_iff ..).mp (hvalid _ hp)).2.2
      exact ⟨p, hp, Or.inl (by simp only; omega)⟩
    · obtain ⟨p, hp, hor⟩ := hdom (11 * i + j + 3) (11 * i + j + 6)
        (by rw [entry_iff, cell_iff]; exact ⟨by omega, by omega, Or.inl (by omega)⟩)
      have hv := (cell_iff ..).mp ((entry_iff ..).mp (hvalid _ hp)).2.2
      exact ⟨p, hp, Or.inr (by simp only; omega)⟩
  choose! g hg hg' using force
  have hinj : Set.InjOn g (centers N) := by
    rintro ⟨i, j⟩ hij ⟨u, v⟩ huv h
    have h₁ := hg' _ hij
    have h₂ := hg' _ huv
    rw [h] at h₁
    simp only [onCenter] at h₁ h₂
    obtain ⟨_, _⟩ := mem_centers.mp hij
    obtain ⟨_, _⟩ := mem_centers.mp huv
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have hall : (centers N).image g = C := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hg)
    rw [Finset.card_image_of_injOn hinj, card_centers]
    exact hcard
  have free (i : ℕ) : ∃ a : Fin 3, ∀ p ∈ C, p.1 ≠ 11 * i + a.val := by
    obtain ⟨a, ha, ha'⟩ : ∃ a : Fin 3, (g (i, 0)).1 ≠ 11 * i + a.val ∧
        (g (i, 1)).1 ≠ 11 * i + a.val := by
      by_cases h : (g (i, 0)).1 = 11 * i ∨ (g (i, 1)).1 = 11 * i
      · by_cases h' : (g (i, 0)).1 = 11 * i + 1 ∨ (g (i, 1)).1 = 11 * i + 1
        · exact ⟨2, by change _ ≠ _ + 2; omega, by change _ ≠ _ + 2; omega⟩
        · exact ⟨1, by change _ ≠ _ + 1; omega, by change _ ≠ _ + 1; omega⟩
      · exact ⟨0, by change _ ≠ _ + 0; omega, by change _ ≠ _ + 0; omega⟩
    refine ⟨a, fun p hp h => ?_⟩
    rw [← hall] at hp
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hp
    have hx := hg' _ huv
    simp only [onCenter] at hx
    have hv := (mem_centers.mp huv).2
    obtain rfl : u = i := by omega
    obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    · exact ha h
    · exact ha' h
  choose f hfree using free
  refine ⟨f, fun e hmem hsame => ?_⟩
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp hmem
  have hd : es.getD j (0, 0) = e := by simp [List.getD, List.getElem?_eq_getElem hj, hj']
  obtain ⟨hu, hv⟩ := hb _ hmem
  let a := (f e.1).val
  have ha : a < 3 := (f e.1).isLt
  have col (v k : ℕ) (hvk : (v = e.1 ∧ k = a + 2) ∨ (v = e.2 ∧ k = a + 5)) :
      (g (j, a + 2)).2 = 11 * j + k := by
    have hk : k < 11 := by omega
    obtain ⟨p, hp, hor⟩ := hdom (11 * v + a) (11 * j + k) (by
      rw [entry_iff, cell_iff, show (11 * j + k) / 11 = j by omega, hd]
      exact ⟨by omega, by omega, Or.inr (by omega)⟩)
    have heq : (f v).val = a := by
      rcases hvk with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · rw [← hsame]
    have hpc := hor.resolve_left (by rw [← heq]; exact hfree _ _ hp)
    rw [← hall] at hp
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp hp
    have hx := hg' _ huw
    simp only [onCenter] at hx
    have hw := (mem_centers.mp huw).2
    obtain rfl : u = j := by omega
    obtain rfl : w = a + 2 := by omega
    exact hpc
  have h₁ := col e.1 (a + 2) (Or.inl ⟨rfl, rfl⟩)
  have h₂ := col e.2 (a + 5) (Or.inr ⟨rfl, rfl⟩)
  omega

/-! ### Evaluating a cell in polynomial time -/

-- Skip the vertex count, then frame just one side of each unary endpoint pair.
private def readEnd (side : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (if b then none else some false, [])
  | some t, b => (some (if b then t else !t),
      if t = side then (if b then [true, true] else [false]) else [])

private def endpoints (side : Bool) := scan (readEnd side) (fun _ => []) none

private def endpoint (side : Bool) (e : ℕ × ℕ) : Bits :=
  List.replicate (if side then e.2 else e.1) true

private theorem endpoints_encode (side : Bool) (n : ℕ) (es : Edges) :
    endpoints side (encodeE n es) = ((es.map (endpoint side)).map delimit).flatten := by
  let go := scan (readEnd side) (fun _ => [])
  have skip (m : ℕ) : go none (List.replicate m true ++ false :: edgeBits es) =
      go (some false) (edgeBits es) := by
    induction m with
    | zero => rfl
    | succ m ih => simpa only [List.replicate_succ, List.cons_append, go, scan, readEnd,
        ↓reduceIte, List.nil_append] using ih
  have run (t : Bool) (m : ℕ) (z : Bits) :
      go (some t) (List.replicate m true ++ false :: z) =
        (if t = side then delimit (List.replicate m true) else []) ++ go (some (!t)) z := by
    induction m with
    | zero => cases t <;> cases side <;> rfl
    | succ m ih =>
      by_cases h : t = side <;>
        simpa [go, List.replicate_succ, scan, readEnd, h, delimit] using ih
  rw [encodeE_eq]
  change go none _ = _
  rw [skip]
  clear skip
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show edgeBits (e :: es) = List.replicate e.1 true ++
      false :: (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits], run, run]
    cases side <;> simp [endpoint, ih]

private theorem polyBinaryLength : IsPolyTime fun x : Bits => encodeNat x.length := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  simpa only [Function.comp_def, show ∀ b, firstFrame (delimit b) = b from
    fun b => by simpa using firstFrame_delimit b []] using h

private theorem polySameLength {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun x => decide ((u x).length = (v x).length) := by
  simpa only [Function.comp_def, decode_encodeNat] using
    polyNatEq (hu.comp polyBinaryLength) (hv.comp polyBinaryLength)

-- Count completed blocks of eleven with a finite-state scan.
private def quotientStep (i : Fin 11) (_ : Bool) : Fin 11 × Bits :=
  (⟨(i.val + 1) % 11, by omega⟩, if i.val = 10 then [false] else [])

private def blockIndex := scan quotientStep (fun _ => []) 0

private theorem blockIndex_length (x : Bits) : (blockIndex x).length = x.length / 11 := by
  have aux (i : Fin 11) : (scan quotientStep (fun _ => []) i x).length =
      (i.val + x.length) / 11 := by
    induction x generalizing i with
    | nil => simp [scan]; omega
    | cons b x ih =>
      simp only [scan, List.length_append, ih, quotientStep, List.length_cons]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  simpa [blockIndex] using aux 0

-- A finite-state test of the two offsets. False bits count rows and true bits columns.
private def offsetStep (p : Fin 11 × Fin 11) (b : Bool) : (Fin 11 × Fin 11) × Bits :=
  ((⟨(p.1.val + (!b).toNat) % 11, by omega⟩, ⟨(p.2.val + b.toNat) % 11, by omega⟩), [])

private theorem polyOffsets (P : ℕ → ℕ → Bool) {r c : Bits → Bits}
    (hr : IsPolyTime r) (hc : IsPolyTime c) :
    IsPolyTime fun x => P ((r x).length % 11) ((c x).length % 11) := by
  let fin := fun p : Fin 11 × Fin 11 => [P p.1.val p.2.val]
  have aux (i j : ℕ) (p : Fin 11 × Fin 11) :
      scan offsetStep fin p (List.replicate i false ++ List.replicate j true) =
        [P ((p.1.val + i) % 11) ((p.2.val + j) % 11)] := by
    induction i generalizing p with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
      induction j generalizing p with
      | zero => simp [scan, fin, Nat.mod_eq_of_lt]
      | succ j ih =>
        rw [List.replicate_succ, scan, show (offsetStep p true).2 = [] by rfl, List.nil_append, ih]
        simp [offsetStep, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1]
    | succ i ih =>
      rw [List.replicate_succ, List.cons_append, scan, show (offsetStep p false).2 = [] by rfl,
        List.nil_append, ih]
      simp [offsetStep, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1]
  have hfalse : IsPolyTime fun x => List.replicate (r x).length false := by
    simpa [Function.comp_def] using hr.comp (polySize Polynomial.X)
  have htrue : IsPolyTime fun x => List.replicate (c x).length true := by
    have he (z : Bits) : scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) () z =
        List.replicate z.length true := by
      induction z <;> simp_all [scan, List.replicate_succ]
    simpa only [Function.comp_def, he] using hc.comp
      (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ())
  simpa [Function.comp_def, aux] using
    polyHead ((polyAppend hfalse htrue).comp (polyScan offsetStep fin (0, 0)))

private def evalCell (x : Bits) (r c : ℕ) : Bool :=
  (decide (r / 11 = c / 11) && localCell (r % 11) (c % 11)) ||
    (decide (r % 11 < 3) && frameLt (encodeNat (c / 11)) (endpoints false x) &&
      ((decide (c % 11 = r % 11 + 2) &&
        decide (r / 11 = (frameAt (encodeNat (c / 11)) (endpoints false x)).length)) ||
       (decide (c % 11 = r % 11 + 5) &&
        decide (r / 11 = (frameAt (encodeNat (c / 11)) (endpoints true x)).length))))

private theorem evalCell_encode (n : ℕ) (es : Edges) : evalCell (encodeE n es) = cell es := by
  funext r c
  simp only [evalCell, cell, endpoints_encode, frameAt, frameLt, undelimitBlocks_flatten_delimit,
    List.length_map, decode_encodeNat]
  by_cases h : c / 11 < es.length
  · simp [List.getD, endpoint, h]
  · simp [h]

private theorem polyEvalCell {x r c : Bits → Bits} (hx : IsPolyTime x) (hr : IsPolyTime r)
    (hc : IsPolyTime c) : IsPolyTime fun s => evalCell (x s) (r s).length (c s).length := by
  have hi : IsPolyTime (blockIndex ∘ r) := hr.comp (polyScan _ _ _)
  have hj : IsPolyTime (blockIndex ∘ c) := hc.comp (polyScan _ _ _)
  have he (b : Bool) : IsPolyTime (endpoints b ∘ x) := hx.comp (polyScan _ _ _)
  have hside (b : Bool) (k : ℕ) := IsPolyTime.combine Bool.and
    (polyOffsets (fun a d => decide (d = a + k)) hr hc)
    (polySameLength hi (polyFrameAt (hj.comp polyBinaryLength) (he b)))
  have h := IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polySameLength hi hj) (polyOffsets localCell hr hc))
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
      (polyOffsets (fun a _ => decide (a < 3)) hr hc)
      (polyFrameLt (hj.comp polyBinaryLength) (he false)))
      (IsPolyTime.combine Bool.or (hside false 2) (hside true 5)))
  simpa only [Function.comp_def, blockIndex_length, evalCell] using h

/-! ### Writing the matrix one bit at a time -/

private def width (x : Bits) := 11 * (x.length + 1)

private theorem polyScale (k : ℕ) :
    IsPolyTime fun x : Bits => List.replicate (k * (x.length + 1)) false := by
  convert polySize (Polynomial.C k * (Polynomial.X + 1)) using 2 with x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]

private theorem polyNumber (k : ℕ) :
    IsPolyTime fun x : Bits => encodeNat (k * (x.length + 1)) := by
  simpa [Function.comp_def] using (polyScale k).comp polyBinaryLength

-- Keep the input and quadratic clock padding in z, two unary counters, then the output.
private def state (z r c out : Bits) : Bits :=
  delimit z ++ (delimit r ++ (delimit c ++ out))

-- Each Boolean is framed once as a list element and again in the frame of the row.
-- The row terminator costs one more tick, giving width * (width + 1) ticks in total.
private def chunk (b : Bool) : Bits := [true, true, true, b, true, false]

private def tick (s : Bits) : Bits :=
  let z := firstFrame s
  let x := firstFrame z
  let r := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  if width x ≤ r.length then s
  else if width x ≤ c.length then state z (false :: r) [] (out ++ [false])
  else state z r (false :: c) (out ++ chunk (evalCell x r.length c.length))

private theorem polyTick : IsPolyTime tick := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hx := polyFirstFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hc := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hw := hx.comp (polyScale 11)
  have hbit := (polyEvalCell hx hr hc).comp isPolyTime_singleton
  have hchunk := polyAppend (polyConst [true, true, true])
    (polyAppend hbit (polyConst [true, false]))
  have hrow := polyPack polyFirstFrame (polyPack (polyAppend (polyConst [false]) hr)
    (polyPack (polyConst []) (polyAppend ho (polyConst [false]))))
  have hcol := polyPack polyFirstFrame (polyPack hr
    (polyPack (polyAppend (polyConst [false]) hc) (polyAppend ho hchunk)))
  have h := polyIte ((polyPair hr hw).comp polyLengthLe) hid
    (polyIte ((polyPair hc hw).comp polyLengthLe) hrow hcol)
  convert h using 2 with s
  simp only [Function.comp_apply, List.length_replicate, decide_eq_true_eq, List.cons_append,
    List.nil_append, tick, width, state, chunk]
  congr 2

private theorem tick_bound (s : Bits) :
    (bitEncode (tick s)).length ≤ (bitEncode s).length + 36 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold tick
  dsimp only
  split_ifs
  · omega
  all_goals
    simp only [state, chunk, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private def unary (n : ℕ) : Bits := List.replicate n false

private theorem writeRow (z : Bits) (i : ℕ) (hi : i < width (firstFrame z)) (j m : ℕ)
    (hj : j + m = width (firstFrame z)) (out : Bits) :
    tick^[m + 1] (state z (unary i) (unary j) out) =
      state z (unary (i + 1)) [] (out ++ delimit (bitEncode
        ((List.range' j m).map (evalCell (firstFrame z) i)))) := by
  induction m generalizing j out with
  | zero =>
    have h : width (firstFrame z) ≤ j := by omega
    simp [tick, state, unary, List.replicate_succ, h, hi.not_ge]
    rfl
  | succ m ih =>
    have h : j < width (firstFrame z) := by omega
    have step : tick (state z (unary i) (unary j) out) =
        state z (unary i) (unary (j + 1)) (out ++ chunk (evalCell (firstFrame z) i j)) := by
      simp [tick, state, unary, List.replicate_succ, h.not_ge, hi.not_ge]
    rw [Function.iterate_succ_apply, step, ih _ (by omega), List.range'_succ, List.map_cons,
      List.append_assoc]
    rfl

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem writeRows (z : Bits) (i m : ℕ) (hi : i + m = width (firstFrame z))
    (out : Bits) (t : ℕ) (ht : m * (width (firstFrame z) + 1) ≤ t) :
    output (tick^[t] (state z (unary i) [] out)) = out ++ bitEncode
      ((List.range' i m).map fun r => (List.range (width (firstFrame z))).map
        (evalCell (firstFrame z) r)) := by
  induction m generalizing i out t with
  | zero =>
    have h : width (firstFrame z) ≤ i := by omega
    have hstop : tick (state z (unary i) [] out) = state z (unary i) [] out := by
      simp [tick, state, unary, h]
    rw [Function.iterate_fixed hstop]
    simp [output, state]
    rfl
  | succ m ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le
      (show width (firstFrame z) + 1 ≤ t by omega)
    have hstep := writeRow z i (by omega) 0 (width (firstFrame z)) (by omega) out
    rw [← List.range_eq_range'] at hstep
    change tick^[_] (state z (unary i) [] out) = _ at hstep
    rw [ht', Nat.add_comm _ t', Function.iterate_add_apply, hstep, ih _ (by omega) _ _ (by omega),
      List.range'_succ, List.map_cons, List.append_assoc]
    rfl

private def padded (x : Bits) :=
  delimit x ++ List.replicate (width x * (width x + 1)) false

private theorem polyTable : IsPolyTime fun x => bitEncode (table (width x) (evalCell x)) := by
  let p := Polynomial.C (11 : ℕ) * (Polynomial.X + 1)
  have hpad : IsPolyTime padded := by
    unfold padded width
    simpa [p] using polyAppend polyDelimit (polySize (p * (p + 1)))
  have hinit := polyPack hpad (polyPack (polyConst []) (polyPack (polyConst []) (polyConst [])))
  have hrun := hinit.comp (IsPolyTime.iterate polyTick 36 tick_bound)
  have hout : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  convert hrun.comp hout using 2 with x
  let z := padded x
  have hz : firstFrame z = x := firstFrame_delimit ..
  let t := (bitEncode (state z [] [] [])).length + 1
  have ht : width x * (width (firstFrame z) + 1) ≤ t := by
    rw [hz]
    simp only [t, length_bitEncode_bits, state, List.length_append, length_delimit,
      z, padded, List.length_replicate]
    omega
  have he := writeRows z 0 (width x) (by simp [hz]) [] t ht
  rw [hz, ← List.range_eq_range', List.nil_append] at he
  exact he.symm

private def reduce (x : Bits) : Bits :=
  delimit (encodeNat (width x)) ++ (delimit (bitEncode (table (width x) (evalCell x))) ++
    encodeNat (5 * (x.length + 1)))

private theorem polyReduce : IsPolyTime reduce :=
  polyPack (polyNumber 11) (polyPack polyTable (polyNumber 5))

private theorem reduce_correct (n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = matrixDominationDec (reduce (encodeE n es)) := by
  classical
  let N := (encodeE n es).length + 1
  have hn : n ≤ N := by simp [N, encodeE_eq]; omega
  have he : es.length ≤ N := by
    have h : es.length ≤ (edgeBits es).length := by
      induction es with
      | nil => simp
      | cons e es ih => simp [edgeBits] at ih ⊢; omega
    simp [N, encodeE_eq]; omega
  have heq : reduce (encodeE n es) = bitEncode (target N es) := by
    rw [reduce, evalCell_encode]
    rfl
  have hw : WellFormed (target N es) := by simp [WellFormed, target, table, N]
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, heq]
  simp only [and_iff_right hr, true_and, colorable_iff_exists_colProper hb, matrixDominationDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw]
  exact ⟨fun ⟨_, hf⟩ => feasible_of_color hf,
    color_of_feasible he fun e h => ⟨(hr e h).1.trans_le hn, (hr e h).2.trans_le hn⟩⟩

/-- **SAT reduces to MATRIX DOMINATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Yannakakis and Gavril (1980) (abstract), who prove EDGE
DOMINATING SET NP-complete for bipartite graphs of maximum degree 3; MATRIX DOMINATION is that
problem on the biadjacency matrix (derived). -/
public theorem satDec_polyManyOneRed_matrixDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matrixDominationDec := by
  refine ⟨reduce ∘ reduceCol, isPolyTime_reduceCol.comp polyReduce, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact reduce_correct n es hb

end MetaMathlibExt.Complexity.NPComplete.MatrixDomination
