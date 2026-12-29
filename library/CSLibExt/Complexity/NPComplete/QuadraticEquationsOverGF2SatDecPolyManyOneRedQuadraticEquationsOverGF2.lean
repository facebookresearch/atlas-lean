/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# From SAT to quadratic equations over GF(2)

`satDec_polyManyOneRed_quadraticEquationsOverGF2` represents the three colors by the
nonzero vectors of the binary plane. Each edge requires determinant one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

section Helpers

private abbrev Edge := ℕ × ℕ

private def index (v i : ℕ) := 2 ^ (2 * v + i)

private def equation (e : Edge) : List (List ℕ) :=
  [[index e.1 0, index e.2 1], [index e.1 1, index e.2 0], []]

private def system (n : ℕ) (es : List Edge) : AlgebraicEquationsOverGF2Instance :=
  (index n 0, es.map equation)

private theorem index_lt {u n : ℕ} (hu : u < n) {i : ℕ} (hi : i ≤ 1) :
    index u i < index n 0 :=
  pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (show 2 * u + i < 2 * n + 0 by omega)

private theorem separate (u v : ℕ) : index u 0 ≠ index v 1 := by
  intro h
  have he : 2 * u + 0 = 2 * v + 1 :=
    (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective h
  omega

private theorem valid {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (system n es) := by
  constructor
  · intro p hp
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv⟩ := hb (u, v) he
    change u < n at hu
    change v < n at hv
    simp [equation, system, separate, (separate v u).symm, index_lt hu le_rfl,
      index_lt hv le_rfl, index_lt hu (Nat.zero_le 1), index_lt hv (Nat.zero_le 1)]
  · intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    simp [equation]

private def coord (c : Fin 3) (i : Fin 2) : ZMod 2 := if c.val = i.val then 0 else 1

private def color (a b : ZMod 2) : Fin 3 := if a = 0 then 0 else if b = 0 then 1 else 2

private theorem det_coord : ∀ c d : Fin 3, c ≠ d →
    coord c 0 * coord d 1 + (coord c 1 * coord d 0 + 1) = 0 := by decide

private theorem det_color : ∀ a b c d : ZMod 2, a * d + (b * c + 1) = 0 →
    color a b ≠ color c d := by decide

private noncomputable def read {m : ℕ} (w : Fin m → ZMod 2) (j : ℕ) :=
  MvPolynomial.eval w (var m j)

private theorem eval_edge {m : ℕ} (w : Fin m → ZMod 2) (e : Edge) :
    MvPolynomial.eval w (poly m (equation e)) =
      read w (index e.1 0) * read w (index e.2 1) +
      (read w (index e.1 1) * read w (index e.2 0) + 1) := by
  simp [poly, equation, term, read]

private theorem correct {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    AlgebraicEquationsOverGF2Feasible (system n es) ↔ ∃ c, ColProper c es := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun v => color (read w (index v 0)) (read w (index v 1)), fun e he => ?_⟩
    apply det_color
    rw [← eval_edge w e]
    exact hw _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · rintro ⟨c, hc⟩
    let key (p : ℕ × Fin 2) := index p.1 p.2.val
    have inj : Function.Injective key := by
      rintro ⟨u, i⟩ ⟨v, j⟩ h
      have he : 2 * u + i.val = 2 * v + j.val :=
        (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective h
      exact Prod.ext (show u = v by omega) (Fin.ext (show i.val = j.val by omega))
    let g (p : ℕ × Fin 2) := coord (c p.1) p.2
    let w (j : Fin (index n 0)) := Function.extend key g (fun _ => 0) j.val
    have get (v : ℕ) (hv : v < n) (i : Fin 2) : read w (index v i.val) = coord (c v) i := by
      rw [read, var, dite_eq_left (index_lt hv (by omega)), MvPolynomial.eval_X]
      exact inj.extend_apply g _ (v, i)
    refine ⟨w, fun p hp => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    change MvPolynomial.eval w (poly (index n 0) (equation e)) = 0
    obtain ⟨hu, hv⟩ := hb e he
    rw [eval_edge]
    convert det_coord _ _ (hc e he) using 2
    all_goals simp only [← get _ hu, ← get _ hv, Fin.val_zero, Fin.val_one]

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev Bits := List Bool

private theorem code (v i : ℕ) :
    bitEncode (index v i) = List.replicate (2 * v + i) false ++ [true] :=
  Emit3.encodeNat_two_pow _

private theorem writeIndex {x : Bits → Bits} (hx : IsPolyTime x) (i : ℕ) :
    IsPolyTime fun s => bitEncode (index (x s).length i) := by
  let emit := scan (fun (_ : Unit) (_ : Bool) => ((), [false, false]))
    (fun _ => List.replicate i false ++ [true]) ()
  have spec (s : Bits) : emit s = bitEncode (index s.length i) := by
    rw [code]
    induction s with
    | nil => simp [emit, scan]
    | cons b s ih =>
      rw [List.length_cons, Nat.mul_succ, show 2 * s.length + 2 + i =
        2 * s.length + i + 2 by omega, List.replicate_succ, List.replicate_succ]
      exact congrArg (fun r => false :: false :: r) ih
  simpa only [Function.comp_def, spec] using hx.comp (show IsPolyTime emit from polyScan _ _ _)

private def blocks : List Edge → Bits
  | [] => []
  | (u, v) :: es => delimit (List.replicate u true) ++
      (delimit (List.replicate v true) ++ blocks es)

private def parse : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem parse_spec (n : ℕ) (es : List Edge) :
    parse (encodeE n es) = delimit (List.replicate n true) ++ blocks es := by
  have unary (m : ℕ) (s : Bits) : parse (List.replicate m true ++ false :: s) =
      delimit (List.replicate m true) ++ parse s := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (fun r => true :: true :: r) ih
  rw [encodeE, unary]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      unary, ih, blocks]

private def emitEdge (s : Bits) : Bits :=
  delimit (bitEncode (equation ((firstFrame s).length, (firstFrame (afterFrame s)).length)))

private theorem polyEmit : IsPolyTime emitEdge := by
  have x := polyFirstFrame
  have y := polyAfterFrame.comp polyFirstFrame
  have cross (i j : ℕ) := polyPack (writeIndex x i) (polyPack (writeIndex y j) (polyConst []))
  exact (polyPack (cross 0 1) (polyPack (cross 1 0) (polyPack (polyConst []) (polyConst [])))).comp
    polyDelimit

private theorem emit_spec (e : Edge) (es : List Edge) :
    emitEdge (blocks (e :: es)) = delimit (bitEncode (equation e)) := by
  simp only [emitEdge, blocks, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

private theorem cons_code {α : Type} [BitstringEncoding α] (x : α) (xs : List α) :
    bitEncode (x :: xs) = delimit (bitEncode x) ++ bitEncode xs := rfl

private theorem nil_code {α : Type} [BitstringEncoding α] : bitEncode ([] : List α) = [] := rfl

-- Extra frames reserve enough space for the two products contributed by each unread edge.
private def state (s a : Bits) : Bits :=
  delimit s ++ (delimit (delimit (delimit (delimit (delimit (delimit s))))) ++ a)

private theorem size_state (s a : Bits) :
    (state s a).length = 66 * s.length + 64 + a.length := by
  simp only [state, List.length_append, length_delimit]
  omega

private theorem polyState {s a : Bits → Bits} (hs : IsPolyTime s) (ha : IsPolyTime a) :
    IsPolyTime fun x => state (s x) (a x) :=
  polyPack hs (polyPack (((((hs.comp polyDelimit).comp polyDelimit).comp polyDelimit).comp
    polyDelimit).comp polyDelimit) ha)

private def nextState (x : Bits) : Bits :=
  state (afterFrame (afterFrame (firstFrame x)))
    (afterFrame (afterFrame x) ++ emitEdge (firstFrame x))

private def step (x : Bits) : Bits :=
  if (firstFrame x).isEmpty then x else
    if (nextState x).length ≤ x.length then nextState x else []

private theorem polyStep : IsPolyTime step := by
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have skip := polyAfterFrame.comp polyAfterFrame
  have hn : IsPolyTime nextState := polyState (polyFirstFrame.comp skip)
    (polyAppend skip (polyFirstFrame.comp polyEmit))
  have test := (polyPair hi hn).comp polyLengthLe
  unfold step
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte (polyFirstFrame.comp polyIsEmpty) hi (polyIte test hn (polyConst []))

private theorem step_edge (e : Edge) (es : List Edge) (a : Bits) :
    step (state (blocks (e :: es)) a) =
      state (blocks es) (a ++ delimit (bitEncode (equation e))) := by
  have hn : nextState (state (blocks (e :: es)) a) =
      state (blocks es) (a ++ delimit (bitEncode (equation e))) := by
    unfold nextState
    have fst (s : Bits) : firstFrame (state s a) = s := firstFrame_delimit _ _
    rw [fst, emit_spec]
    simp only [state, blocks, afterFrame_delimit]
  have pos : (blocks es).length < (blocks (e :: es)).length := by
    simp only [blocks, List.length_append, length_delimit]
    omega
  have ne : (firstFrame (state (blocks (e :: es)) a)).isEmpty = false := by
    rw [state, firstFrame_delimit, List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_length_pos (by omega)
  rw [step, ne, ite_eq_right (by decide), hn, ite_eq_left]
  simp only [size_state, blocks, equation, cons_code, nil_code, List.length_append,
    length_delimit, code, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem loop (es : List Edge) (k : ℕ) (a : Bits) (hk : es.length ≤ k) :
    step^[k] (state (blocks es) a) = state [] (a ++ bitEncode (es.map equation)) := by
  induction es generalizing k a with
  | nil =>
    rw [List.map_nil, nil_code, List.append_nil, blocks]
    apply Function.iterate_fixed
    simp [step, state]
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, step_edge, ih k _ (by simpa using hk),
        List.map_cons, cons_code, List.append_assoc]

private theorem convert_edges : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ es, f (blocks es) = bitEncode (es.map equation) := by
  have bound (x : Bits) : (bitEncode (step x)).length ≤ (bitEncode x).length + 0 := by
    simp only [length_bitEncode_bits, step]
    have empty : ([] : Bits).length = 0 := rfl
    split_ifs <;> omega
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, ((polyState hi (polyConst [])).comp (polyStep.iterate 0 bound)).comp
    (polyAfterFrame.comp polyAfterFrame), ?_⟩
  intro es
  have h : es.length ≤ (blocks es).length := by
    induction es with
    | nil => exact le_rfl
    | cons e es ih =>
      simp only [blocks, List.length_cons, List.length_append, length_delimit]
      omega
  have hk : es.length ≤ (bitEncode (state (blocks es) [])).length + 1 := by
    rw [length_bitEncode_bits, size_state]
    omega
  simp only [Function.comp_apply, loop es _ [] hk]
  simp only [state, afterFrame_delimit, List.nil_append]

private theorem convert_graph : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (system n es) := by
  obtain ⟨f, hf, he⟩ := convert_edges
  have hp : IsPolyTime parse := polyScan _ _ _
  refine ⟨_, hp.comp (polyPack (writeIndex polyFirstFrame 0) (polyAfterFrame.comp hf)), ?_⟩
  intro n es
  simp only [Function.comp_apply, parse_spec, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, he]
  rfl

end Helpers

/-- **SAT reduces to ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AN9], comment (credited to
Valiant). -/
public theorem satDec_polyManyOneRed_quadraticEquationsOverGF2 :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticEquationsOverGF2Dec
    := by
  classical
  obtain ⟨f, hf, h⟩ := convert_graph
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e hy => ⟨(hb e hy).1, (hb e hy).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, h, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [quadraticEquationsOverGF2Dec, bitDecode_bitEncode, decide_eq_true_eq,
    valid hr, true_and, correct hr]

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
