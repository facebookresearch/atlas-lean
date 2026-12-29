/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to exact hitting set

`MetaMathlibExt.Complexity.NPComplete.ExactHittingSet.satDec_polyManyOneRed_exactHittingSet`
composes the SAT-to-three-coloring reduction with exact-one constraints. Each vertex chooses a
color, and each edge has one slack element per color to exclude equal endpoint colors.

Source: R. M. Karp, "Reducibility among combinatorial problems", 1972, Main Theorem,
problem 15, EXACT COVER ∝ HITTING SET on p. 99.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ

private def nameBits (p : ℕ × ℕ × ℕ) : Bits :=
  delimit (List.replicate p.1 false) ++
    delimit (List.replicate p.2.1 false) ++ (List.replicate p.2.2 false ++ [true])

private def label (p : ℕ × ℕ × ℕ) : ℕ := Computability.decodeNat (nameBits p)

private theorem label_code (p : ℕ × ℕ × ℕ) : bitEncode (label p) = nameBits p := by
  apply (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).2
  right
  simp [nameBits, List.append_assoc]

private theorem label_injective : Function.Injective label := by
  intro p q h
  have hbits := congrArg (bitEncode (α := ℕ)) h
  rw [label_code, label_code] at hbits
  have h₁ := congrArg (fun s => (firstFrame s).length) hbits
  have h₂ := congrArg (fun s => (firstFrame (afterFrame s)).length) hbits
  have h₃ := congrArg (fun s => (afterFrame (afterFrame s)).length) hbits
  simp only [nameBits, List.append_assoc, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, List.length_append, List.length_cons, List.length_nil] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ (by omega))

private def choice (u : ℕ) : List ℕ := [label (0, u, 0), label (1, u, 0), label (2, u, 0)]

private def conflict (k u v : ℕ) : List ℕ :=
  [label (k, u, 0), label (k, v, 0), label (k + 3, u, v)]

private def constraints (e : Edge) : List (List ℕ) :=
  choice e.1 :: choice e.2 :: (List.range 3).map (fun k => conflict k e.1 e.2)

private def instanceOf (n : ℕ) (es : List Edge) : ExactHittingSetInstance :=
  (2 ^ (4 * n + 20), es.flatMap constraints)

private theorem label_lt {n a u v : ℕ} (ha : a < 6) (hu : u < n) (hv : v < n ∨ v = 0) :
    label (a, u, v) < 2 ^ (4 * n + 20) := by
  have hsize : (label (a, u, v)).size = 2 * a + 2 * u + v + 3 := by
    rw [← BinaryNatEncoding.length_bitEncode, label_code]
    simp [nameBits]
    omega
  calc
    label (a, u, v) < 2 ^ (label (a, u, v)).size := Nat.size_le.mp le_rfl
    _ ≤ 2 ^ (4 * n + 20) := Nat.pow_le_pow_right (by decide) (by rw [hsize]; omega)

private theorem wellFormed_instance {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (instanceOf n es) := by
  intro s hs
  obtain ⟨⟨u, v⟩, he, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨hu, hv, hne⟩ := hb _ he
  have hc (w : ℕ) (hw : w < n) : (choice w).Nodup ∧
      ∀ x ∈ choice w, x < 2 ^ (4 * n + 20) := by
    constructor
    · simp [choice, label_injective.eq_iff]
    · intro x hx
      simp only [choice, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact label_lt (by decide) hw (Or.inr rfl)
  simp only [constraints, List.mem_cons, List.mem_map, List.mem_range] at hs
  rcases hs with rfl | rfl | ⟨k, hk, rfl⟩
  · exact hc u hu
  · exact hc v hv
  · constructor
    · simp [conflict, label_injective.eq_iff, hne]
    · intro x hx
      simp only [conflict, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact label_lt (by omega) hu (Or.inr rfl)
      · exact label_lt (by omega) hv (Or.inr rfl)
      · exact label_lt (by omega) hu (Or.inl hv)

private theorem triple_one (W : Finset ℕ) (a b c : ℕ) :
    ([a, b, c].filter (· ∈ W)).length = 1 ↔
      (a ∈ W ∧ b ∉ W ∧ c ∉ W) ∨ (a ∉ W ∧ b ∈ W ∧ c ∉ W) ∨
        (a ∉ W ∧ b ∉ W ∧ c ∈ W) := by
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> by_cases hc : c ∈ W <;>
    simp [ha, hb, hc]

private theorem feasible_instance {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ExactHittingSetFeasible (instanceOf n es) ↔ ∃ c, ColProper c es := by
  classical
  constructor
  · rintro ⟨W, _, hW⟩
    let active (u : ℕ) := ∃ e ∈ es, u = e.1 ∨ u = e.2
    have pick (u : ℕ) : ∃ k : Fin 3, active u → label (k.val, u, 0) ∈ W := by
      by_cases hu : active u
      · obtain ⟨⟨v, w⟩, he, huv⟩ := hu
        have hs : choice u ∈ (instanceOf n es).2 := by
          apply List.mem_flatMap.2
          refine ⟨(v, w), he, ?_⟩
          rcases huv with rfl | rfl <;> simp [constraints]
        have ht := (triple_one W _ _ _).1 (hW _ hs)
        rcases ht with ht | ht | ht
        · exact ⟨0, fun _ => ht.1⟩
        · exact ⟨1, fun _ => ht.2.1⟩
        · exact ⟨2, fun _ => ht.2.2⟩
      · exact ⟨0, fun h => (hu h).elim⟩
    choose c hc using pick
    refine ⟨c, ?_⟩
    rintro ⟨u, v⟩ he heq
    have hu := hc u ⟨(u, v), he, Or.inl rfl⟩
    have hv := hc v ⟨(u, v), he, Or.inr rfl⟩
    rw [← heq] at hv
    have hs : conflict (c u).val u v ∈ (instanceOf n es).2 :=
      List.mem_flatMap.2 ⟨(u, v), he, by
        simp only [constraints, List.mem_cons]
        exact Or.inr (Or.inr
          (List.mem_map.2 ⟨(c u).val, List.mem_range.2 (c u).isLt, rfl⟩))⟩
    have ht := (triple_one W _ _ _).1 (hW _ hs)
    tauto
  · rintro ⟨c, hc⟩
    let selected (p : ℕ × ℕ × ℕ) : Prop :=
      if p.1 < 3 then (c p.2.1).val = p.1
      else (c p.2.1).val ≠ p.1 - 3 ∧ (c p.2.2).val ≠ p.1 - 3
    let W := (Finset.range (2 ^ (4 * n + 20))).filter fun x =>
      selected (Function.invFun label x)
    have mem (a u v : ℕ) (ha : a < 6) (hu : u < n) (hv : v < n ∨ v = 0) :
        label (a, u, v) ∈ W ↔ selected (a, u, v) := by
      simp only [W, Finset.mem_filter, Finset.mem_range,
        Function.leftInverse_invFun label_injective (a, u, v), label_lt ha hu hv, true_and]
    refine ⟨W, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_range.1 (Finset.mem_filter.1 hx).1
    · intro s hs
      obtain ⟨⟨u, v⟩, he, hs⟩ := List.mem_flatMap.1 hs
      obtain ⟨hu, hv, _⟩ := hb _ he
      have choice_ok (w : ℕ) (hw : w < n) : ((choice w).filter (· ∈ W)).length = 1 := by
        rw [choice, triple_one]
        simp only [mem _ _ _ (by decide : 0 < 6) hw (Or.inr rfl),
          mem _ _ _ (by decide : 1 < 6) hw (Or.inr rfl),
          mem _ _ _ (by decide : 2 < 6) hw (Or.inr rfl)]
        change ((c w).val = 0 ∧ (c w).val ≠ 1 ∧ (c w).val ≠ 2) ∨
          ((c w).val ≠ 0 ∧ (c w).val = 1 ∧ (c w).val ≠ 2) ∨
          ((c w).val ≠ 0 ∧ (c w).val ≠ 1 ∧ (c w).val = 2)
        have := (c w).isLt
        omega
      simp only [constraints, List.mem_cons, List.mem_map, List.mem_range] at hs
      rcases hs with rfl | rfl | ⟨k, hk, rfl⟩
      · exact choice_ok u hu
      · exact choice_ok v hv
      · rw [conflict, triple_one]
        rw [mem k u 0 (by omega) hu (Or.inr rfl),
          mem k v 0 (by omega) hv (Or.inr rfl),
          mem (k + 3) u v (by omega) hu (Or.inl hv)]
        have hne : (c u).val ≠ (c v).val := fun h => hc _ he (Fin.ext h)
        simp only [selected, show ¬ k + 3 < 3 by omega, hk, ↓reduceIte,
          Nat.add_sub_cancel]
        omega

private def atomWord (a : ℕ) (u v : Bits) : Bits :=
  delimit (List.replicate a false) ++ delimit u ++ v ++ [true]

private def tripleWord (a b c : Bits) : Bits := delimit a ++ delimit b ++ delimit c

private def choiceWord (u : Bits) : Bits :=
  tripleWord (atomWord 0 u []) (atomWord 1 u []) (atomWord 2 u [])

private def conflictWord (k : ℕ) (u v : Bits) : Bits :=
  tripleWord (atomWord k u []) (atomWord k v []) (atomWord (k + 3) u v)

private def emitEdge (s : Bits) : Bits :=
  let u := firstFrame s
  let v := afterFrame s
  delimit (choiceWord u) ++ delimit (choiceWord v) ++
    delimit (conflictWord 0 u v) ++ delimit (conflictWord 1 u v) ++
      delimit (conflictWord 2 u v)

private def edgePayload (e : Edge) : Bits :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private theorem emitEdge_correct (e : Edge) :
    emitEdge (edgePayload e) = bitEncode (constraints e) := by
  have atom (a u v : ℕ) : atomWord a (List.replicate u false) (List.replicate v false) =
      bitEncode (label (a, u, v)) := by
    rw [label_code]
    simp [atomWord, nameBits, List.append_assoc]
  have triple (a b c : ℕ) : tripleWord (bitEncode a) (bitEncode b) (bitEncode c) =
      bitEncode [a, b, c] := by
    change delimit (bitEncode a) ++ delimit (bitEncode b) ++ delimit (bitEncode c) =
      delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++ []))
    simp [List.append_assoc]
  have ch (u : ℕ) : choiceWord (List.replicate u false) = bitEncode (choice u) := by
    unfold choiceWord choice
    rw [show ([] : Bits) = List.replicate 0 false from rfl, atom, atom, atom, triple]
  have cf (k u v : ℕ) : conflictWord k (List.replicate u false) (List.replicate v false) =
      bitEncode (conflict k u v) := by
    unfold conflictWord conflict
    rw [show ([] : Bits) = List.replicate 0 false from rfl, atom, atom, atom, triple]
  simp only [emitEdge, edgePayload, firstFrame_delimit, afterFrame_delimit, ch, cf]
  change _ = delimit (bitEncode (choice e.1)) ++
    (delimit (bitEncode (choice e.2)) ++ (delimit (bitEncode (conflict 0 e.1 e.2)) ++
      (delimit (bitEncode (conflict 1 e.1 e.2)) ++
        (delimit (bitEncode (conflict 2 e.1 e.2)) ++ []))))
  simp [List.append_assoc]

private theorem polyEmitEdge : IsPolyTime emitEdge := by
  have atom (a : ℕ) {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime (fun s => atomWord a (u s) (v s)) :=
    polyAppend (polyAppend (polyPack (polyConst (List.replicate a false))
      (hu.comp polyDelimit)) hv) (polyConst [true])
  have triple {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime (fun s => tripleWord (a s) (b s) (c s)) :=
    polyAppend (polyPack ha (hb.comp polyDelimit)) (hc.comp polyDelimit)
  have ch {u : Bits → Bits} (hu : IsPolyTime u) : IsPolyTime (fun s => choiceWord (u s)) :=
    triple (atom 0 hu (polyConst [])) (atom 1 hu (polyConst [])) (atom 2 hu (polyConst []))
  have cf (k : ℕ) : IsPolyTime (fun s => conflictWord k (firstFrame s) (afterFrame s)) :=
    triple (atom k polyFirstFrame (polyConst [])) (atom k polyAfterFrame (polyConst []))
      (atom (k + 3) polyFirstFrame polyAfterFrame)
  exact polyAppend (polyAppend (polyAppend (polyPack (ch polyFirstFrame)
    ((ch polyAfterFrame).comp polyDelimit)) ((cf 0).comp polyDelimit))
      ((cf 1).comp polyDelimit)) ((cf 2).comp polyDelimit)

private theorem emitEdge_length (s : Bits) : (emitEdge s).length ≤ 512 * (s.length + 1) := by
  have := length_frames s
  simp only [emitEdge, choiceWord, conflictWord, tripleWord, atomWord, List.length_append,
    length_delimit, List.length_replicate, List.length_nil, List.length_cons]
  omega

-- Padding gives each unread frame enough space for all five emitted constraints.
private def buffer (todo done : Bits) : Bits :=
  delimit todo ++ delimit (List.replicate (512 * todo.length) false) ++ done

private theorem buffer_length (todo done : Bits) :
    (buffer todo done).length = 1026 * todo.length + done.length + 2 := by
  simp [buffer]
  omega

private def advance (s : Bits) : Bits :=
  let todo := firstFrame s
  let next := buffer (afterFrame todo)
    (afterFrame (afterFrame s) ++ emitEdge (firstFrame todo))
  if todo.isEmpty then s else if next.length ≤ s.length then next else []

private theorem map_edge_frames : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ ps : List Bits, f (ps.flatMap delimit) = ps.flatMap emitEdge := by
  have ident : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have padding : IsPolyTime (fun s : Bits => List.replicate (512 * s.length) false) := by
    convert polySize (Polynomial.C 512 * Polynomial.X) using 1
    funext s
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have pack {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun s => buffer (a s) (b s)) :=
    polyAppend (polyPack ha ((ha.comp padding).comp polyDelimit)) hb
  have rest := polyAfterFrame.comp polyAfterFrame
  have next := pack (polyFirstFrame.comp polyAfterFrame)
    (polyAppend rest ((polyFirstFrame.comp polyFirstFrame).comp polyEmitEdge))
  have step : IsPolyTime advance := by
    have bound := (polyPair ident next).comp polyLengthLe
    unfold advance
    simpa only [Function.comp_def, decide_eq_true_eq] using
      polyIte (polyFirstFrame.comp polyIsEmpty) ident (polyIte bound next (polyConst []))
  have iter := step.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, advance]
    have hz : ([] : Bits).length = 0 := rfl
    split_ifs <;> omega)
  have run (ps : List Bits) : ∀ k : ℕ, ps.length ≤ k → ∀ acc : Bits,
      advance^[k] (buffer (ps.flatMap delimit) acc) =
        buffer [] (acc ++ ps.flatMap emitEdge) := by
    induction ps with
    | nil =>
      intro k _ acc
      simpa using Function.iterate_fixed (f := advance) (x := buffer [] acc)
        (by simp [advance, buffer]) k
    | cons p ps ih =>
      intro k hk acc
      cases k with
      | zero => simp at hk
      | succ k =>
        have hb : (buffer (ps.flatMap delimit) (acc ++ emitEdge p)).length ≤
            (buffer ((p :: ps).flatMap delimit) acc).length := by
          rw [buffer_length, buffer_length]
          have := emitEdge_length p
          simp only [List.flatMap_cons, List.length_append, length_delimit]
          omega
        have he : advance (buffer ((p :: ps).flatMap delimit) acc) =
            buffer (ps.flatMap delimit) (acc ++ emitEdge p) := by
          have hn : (delimit p ++ ps.flatMap delimit).isEmpty = false := by
            simp [List.isEmpty_eq_false_iff, List.ne_nil_of_length_pos, length_delimit]
          simp only [advance, buffer, List.flatMap_cons, List.append_assoc,
            firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true, ↓reduceIte]
          exact ite_eq_left (by
            simpa only [buffer, List.flatMap_cons, List.append_assoc] using hb)
        rw [Function.iterate_succ_apply, he, ih k (by simpa using hk)]
        simp [List.append_assoc]
  refine ⟨_, ((pack ident (polyConst [])).comp iter).comp rest, ?_⟩
  intro ps
  have count : ps.length ≤ (ps.flatMap delimit).length := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.length_cons, List.flatMap_cons,
        List.length_append, length_delimit]; omega
  have enough : ps.length ≤ (bitEncode (buffer (ps.flatMap delimit) [])).length + 1 := by
    rw [length_bitEncode_bits, buffer_length]
    omega
  simp only [Function.comp_apply, run ps _ enough]
  simp [buffer, List.append_assoc]

private def prepareStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | _, true => (2, [true, false])
  | _, false => (1, [false])

private def prepare := scan prepareStep (fun _ => []) 0

private theorem prepare_correct (n : ℕ) (es : List Edge) :
    prepare (encodeE n es) = delimit (List.replicate n false) ++
      (es.map edgePayload).flatMap delimit := by
  have right (v : ℕ) (r : Bits) :
      scan prepareStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
        delimit (List.replicate v false) ++ scan prepareStep (fun _ => []) 1 r := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, prepareStep, delimit, ih]
  have left (u v : ℕ) (r : Bits) :
      scan prepareStep (fun _ => []) 1
          (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        delimit (edgePayload (u, v)) ++ scan prepareStep (fun _ => []) 1 r := by
    induction u with
    | zero => simp [scan, prepareStep, right, edgePayload, delimit]
    | succ u ih =>
      simpa [List.replicate_succ, scan, prepareStep, edgePayload, delimit] using
        congrArg (fun s => true :: true :: true :: false :: s) ih
  have edges : scan prepareStep (fun _ => []) 1
      (es.flatMap fun e => List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false])) = (es.map edgePayload).flatMap delimit := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append, left, ih]
  have header (k : ℕ) (r : Bits) :
      prepare (List.replicate k true ++ false :: r) =
        delimit (List.replicate k false) ++ scan prepareStep (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa [prepare, List.replicate_succ, scan, prepareStep, delimit] using
        congrArg (fun s => true :: false :: s) ih
  rw [encodeE, header, edges]

private theorem polynomial_conversion : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (instanceOf n es) := by
  obtain ⟨f, hf, hmap⟩ := map_edge_frames
  have bound : IsPolyTime (fun s : Bits => List.replicate (4 * s.length + 20) false ++ [true]) :=
    polyAppend (by
      convert polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C 20) using 1
      funext s
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C])
      (polyConst [true])
  refine ⟨_, (polyScan prepareStep (fun _ => []) 0).comp
    (polyPack (polyFirstFrame.comp bound) (polyAfterFrame.comp hf)), ?_⟩
  intro n es
  have hp := prepare_correct n es
  unfold prepare at hp
  simp only [Function.comp_apply, hp, firstFrame_delimit,
    afterFrame_delimit, List.length_replicate, hmap]
  change delimit (List.replicate (4 * n + 20) false ++ [true]) ++
    (es.map edgePayload).flatMap emitEdge =
      delimit (bitEncode (2 ^ (4 * n + 20) : ℕ)) ++ bitEncode (es.flatMap constraints)
  rw [BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
  congr 1
  have code (xs : List (List ℕ)) :
      bitEncode xs = ((xs.map bitEncode).map delimit).flatten := rfl
  rw [List.flatMap_map]
  simp only [emitEdge_correct]
  clear hp
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, code, List.map_append, List.flatten_append] at ih ⊢
    rw [ih]

/-- **SAT reduces to Karp's HITTING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: R. M. Karp, "Reducibility among combinatorial problems",
1972, Main Theorem, problem 15, by the reduction EXACT COVER ∝ HITTING SET on p. 99. -/
public theorem satDec_polyManyOneRed_exactHittingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactHittingSetDec
    := by
  classical
  obtain ⟨f, hf, hconvert⟩ := polynomial_conversion
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, hconvert, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [exactHittingSetDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instance hb, feasible_instance hb, true_and]

end MetaMathlibExt.Complexity.NPComplete.ExactHittingSet
