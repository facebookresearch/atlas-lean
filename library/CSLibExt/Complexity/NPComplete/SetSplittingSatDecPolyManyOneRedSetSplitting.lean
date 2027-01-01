/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetSplittingDefs

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import all CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to SET SPLITTING

`satDec_polyManyOneRed_setSplitting` uses two reference elements in opposite parts.
Each endpoint must select a color and adjacent endpoints cannot select the same color.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetSplitting

section Helpers

open Cslib.Complexity.Karp BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MonotoneThreeSat.Machine MonotoneThreeSat.Output
open Computability Function

private def ones : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * ones k + 1

private theorem ones_pos (k : ℕ) : 0 < ones k := by
  cases k <;> simp [ones]

private theorem ones_mono : StrictMono ones :=
  strictMono_nat_of_lt_succ fun k => by simp only [ones]; omega

private def name (u : ℕ) (c : Fin 3) : ℕ := 4 * ones u + c.val

private theorem name_ge (u : ℕ) (c : Fin 3) : 4 ≤ name u c := by
  have := ones_pos u
  unfold name
  omega

private theorem name_lt {u n : ℕ} (h : u < n) (c : Fin 3) : name u c < 4 * ones n := by
  have := ones_mono h
  have := c.isLt
  unfold name
  omega

private theorem name_eq {u v : ℕ} {c d : Fin 3} :
    name u c = name v d ↔ u = v ∧ c = d := by
  constructor
  · intro h
    have hc := c.isLt
    have hd := d.isLt
    unfold name at h
    exact ⟨ones_mono.injective (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def choices (u : ℕ) : List ℕ := [0, name u 0, name u 1, name u 2]

private def exclusion (e : ℕ × ℕ) (c : Fin 3) : List ℕ := [1, name e.1 c, name e.2 c]

private def gadget (e : ℕ × ℕ) : List (List ℕ) :=
  [choices e.1, choices e.2, exclusion e 0, exclusion e 1, exclusion e 2]

private def instanceOf (n : ℕ) (es : List (ℕ × ℕ)) : SetSplittingInstance :=
  (4 * ones n, [0, 1] :: es.flatMap gadget)

private theorem instanceOf_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (instanceOf n es) := by
  have hn := ones_pos n
  have choice (u : ℕ) (hu : u < n) :
      (choices u).Nodup ∧ ∀ x ∈ choices u, x < 4 * ones n := by
    have hne (c : Fin 3) : 0 ≠ name u c := by have := name_ge u c; omega
    simp [choices, List.nodup_cons, hne, name_eq, name_lt hu]
    omega
  have excl (e : ℕ × ℕ) (he : e ∈ es) (c : Fin 3) :
      (exclusion e c).Nodup ∧ ∀ x ∈ exclusion e c, x < 4 * ones n := by
    obtain ⟨hu, hv, huv⟩ := hb e he
    have hne (u : ℕ) : 1 ≠ name u c := by have := name_ge u c; omega
    simp [exclusion, List.nodup_cons, hne, name_eq, huv, name_lt hu, name_lt hv]
    omega
  intro s hs
  change s ∈ [0, 1] :: es.flatMap gadget at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · change ([0, 1] : List ℕ).Nodup ∧ ∀ x ∈ ([0, 1] : List ℕ), x < 4 * ones n
    have h₀ : 0 < 4 * ones n := by omega
    have h₁ : 1 < 4 * ones n := by omega
    simp [h₀, h₁]
  · obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hs
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact choice e.1 (hb e he).1
    · exact choice e.2 (hb e he).2.1
    · exact excl e he 0
    · exact excl e he 1
    · exact excl e he 2

private def Splits (P : ℕ → Prop) (s : List ℕ) : Prop :=
  (∃ x ∈ s, P x) ∧ ∃ x ∈ s, ¬P x

private def Diff (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ ¬P 0

private theorem splits_reference (P : ℕ → Prop) :
    Splits P [0, 1] ↔ Diff P 1 := by
  classical
  simp [Splits, Diff]
  tauto

private theorem splits_choices (P : ℕ → Prop) (u : ℕ) :
    Splits P (choices u) ↔ ∃ c, Diff P (name u c) := by
  classical
  have colors : (∃ c, Diff P (name u c)) ↔
      Diff P (name u 0) ∨ Diff P (name u 1) ∨ Diff P (name u 2) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      fin_cases c <;> first | exact Or.inl hc | exact Or.inr (Or.inl hc) | exact Or.inr (Or.inr hc)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  rw [colors]
  simp [Splits, choices, Diff]
  tauto

private theorem splits_exclusion (P : ℕ → Prop) (ha : Diff P 1) (e : ℕ × ℕ) (c : Fin 3) :
    Splits P (exclusion e c) ↔ ¬(Diff P (name e.1 c) ∧ Diff P (name e.2 c)) := by
  classical
  simp [Splits, exclusion, Diff] at *
  tauto

private theorem splits_gadget (P : ℕ → Prop) (ha : Diff P 1) (e : ℕ × ℕ) :
    (∀ s ∈ gadget e, Splits P s) ↔
      (∃ c, Diff P (name e.1 c)) ∧ (∃ c, Diff P (name e.2 c)) ∧
        ∀ c, ¬(Diff P (name e.1 c) ∧ Diff P (name e.2 c)) := by
  simp only [gadget, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    splits_choices, splits_exclusion P ha]
  constructor
  · rintro ⟨hu, hv, h0, h1, h2⟩
    refine ⟨hu, hv, fun c => ?_⟩
    fin_cases c <;> assumption
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, h 0, h 1, h 2⟩

private theorem instanceOf_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    SetSplittingFeasible (instanceOf n es) ↔ ∃ c, ColProper c es := by
  classical
  constructor
  · rintro ⟨S, _, hsplit⟩
    let P : ℕ → Prop := (· ∈ S)
    have ha : Diff P 1 := (splits_reference P).mp (hsplit _ (by simp [instanceOf]))
    let color (u : ℕ) : Fin 3 := if h : ∃ c, Diff P (name u c) then h.choose else 0
    have chosen (u : ℕ) (h : ∃ c, Diff P (name u c)) : Diff P (name u (color u)) := by
      simpa only [color, dite_eq_left h] using h.choose_spec
    refine ⟨color, fun e he h => ?_⟩
    have hg := (splits_gadget P ha e).mp fun s hs =>
      hsplit s (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, hs⟩))
    exact hg.2.2 (color e.1) ⟨chosen _ hg.1, h ▸ chosen _ hg.2.1⟩
  · rintro ⟨color, hc⟩
    let S := (Finset.range (4 * ones n)).filter fun z =>
      z = 1 ∨ ∃ u, z = name u (color u)
    let P : ℕ → Prop := (· ∈ S)
    have h0 : ¬P 0 := by
      simp only [P, S, Finset.mem_filter, Finset.mem_range, not_and, not_or, not_exists]
      intro _
      exact ⟨by decide, fun u h => by have := name_ge u (color u); omega⟩
    have ha : Diff P 1 := by
      have hn := ones_pos n
      refine ⟨fun _ => h0, fun _ => ?_⟩
      have h₁ : 1 < 4 * ones n := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁, Or.inl rfl⟩
    have hname {u : ℕ} (hu : u < n) (c : Fin 3) : Diff P (name u c) ↔ c = color u := by
      have hne : name u c ≠ 1 := by have := name_ge u c; omega
      rw [Diff, iff_true_intro h0, iff_true]
      simp [P, S, name_lt hu, hne, name_eq]
    refine ⟨S, fun z hz => (Finset.mem_filter.mp hz).1 |> Finset.mem_range.mp, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact (splits_reference P).mpr ha
    · obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hs
      refine (splits_gadget P ha e).mpr ?_ s hs
      obtain ⟨hu, hv, _⟩ := hb e he
      simp only [hname hu, hname hv]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ ⟨h₁, h₂⟩ => hc e he (h₁.symm.trans h₂)⟩

-- Reframe each unary numeral as the binary representation of `ones u`.
private def numeral (u : ℕ) : List Bool := List.replicate (u + 1) true

private theorem encode_ones (u : ℕ) : encodeNat (ones u) = numeral u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [ones, Emit3.encodeNat_bit1, ih, numeral, List.replicate_succ]; rfl

private def unaryStep (_ : Unit) (b : Bool) : Unit × List Bool :=
  ((), if b then [true, true] else [true, true, false])

private def framed : List Bool → List Bool := scan unaryStep (fun _ => []) ()

private theorem framed_unary (u : ℕ) (rest : List Bool) :
    framed (List.replicate u true ++ false :: rest) = delimit (numeral u) ++ framed rest := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [numeral, List.replicate_succ, List.cons_append, delimit] at ih ⊢
    change true :: true :: framed (List.replicate u true ++ false :: rest) = _
    rw [ih]

private def edgeFrames (es : List (ℕ × ℕ)) : List Bool :=
  es.flatMap fun e => delimit (numeral e.1) ++ delimit (numeral e.2)

private theorem framed_edges (es : List (ℕ × ℕ)) : framed (edgeBits es) = edgeFrames es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    change framed (List.replicate e.1 true ++ false ::
      (List.replicate e.2 true ++ false :: edgeBits es)) = _
    rw [framed_unary, framed_unary, ih]
    simp [edgeFrames, List.append_assoc]

private def tag (c : Fin 3) : List Bool := [c == 1, c == 2]

private theorem encode_name (u : ℕ) (c : Fin 3) :
    bitEncode (name u c) = tag c ++ numeral u := by
  have hp := ones_pos u
  have h₀ : 0 < 2 * ones u := by omega
  have h₁ : 0 < 2 * ones u + 1 := by omega
  fin_cases c
  · change encodeNat (4 * ones u + 0) = false :: false :: numeral u
    rw [Nat.add_zero, show 4 * ones u = 2 * (2 * ones u) by omega,
      Emit3.encodeNat_bit0 _ h₀, Emit3.encodeNat_bit0 _ hp, encode_ones]
  · change encodeNat (4 * ones u + 1) = true :: false :: numeral u
    rw [show 4 * ones u + 1 = 2 * (2 * ones u) + 1 by omega,
      Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ hp, encode_ones]
  · change encodeNat (4 * ones u + 2) = false :: true :: numeral u
    rw [show 4 * ones u + 2 = 2 * (2 * ones u + 1) by omega,
      Emit3.encodeNat_bit0 _ h₁, Emit3.encodeNat_bit1, encode_ones]

private theorem delimit_eq_quoted (w : List Bool) : delimit w = quoted w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [delimit, quoted, ih]

private def namePattern (c : Fin 3) : Pattern := [.text (tag c), .source List.singleton]

private theorem eval_namePattern (c : Fin 3) (w : List Bool) :
    (namePattern c).eval w = tag c ++ w := by
  have hw : w.flatMap List.singleton = w := by induction w <;> simp_all [List.singleton]
  simp [namePattern, Pattern.eval, Piece.eval, hw]

private def quotePattern (p : Pattern) : Pattern :=
  p.map fun
    | .text w => .text (quoted w)
    | .source f => .source (quoted ∘ f)

private theorem eval_quotePattern (p : Pattern) (w : List Bool) :
    (quotePattern p).eval w = quoted (p.eval w) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have he : (quotePattern (a :: p)).eval w =
        (match a with | .text v => Piece.text (quoted v) | .source f => .source (quoted ∘ f)).eval w
          ++ (quotePattern p).eval w := rfl
    rw [he, ih]
    cases a <;> simp [Pattern.eval, Piece.eval, quoted, List.flatMap_assoc, Function.comp_def]

-- A set element is framed as a numeral and then quoted into its enclosing set.
private def atom (c : Fin 3) : Pattern := quotePattern (namePattern c).frame

private def anchor (a : ℕ) : Piece := .text (quoted (delimit (bitEncode a)))

private def closeSet : Piece := .text [false]

private def choicePattern : Pattern :=
  [anchor 0] ++ atom 0 ++ atom 1 ++ atom 2 ++ [closeSet]

private def firstPattern (c : Fin 3) : Pattern := [anchor 1] ++ atom c

private def lastPattern (c : Fin 3) : Pattern := atom c ++ [closeSet]

private def edgeOutput (u v : List Bool) : List Bool :=
  choicePattern.eval u ++ choicePattern.eval v ++
    (firstPattern 0).eval u ++ (lastPattern 0).eval v ++
    (firstPattern 1).eval u ++ (lastPattern 1).eval v ++
    (firstPattern 2).eval u ++ (lastPattern 2).eval v

private theorem edgeOutput_code (u v : ℕ) :
    edgeOutput (numeral u) (numeral v) = bitEncode (gadget (u, v)) := by
  have ha (c : Fin 3) (j : ℕ) :
      (atom c).eval (numeral j) = quoted (delimit (bitEncode (name j c))) := by
    rw [atom, eval_quotePattern, eval_frame, eval_namePattern, encode_name]
  simp only [edgeOutput, choicePattern, firstPattern, lastPattern, show
    ∀ (p q : Pattern) w, (p ++ q).eval w = p.eval w ++ q.eval w from
      fun p q w => List.flatMap_append, ha]
  simp only [anchor, closeSet, gadget, choices, exclusion, enc_cons, enc_nil]
  simp [Pattern.eval, Piece.eval, delimit_eq_quoted, quoted, List.append_assoc]

private def headerPattern : Pattern :=
  (namePattern 0).frame ++ [.text (delimit (bitEncode ([0, 1] : List ℕ)))]

private theorem header_code (n : ℕ) :
    headerPattern.eval (numeral n) =
      delimit (bitEncode (4 * ones n)) ++ delimit (bitEncode ([0, 1] : List ℕ)) := by
  have hn : bitEncode (4 * ones n) = tag 0 ++ numeral n := by
    simpa only [name, Fin.val_zero, Nat.add_zero] using encode_name n 0
  have he : headerPattern.eval (numeral n) =
      (namePattern 0).frame.eval (numeral n) ++ delimit (bitEncode ([0, 1] : List ℕ)) := by
    simp [headerPattern, Pattern.eval, Piece.eval]
  rw [he, eval_frame, eval_namePattern, ← hn]

private inductive Stack
  | input | left | right | rev | trash | output
  deriving DecidableEq

private instance : Finite Stack := by
  let f : Stack → Fin 6
    | .input => 0
    | .left => 1
    | .right => 2
    | .rev => 3
    | .trash => 4
    | .output => 5
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)

local infixr:55 " ▷▷ " => MonotoneThreeSat.Input.seq

private noncomputable def emitEdge : Op Stack Unit :=
  Op.emit .left .rev (by decide) choicePattern ▷▷
  Op.emit .right .rev (by decide) choicePattern ▷▷
  Op.emit .left .rev (by decide) (firstPattern 0) ▷▷
  Op.emit .right .rev (by decide) (lastPattern 0) ▷▷
  Op.emit .left .rev (by decide) (firstPattern 1) ▷▷
  Op.emit .right .rev (by decide) (lastPattern 1) ▷▷
  Op.emit .left .rev (by decide) (firstPattern 2) ▷▷
  Op.emit .right .rev (by decide) (lastPattern 2)

private theorem emitEdge_eval (S : Store Stack) :
    emitEdge.eval S =
      some ((), update S .rev ((edgeOutput (S .left) (S .right)).reverse ++ S .rev)) := by
  simp [emitEdge, MonotoneThreeSat.Input.seq, Op.eval_bind, Op.emit_eval, edgeOutput,
    List.reverse_append, List.append_assoc]

private def layout (x rev trash out : List Bool) : Store Stack
  | .input => x
  | .rev => rev
  | .trash => trash
  | .output => out
  | _ => []

private theorem fit_layout {x rev trash out : List Bool} {B : ℕ}
    (hx : x.length ≤ B) (hr : rev.length ≤ B) (ht : trash.length ≤ B) (ho : out.length ≤ B) :
    fit (layout x rev trash out) B := by
  intro k
  cases k <;> simp_all [layout]

private noncomputable def init : Op Stack Unit :=
  Op.split .input .left ▷▷
  Op.emit .left .rev (by decide) headerPattern ▷▷
  Op.move .left .trash

private noncomputable def step : Op Stack Bool :=
  Op.bind (Op.empty .input) fun empty =>
    if empty then Op.move .rev .output ▷▷ Op.pure false else
    Op.split .input .left ▷▷ Op.split .input .right ▷▷ emitEdge ▷▷
    Op.move .left .trash ▷▷ Op.move .right .trash ▷▷ Op.pure true

private theorem init_eval (x : List Bool) :
    init.eval (layout x [] [] []) =
      (undelimit x).map (fun (w, rest) =>
        ((), layout rest (headerPattern.eval w).reverse w.reverse [])) := by
  cases h : undelimit x with
  | none =>
    simp [init, MonotoneThreeSat.Input.seq, Op.eval_bind, Op.split, layout, h]
  | some pair =>
    obtain ⟨w, rest⟩ := pair
    simp only [init, MonotoneThreeSat.Input.seq, Op.eval_bind, Op.split, layout,
      h, Option.map_some, Option.bind_some, Op.emit_eval, Op.move]
    congr 2
    funext k
    cases k <;> simp [put2, layout]

private theorem step_empty (rev trash : List Bool) :
    step.eval (layout [] rev trash []) = some (false, layout [] [] trash rev.reverse) := by
  change (Op.move Stack.rev Stack.output ▷▷ Op.pure false).eval _ = _
  simp only [MonotoneThreeSat.Input.seq, Op.eval_bind, Op.move, Option.bind_some, Op.pure]
  congr 2
  funext k
  cases k <;> simp [put2, layout]

private theorem step_nonempty {x : List Bool} (hx : x ≠ []) (rev trash : List Bool) :
    step.eval (layout x rev trash []) = (do
      let (u, rest) ← undelimit x
      let (v, tail) ← undelimit rest
      some (true, layout tail ((edgeOutput u v).reverse ++ rev)
        (v.reverse ++ u.reverse ++ trash) [])) := by
  cases h : undelimit x with
  | none =>
    simp [step, MonotoneThreeSat.Input.seq, Op.eval_bind, Op.empty, Op.split, layout, hx, h]
  | some pair =>
    obtain ⟨u, rest⟩ := pair
    cases hr : undelimit rest with
    | none =>
      simp [step, MonotoneThreeSat.Input.seq, Op.eval_bind, Op.empty, Op.split, put2, layout,
        hx, h, hr]
    | some pair =>
      obtain ⟨v, tail⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hs : step.eval (layout x rev trash []) =
          (Op.split Stack.input Stack.left ▷▷ Op.split .input .right ▷▷ emitEdge ▷▷
            Op.move .left .trash ▷▷ Op.move .right .trash ▷▷ Op.pure true).eval
              (layout x rev trash []) := by
        simp [step, Op.eval_bind, Op.empty, layout, hx]
      rw [hs]
      have hi : put2 (layout x rev trash []) Stack.input Stack.left rest
          (u ++ layout x rev trash [] Stack.left) Stack.input = rest := rfl
      simp only [MonotoneThreeSat.Input.seq, Op.eval_bind, Op.split,
        show layout x rev trash [] Stack.input = x from rfl, h, Option.map_some, Option.bind_some,
        hi, hr, emitEdge_eval, Op.move, Op.pure]
      congr 2
      funext k
      cases k <;> simp [put2, layout, List.append_assoc]

private def edgeLoop : ℕ → List Bool → Option (List Bool)
  | 0, x => if x.isEmpty then some [] else none
  | fuel + 1, x =>
    if x.isEmpty then some [] else do
      let (u, rest) ← undelimit x
      let (v, tail) ← undelimit rest
      let next ← edgeLoop fuel tail
      some (edgeOutput u v ++ next)

-- Each remaining pair of frames consumes fuel and extends both accumulators by a bounded amount.
private theorem loop_run (fuel N B : ℕ) (x rev trash : List Bool)
    (hx : x.length ≤ fuel) (hf : fuel ≤ N) (hNB : N ≤ B)
    (hr : rev.length + fuel * (step.C * (N + 1)) ≤ B)
    (ht : trash.length + fuel * (step.C * (N + 1)) ≤ B) :
    ∃ o, Code.Partial.Works (Code.Partial.iterate step.code)
      ((fuel + 1) * (step.C * (B + 1))) (workspace (layout x rev trash [])) o ∧
      (o.map (fun p => p.2 (some Stack.output))) = (edgeLoop fuel x).map (rev.reverse ++ ·) := by
  induction fuel generalizing x rev trash with
  | zero =>
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hfit : fit (layout [] rev trash []) B :=
      fit_layout (by simp) (by omega) (by omega) (by simp)
    have hs := step.run _ B hfit
    rw [step_empty] at hs
    exact ⟨_, by simpa only [Nat.zero_add, Nat.one_mul] using Code.Partial.repeat_stop hs,
      by simp [edgeLoop, workspace, layout]⟩
  | succ fuel ih =>
    have hfit : fit (layout x rev trash []) B :=
      fit_layout (by omega) (by omega) (by omega) (by simp)
    have hs := step.run _ B hfit
    by_cases he : x = []
    · subst x
      rw [step_empty] at hs
      exact ⟨_, (Code.Partial.repeat_stop hs).mono (by
        exact Nat.le_mul_of_pos_left _ (by omega)), by simp [edgeLoop, workspace, layout]⟩
    rw [step_nonempty he] at hs
    cases hu : undelimit x with
    | none =>
      simp only [hu, Option.bind_eq_bind, Option.bind_none, pack, Option.map_none] at hs
      exact ⟨none, (Code.Partial.repeat_fail hs).mono (Nat.le_mul_of_pos_left _ (by omega)),
        by simp [edgeLoop, he, hu]⟩
    | some p =>
      obtain ⟨u, rest⟩ := p
      cases hv : undelimit rest with
      | none =>
        simp only [hu, hv, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          pack, Option.map_none] at hs
        exact ⟨none, (Code.Partial.repeat_fail hs).mono (Nat.le_mul_of_pos_left _ (by omega)),
          by simp [edgeLoop, he, hu, hv]⟩
      | some p =>
        obtain ⟨v, tail⟩ := p
        simp only [hu, hv, Option.bind_eq_bind, Option.bind_some, pack, Option.map_some] at hs
        have hx' : tail.length ≤ fuel := by
          rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu,
            (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hv] at hx
          simp only [List.length_append, length_delimit] at hx
          omega
        have hgrow : fit (layout tail (edgeOutput u v).reverse (v.reverse ++ u.reverse) [])
            (step.C * (N + 1)) := by
          apply step.size (layout x [] [] []) N true
          · exact fit_layout (by omega) (by simp) (by simp) (by simp)
          · simp [step_nonempty he, hu, hv]
        have hrev := hgrow .rev
        have htrash := hgrow .trash
        simp only [layout, List.length_reverse, List.length_append] at hrev htrash
        obtain ⟨o, ho, hout⟩ := ih tail ((edgeOutput u v).reverse ++ rev)
          (v.reverse ++ u.reverse ++ trash) hx' (by omega)
          (by simp only [List.length_append, List.length_reverse, Nat.succ_mul] at hr ⊢; omega)
          (by simp only [List.length_append, List.length_reverse, Nat.succ_mul] at ht ⊢; omega)
        refine ⟨o, (Code.Partial.repeat_more hs ho).mono ?_, ?_⟩
        · simp only [Nat.add_mul, Nat.one_mul]
          omega
        · rw [hout]
          cases htail : edgeLoop fuel tail <;> simp [edgeLoop, he, hu, hv, htail, List.append_assoc]

private noncomputable def program : P (Option Stack) Unit :=
  Code.Partial.bind init.code fun _ => Code.Partial.iterate step.code

private def translate (x : List Bool) : List Bool :=
  ((undelimit x).bind fun (w, rest) =>
    (edgeLoop x.length rest).map (headerPattern.eval w ++ ·)).getD []

private theorem translate_poly : Cslib.Complexity.IsPolyTime translate := by
  classical
  let N : Polynomial ℕ := Polynomial.C init.C * (Polynomial.X + 1) + Polynomial.X
  let B := N + N * (Polynomial.C step.C * (N + 1))
  let time := Polynomial.C init.C * (Polynomial.X + 1) + (N + 1) * (Polynomial.C step.C * (B + 1))
  apply isPolyTime_of_partial program (some Stack.input) (some Stack.output) translate time
  intro x
  have hinit : update (fun _ => []) (some Stack.input) x = workspace (layout x [] [] []) := by
    funext k
    rcases k with _ | k
    · rfl
    · cases k <;> rfl
  rw [hinit]
  let I := init.C * (x.length + 1)
  let n := I + x.length
  let b := n + n * (step.C * (n + 1))
  have htime : time.eval x.length = I + (n + 1) * (step.C * (b + 1)) := by
    simp [time, B, N, b, n, I]
  rw [htime]
  have hfit : fit (layout x [] [] []) x.length :=
    fit_layout le_rfl (by simp) (by simp) (by simp)
  have hi := init.run _ x.length hfit
  change Code.Partial.Works init.code I (workspace (layout x [] [] [])) _ at hi
  rw [init_eval] at hi
  have finish (o : Option (Unit × Store (Option Stack)))
      (ho : Code.Partial.Works program (I + (n + 1) * (step.C * (b + 1)))
        (workspace (layout x [] [] [])) o)
      (h : (o.map (fun p => p.2 (some Stack.output))).getD [] = translate x) :
      program.Runs (I + (n + 1) * (step.C * (b + 1))) (workspace (layout x [] [] []))
        (fun a T => (if a.isSome then T (some Stack.output) else []) = translate x) := by
    apply ho.weaken le_rfl
    intro a T he
    cases a <;> simpa [← he] using h
  cases hu : undelimit x with
  | none =>
    simp only [hu, Option.map_none, pack] at hi
    exact finish none ((Code.Partial.bind_none hi).mono (Nat.le_add_right ..))
      (by simp [translate, hu])
  | some p =>
    obtain ⟨w, rest⟩ := p
    simp only [hu, Option.map_some, pack] at hi
    have hu' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    have hx : rest.length ≤ x.length := by rw [hu', List.length_append]; omega
    have hg := init.size (layout x [] [] []) x.length ()
      (layout rest (headerPattern.eval w).reverse w.reverse []) hfit (by simp [init_eval, hu])
    have hr : (headerPattern.eval w).reverse.length ≤ I := hg .rev
    have ht : w.reverse.length ≤ I := hg .trash
    have hxn : x.length ≤ n := Nat.le_add_left ..
    have hin : I ≤ n := Nat.le_add_right ..
    have hnb : n ≤ b := Nat.le_add_right ..
    have hm := Nat.mul_le_mul_right (step.C * (n + 1)) hxn
    obtain ⟨o, ho, hout⟩ := loop_run x.length n b rest (headerPattern.eval w).reverse w.reverse
      hx hxn hnb (by change _ ≤ n + _; omega) (by change _ ≤ n + _; omega)
    refine finish o ?_ ?_
    · have hrun := Code.Partial.bind_some
        (q := fun _ : Unit => Code.Partial.iterate step.code) hi ho
      exact hrun.mono (Nat.add_le_add_left
        (Nat.mul_le_mul_right (step.C * (b + 1)) (Nat.add_le_add_right hxn 1)) I)
    · rw [hout]
      simp only [List.reverse_reverse, translate, hu, Option.bind_some]

private theorem edgeLoop_frames (es : List (ℕ × ℕ)) (fuel : ℕ) (hf : es.length ≤ fuel) :
    edgeLoop fuel (edgeFrames es) = some (bitEncode (es.flatMap gadget)) := by
  induction es generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons e es ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      obtain ⟨u, v⟩ := e
      have he : edgeFrames ((u, v) :: es) =
          delimit (numeral u) ++ (delimit (numeral v) ++ edgeFrames es) := by
        simp [edgeFrames, List.append_assoc]
      rw [he, edgeLoop]
      have hn : delimit (numeral u) ++ (delimit (numeral v) ++ edgeFrames es) ≠ [] := by
        cases numeral u <;> simp [delimit]
      simp only [List.isEmpty_iff, hn, ite_false, undelimit_delimit, Option.bind_eq_bind,
        Option.bind_some,
        ih fuel (by simpa using hf), edgeOutput_code, List.flatMap_cons, enc_append]

private theorem edge_count (es : List (ℕ × ℕ)) : es.length ≤ (edgeFrames es).length := by
  induction es with
  | nil => simp [edgeFrames]
  | cons e es ih =>
    simp only [edgeFrames, List.flatMap_cons, List.length_cons, List.length_append, length_delimit]
      at ih ⊢
    omega

private theorem translate_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    translate (framed (encodeE n es)) = bitEncode (instanceOf n es) := by
  rw [encodeE_eq, framed_unary, framed_edges]
  have h : es.length ≤ (delimit (numeral n) ++ edgeFrames es).length := by
    have := edge_count es
    simp only [List.length_append]
    omega
  simp only [translate, undelimit_delimit, Option.bind_some, edgeLoop_frames _ _ h,
    Option.map_some, Option.getD_some, header_code, List.append_assoc]
  rfl

private theorem translate_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = setSplittingDec (translate (framed (encodeE n es))) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, translate_graph]
  simp only [and_iff_right hr, setSplittingDec, bitDecode_bitEncode, decide_eq_true_eq,
    instanceOf_wellFormed hb, true_and, instanceOf_feasible hb, colorable_iff_exists_colProper hb]

end Helpers

/-- **SAT reduces to SET SPLITTING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET SPLITTING (hypergraph 2-coloring); S. Lovasz, "Coverings and colorings
of hypergraphs" (1973). -/
public theorem satDec_polyManyOneRed_setSplitting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec setSplittingDec
    := by
  open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan in
  refine ⟨translate ∘ framed ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan unaryStep (fun _ => []) ())).comp translate_poly, ?_⟩
  intro x
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    exact translate_correct _ _ (by decide)
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    exact translate_correct _ _ fun e he =>
      (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)

end MetaMathlibExt.Complexity.NPComplete.SetSplitting
