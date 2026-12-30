/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonTautologyDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.HamPathEmitSpec
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# SAT reduces to NON-TAUTOLOGY

The reduction sends each valid CNF to a postfix expression that is false exactly on
its satisfying assignments. Malformed SAT inputs map to no-instances.
-/

/- Keep the disjunction of the current clause above the conjunction of the completed
clauses on the postfix stack. Start them at false and true respectively, so empty
clauses and the empty CNF need no special cases. The last implication into the
empty disjunction negates the conjunction.

The emitter adapts the reversed token scan of `Karp.MonotoneThreeSat` and the binary
variable bound of `Karp.MinOnesThreeSat`. Each token contributes a fixed bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology

open Cslib.Logic.LegacyPL Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier BitstringEncoding

local notation "Expr" => Proposition (WithBot ℕ)
local notation "Code" => List (ℕ × ℕ)

private def unitExpr : Expr := .imp (.atom (↑(0 : ℕ))) (.atom (↑(0 : ℕ)))
private def zeroExpr : Expr := .neg unitExpr

@[simp] private theorem eval_unit (σ : ℕ → Bool) : unitExpr.evalBool (valuation σ) = true := by
  change (!σ 0 || σ 0) = true
  cases σ 0 <;> rfl

@[simp] private theorem eval_zero (σ : ℕ → Bool) : zeroExpr.evalBool (valuation σ) = false := by
  change (!unitExpr.evalBool (valuation σ) || false) = false
  rw [eval_unit]; rfl

private def initial : Code := [(0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (4, 0), (1, 0)]

private def joinLit (p : Bool) : Code := if p then [(3, 0)] else [(1, 0), (3, 0)]

private def literal (l : ℕ × Bool) : Code := (0, l.1) :: joinLit l.2

-- Each block starts with a variable, including the boundaries: conjoining with
-- `u₀ → u₀` preserves the current clause and makes the variable prefix uniform.
private def boundary : Code :=
  [(0, 0), (0, 0), (4, 0), (2, 0), (2, 0), (0, 0), (0, 0), (4, 0), (1, 0)]

private def finish : Code := [(0, 0), (0, 0), (4, 0), (2, 0), (4, 0)]

private def clause (c : CNFClause) : Code := c.flatMap literal ++ boundary

private def formulaCode (φ : CNF) : Code := initial ++ φ.flatMap clause ++ finish

private theorem read_lits (c : CNFClause) (D A : Expr) :
    ∃ E : Expr, (c.flatMap literal).foldl pushToken (some [D, A]) = some [E, A] ∧
      ∀ σ, E.evalBool (valuation σ) = true ↔ D.evalBool (valuation σ) = true ∨ c.Satisfies σ := by
  induction c generalizing D with
  | nil => exact ⟨D, rfl, fun σ => by simp⟩
  | cons l c ih =>
    let V : Expr := .atom (↑l.1)
    let L := if l.2 then V else Proposition.neg V
    have step : (literal l).foldl pushToken (some [D, A]) = some [Proposition.or D L, A] := by
      rcases l with ⟨x, _ | _⟩ <;> rfl
    obtain ⟨E, he, hs⟩ := ih (.or D L)
    refine ⟨E, by rw [List.flatMap_cons, List.foldl_append, step, he], fun σ => ?_⟩
    have hl : L.evalBool (valuation σ) = true ↔ CNFLiteral.Satisfies σ l := by
      rcases l with ⟨x, _ | _⟩
      · change (!σ x || false) = true ↔ σ x = false
        simp
      · rfl
    rw [hs, Proposition.evalBool, Bool.or_eq_true, hl, CNFClause.satisfies_cons, or_assoc]

private theorem read_clauses (φ : CNF) (A : Expr) :
    ∃ E : Expr, (φ.flatMap clause).foldl pushToken (some [zeroExpr, A]) = some [zeroExpr, E] ∧
      ∀ σ, E.evalBool (valuation σ) = true ↔ A.evalBool (valuation σ) = true ∧ φ.Satisfies σ := by
  induction φ generalizing A with
  | nil => exact ⟨A, rfl, fun σ => by simp⟩
  | cons c φ ih =>
    obtain ⟨D, hd, hs⟩ := read_lits c zeroExpr A
    obtain ⟨E, he, ht⟩ := ih (.and A (.and D unitExpr))
    refine ⟨E, ?_, fun σ => ?_⟩
    · rw [List.flatMap_cons, clause, List.foldl_append, List.foldl_append, hd]
      exact he
    · rw [ht, CNF.satisfies_cons]
      simp only [Proposition.evalBool, eval_unit, Bool.and_true, Bool.and_eq_true, hs,
        eval_zero, Bool.false_eq_true, false_or, and_assoc]

private theorem parse_formulaCode (φ : CNF) :
    ∃ E : Expr, parse (formulaCode φ) = some E ∧
      ∀ σ, E.evalBool (valuation σ) = false ↔ φ.Satisfies σ := by
  obtain ⟨A, ha, hs⟩ := read_clauses φ unitExpr
  refine ⟨.imp A (.and zeroExpr unitExpr), ?_, fun σ => ?_⟩
  · have start : initial.foldl pushToken (some []) = some [zeroExpr, unitExpr] := rfl
    rw [parse, formulaCode, List.foldl_append, List.foldl_append, start, ha]
    rfl
  · simp only [Proposition.evalBool, eval_zero, eval_unit, Bool.and_true, Bool.or_false,
      Bool.not_eq_false', hs, true_and]

private def output (φ : CNF) :=
  bitEncode ((2 ^ (toks φ).length, formulaCode φ) : NonTautologyInstance)

private theorem output_correct (φ : CNF) : nonTautologyDec (output φ) = true ↔ CNFSat φ := by
  obtain ⟨E, he, hs⟩ := parse_formulaCode φ
  have hw : WellFormed (2 ^ (toks φ).length, formulaCode φ) := by
    refine ⟨by simp [he], ?_⟩
    rintro ⟨k, x⟩ hx (hk : k = 0)
    subst k
    by_cases hx0 : x = 0
    · subst x; exact Nat.two_pow_pos _
    simp only [formulaCode, List.mem_append, List.mem_flatMap, clause] at hx
    rcases hx with (hi | ⟨c, hc, hl⟩) | hf
    · simp [initial, hx0] at hi
    · rcases hl with ⟨⟨y, b⟩, hl, h⟩ | hb
      · have hxy : x = y := by cases b <;> simpa [literal, joinLit] using h
        subst x
        apply Nat.size_le.mp
        simpa using EmitHam.name_le φ y (mem_varsOf hl hc)
      · simp [boundary, hx0] at hb
    · simp [finish, hx0] at hf
  simp only [output, nonTautologyDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hw, cnfSat_iff_exists_satisfies]
  simp only [NonTautologyFeasible, he, Option.some.injEq, exists_eq_left', hs]

/-! ### Framing the postfix code

Each literal, clause boundary and final block starts with a variable. Emit its common
prefix `10` at the end of the preceding block; then the name bits can be emitted as
soon as they occur. At a boundary the pending variable is `u₀`, whose name is empty.
-/

open Cslib.Complexity.DenseSAT.Converter

private def emit : Sym → List Bool
  | .bit b => [true, b]
  | .lit p => false :: (bitEncode (joinLit p) ++ [true, false])
  | .cl => false :: (bitEncode boundary.tail ++ [true, false])
  | _ => []

private def suffixBits := false :: bitEncode finish.tail

private theorem literal_bits (l : ℕ × Bool) :
    bitEncode (literal l) ++ [true, false] = [true, false] ++ (litToks l).flatMap emit := by
  rw [literal, bitEncode_cons]
  change (delimit (false :: Computability.encodeNat l.1) ++ _) ++ _ = _
  rw [delimit, Emit3.delimit_eq]
  simp [litToks, List.flatMap_append, List.flatMap_map, emit, List.append_assoc]

private theorem clause_bits (c : CNFClause) :
    bitEncode (clause c) ++ [true, false] = [true, false] ++ (clauseToks c).flatMap emit := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hc : clause (l :: c) = literal l ++ clause c := by simp [clause]
    have ht : clauseToks (l :: c) = litToks l ++ clauseToks c := by simp [clauseToks]
    rw [hc, bitEncode_eq_flatMap, List.flatMap_append, ← bitEncode_eq_flatMap,
      ← bitEncode_eq_flatMap, List.append_assoc, ih, ← List.append_assoc, literal_bits,
      ht, List.flatMap_append, List.append_assoc]

private theorem formula_bits (φ : CNF) :
    bitEncode (φ.flatMap clause) ++ [true, false] = [true, false] ++ (toks φ).flatMap emit := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [List.flatMap_cons, bitEncode_eq_flatMap, List.flatMap_append, ← bitEncode_eq_flatMap,
      ← bitEncode_eq_flatMap, List.append_assoc, ih, ← List.append_assoc, clause_bits]
    simp [toks]

private def prefixBits := [true, true, false] ++ bitEncode initial ++ [true, false]

private theorem output_bits (φ : CNF) :
    output φ = (List.replicate (toks φ).length false).flatMap (fun b => [true, b]) ++
      prefixBits ++ (toks φ).flatMap emit ++ suffixBits := by
  change delimit (Computability.encodeNat (2 ^ (toks φ).length)) ++ bitEncode (formulaCode φ) = _
  have last : bitEncode finish = [true, false] ++ suffixBits := rfl
  rw [Emit3.encodeNat_two_pow, Emit3.delimit_eq, List.flatMap_append, formulaCode,
    bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_append,
    ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap, last]
  simp only [prefixBits, List.append_assoc]
  rw [← List.append_assoc (bitEncode (φ.flatMap clause)), formula_bits]
  rfl

/-! ### Reversed scan and header

The two passes use one step per symbol each. First prepend the block for each symbol
and save one counter mark. Then prepend one framed zero per mark, completing the
little-endian code of the variable bound.
-/

open Turing TM2Program Function

private inductive PostfixStack
  | tokens | count | out
  deriving DecidableEq

private instance finitePostfixStack : Fintype PostfixStack :=
  Fintype.ofList [.tokens, .count, .out] (fun k => by cases k <;> decide)

@[reducible] private def alphabet : PostfixStack → Type
  | .tokens => Sym
  | .count | .out => Bool

private instance finiteAlphabet (k : PostfixStack) : Fintype (alphabet k) := by
  cases k <;> infer_instance

private inductive PC
  | init | scan | header | done
  deriving DecidableEq

private instance finitePC : Fintype PC :=
  Fintype.ofList [.init, .scan, .header, .done] (fun p => by cases p <;> decide)

noncomputable section

private abbrev Instr := TM2.Stmt alphabet PC Bool

private def onToken (s : Sym) (next : Instr) : Instr :=
  .peek .tokens (fun _ t => decide (t = some s)) <| .branch id
    (.pop .tokens (fun _ _ => false) <| .push .count (fun _ => false) <|
      pushList .out (emit s).reverse (.goto fun _ => .scan)) next

private def prog : PC → Instr
  | .init => pushList .out suffixBits.reverse (.goto fun _ => .scan)
  | .scan => Finset.univ.toList.foldr onToken
      (pushList .out prefixBits.reverse (.goto fun _ => .header))
  | .header => .pop .count (fun _ t => t.isSome) <| .branch id
      (.push .out (fun _ => false) <| .push .out (fun _ => true) <| .goto fun _ => .header)
      (.goto fun _ => .done)
  | .done => .halt

private def layout (ts : List Sym) (n : ℕ) (bs : List Bool) : ∀ k, List (alphabet k)
  | .tokens => ts
  | .count => List.replicate n false
  | .out => bs

private theorem scan_step (s : Sym) (ts : List Sym) (n : ℕ) (bs : List Bool) (v : Bool)
    (ss : List Sym) (hs : s ∈ ss) (q : Instr) :
    TM2.stepAux (ss.foldr onToken q) v (layout (s :: ts) n bs) =
      ⟨some .scan, false, layout ts (n + 1) (emit s ++ bs)⟩ := by
  induction ss generalizing v with
  | nil => simp at hs
  | cons a ss ih =>
    by_cases ha : s = a
    · subst a
      simp only [List.foldr_cons, onToken, TM2.stepAux, layout, List.head?_cons, decide_true,
        id_eq, Bool.cond_true, List.tail_cons, stepAux_pushList, List.reverse_reverse]
      congr 1; funext k; cases k <;> rfl
    · simpa [onToken, TM2.stepAux, layout, ha] using
        ih false ((List.mem_cons.mp hs).resolve_left ha)

private theorem scan_run (ts : List Sym) (n : ℕ) (bs : List Bool) (v : Bool) :
    ∃ w, Run prog (ts.length + 1) ⟨some .scan, v, layout ts n bs⟩
      ⟨some .header, w,
        layout [] (n + ts.length) (prefixBits ++ ts.reverse.flatMap emit ++ bs)⟩ := by
  induction ts generalizing n bs v with
  | nil =>
    have skip (ss : List Sym) (q : Instr) (v : Bool) :
        ∃ w, TM2.stepAux (ss.foldr onToken q) v (layout [] n bs) =
          TM2.stepAux q w (layout [] n bs) := by
      induction ss generalizing v with
      | nil => exact ⟨v, rfl⟩
      | cons a ss ih => simpa [onToken, TM2.stepAux, layout] using ih false
    obtain ⟨w, hw⟩ := skip Finset.univ.toList
      (pushList .out prefixBits.reverse (.goto fun _ => .header)) v
    refine ⟨w, Run.single ?_⟩
    rw [prog, hw, stepAux_pushList, List.reverse_reverse]
    simp only [TM2.stepAux, List.length_nil, Nat.add_zero, List.reverse_nil, List.flatMap_nil,
      List.append_nil]
    congr 1; funext k; cases k <;> rfl
  | cons s ts ih =>
    have step : Run prog 1 ⟨some .scan, v, layout (s :: ts) n bs⟩
        ⟨some .scan, false, layout ts (n + 1) (emit s ++ bs)⟩ :=
      Run.single (scan_step s ts n bs v Finset.univ.toList (by simp) _)
    obtain ⟨w, rest⟩ := ih (n + 1) (emit s ++ bs) false
    refine ⟨w, ?_⟩
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step.trans rest

private theorem header_run (n : ℕ) (bs : List Bool) (v : Bool) :
    Run prog (n + 1) ⟨some .header, v, layout [] n bs⟩
      ⟨some .done, false,
        layout [] 0 ((List.replicate n false).flatMap (fun b => [true, b]) ++ bs)⟩ := by
  induction n generalizing bs v with
  | zero =>
    apply Run.single
    simp only [prog, TM2.stepAux, layout, List.replicate_zero, List.head?_nil, Option.isSome_none,
      id_eq, Bool.cond_false, List.flatMap_nil, List.nil_append]
    congr 1; funext k; cases k <;> rfl
  | succ n ih =>
    have step : Run prog 1 ⟨some .header, v, layout [] (n + 1) bs⟩
        ⟨some .header, true, layout [] n (true :: false :: bs)⟩ := by
      apply Run.single
      simp only [prog, TM2.stepAux, layout, List.replicate_succ, List.head?_cons,
        Option.isSome_some, id_eq, Bool.cond_true]
      congr 1; funext k; cases k <;> rfl
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm] using
      step.trans (ih (true :: false :: bs) true)

private abbrev postfixEmitter : Emitter where
  K := PostfixStack
  Γ := alphabet
  L := PC
  prog := prog
  start := .init
  done := .done
  start_ne_done := by decide
  prog_done := rfl
  cT := .tokens
  cO := .out
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g := output
  noOut := []
  B n := 2 * n + 3
  B_mono _ _ h := by dsimp; omega
  run φ v S ht ho h0 := by
    have hS : S = layout (toks φ).reverse 0 [] := by
      funext k
      cases k with
      | tokens => simpa [layout] using ht
      | out => exact ho
      | count => exact h0 _ (by decide) (by decide)
    subst S
    have init : Run prog 1 ⟨some .init, v, layout (toks φ).reverse 0 []⟩
        ⟨some .scan, v, layout (toks φ).reverse 0 suffixBits⟩ := by
      apply Run.single
      rw [prog, stepAux_pushList, List.reverse_reverse, TM2.stepAux]
      congr 1; funext k; cases k <;> simp [layout]
    obtain ⟨w, scan⟩ := scan_run (toks φ).reverse 0 suffixBits v
    rw [List.reverse_reverse, List.length_reverse, Nat.zero_add] at scan
    have last := header_run (toks φ).length (prefixBits ++ (toks φ).flatMap emit ++ suffixBits) w
    refine ⟨_, _, ((init.trans scan).trans last).le (by omega), ?_⟩
    simp [layout, output_bits, List.append_assoc]

/-- **SAT reduces to NON-TAUTOLOGY.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [LO8]; Cook (1971). -/
public theorem satDec_polyManyOneRed_nonTautology :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonTautologyDec := by
  refine ⟨TokThen.out postfixEmitter, TokThen.isPolyTime_out postfixEmitter Finset.univ.toList
    (Finset.nodup_toList _) (by simp) (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) ?_, ?_⟩
  · intro n
    change 2 * n + 3 + (2 * n + 3) ≤ _
    simp; omega
  · intro x
    unfold TokThen.out
    cases h : decodeCNF x with
    | none => exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none h
    | some φ =>
      obtain rfl := (decodeCNF_eq_some_iff x φ).mp h
      exact Bool.eq_iff_iff.mpr ((Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF φ).trans
        (output_correct φ).symm)

end

end MetaMathlibExt.Complexity.NPComplete.NonTautology
