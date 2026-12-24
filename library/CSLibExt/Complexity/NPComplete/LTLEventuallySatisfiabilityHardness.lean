/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# From SAT to the propositional fragment of LTL(F)

Write each clause as the negation of the conjunction of its negated literals. A tautology
starts each conjunction, including the outer one, so the empty formula and empty clauses need
no special cases. Only the initial letter of a word matters.

The reduction uses the SAT tokenizer and `Karp.TokThen` as in `Karp.ThreeSatComplete`.
Appending three high bits to each variable name lets the emitter copy its bits as it goes:
no name counter or binary arithmetic is needed. Each SAT token contributes a fixed block.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

open Cslib.LTL Cslib.Logic.LegacyPL Cslib.CookLevin
open Cslib.Complexity SatVerifier Karp PolynomialEncoding.PolyRaw
open BitstringEncoding Computability

-- The three high bits make the token at least 3, even for the empty name.
private def atomIndex (n : ℕ) := decodeNat (encodeNat n ++ [true, true, true]) - 3

private theorem atom_code (n : ℕ) :
    encodeNat (atomIndex n + 3) = encodeNat n ++ [true, true, true] := by
  have h := (encodeNat_decodeNat_eq_iff (encodeNat n ++ [true, true, true])).mpr
    (Or.inr (by rw [List.getLast?_append]; rfl))
  unfold atomIndex
  generalize decodeNat _ = k at h ⊢
  have hk : 3 ≤ k := by
    have hl := congrArg List.length h
    rw [BinaryNatEncoding.length_encodeNat, List.length_append] at hl
    have hsize : 2 < k.size := by simp [hl]
    exact (show 3 ≤ 2 ^ 2 by decide).trans (Nat.lt_size.mp hsize)
  rwa [Nat.sub_add_cancel hk]

private theorem atomIndex_injective : Function.Injective atomIndex := by
  intro n m h
  apply encodeNat_inj.mp
  apply List.append_cancel_right (bs := [true, true, true])
  rw [← atom_code, ← atom_code, h]

private def truth : List ℕ := [3, 3, 1, 0, 1]

private def conjunction {α : Type} (f : α → List ℕ) (xs : List α) :=
  truth ++ xs.flatMap fun x => f x ++ [0]

private def negLit (l : ℕ × Bool) := (atomIndex l.1 + 3) :: (if l.2 then [1] else [])

private def clauseCode (c : CNFClause) := conjunction negLit c ++ [1]

-- The last, redundant conjunct lets every clause end start the next conjunction uniformly.
private def formulaCode (φ : CNF) := conjunction clauseCode φ ++ truth ++ [0]

open Classical in
private noncomputable def assignment (w : Cslib.ωSequence (Set ℕ)) (n : ℕ) : Bool :=
  decide (atomIndex n ∈ w 0)

-- Reading the block pushes a single formula regardless of the surrounding tokens and stack.
private def Represents (xs : List ℕ) (P : (ℕ → Bool) → Prop) : Prop :=
  ∃ f : Formula ℕ, (∀ r s, parse (xs ++ r) s = parse r (f :: s)) ∧
    ∀ w : Cslib.ωSequence (Set ℕ), Word.Satisfies (fun s a => a ∈ s) w f ↔ P (assignment w)

private theorem represents_truth : Represents truth (fun _ => True) := by
  refine ⟨.not (.and (.atom 0) (.not (.atom 0))), fun _ _ => rfl, fun w => ?_⟩
  simp [Word.Satisfies.not_iff, Word.Satisfies.and_iff]

private theorem Represents.and {xs ys : List ℕ} {P Q : (ℕ → Bool) → Prop}
    (hx : Represents xs P) (hy : Represents ys Q) :
    Represents (xs ++ ys ++ [0]) (fun a => P a ∧ Q a) := by
  obtain ⟨f, hf, pf⟩ := hx
  obtain ⟨g, hg, pg⟩ := hy
  refine ⟨.and f g, fun r s => ?_, fun w => ?_⟩
  · rw [List.append_assoc, List.append_assoc, hf, hg]; rfl
  · rw [Word.Satisfies.and_iff, pf, pg]

private theorem represents_conjunction {α : Type} (f : α → List ℕ) (P : α → (ℕ → Bool) → Prop)
    (h : ∀ x, Represents (f x) (P x)) (xs : List α) :
    Represents (conjunction f xs) (fun v => ∀ x ∈ xs, P x v) := by
  induction xs using List.reverseRecOn with
  | nil => simpa [conjunction] using represents_truth
  | append_singleton xs x ih =>
    simpa only [conjunction, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
      List.forall_mem_append, List.mem_singleton, forall_eq] using ih.and (h x)

private theorem represents_negLit (l : ℕ × Bool) :
    Represents (negLit l) (fun v => ¬ CNFLiteral.Satisfies v l) := by
  classical
  rcases l with ⟨n, _ | _⟩
  · refine ⟨.atom (atomIndex n), fun _ _ => rfl, fun w => ?_⟩
    simp [Word.Satisfies.atom_iff, assignment]
  · refine ⟨.not (.atom (atomIndex n)), fun _ _ => rfl, fun w => ?_⟩
    simp [Word.Satisfies.not_iff, Word.Satisfies.atom_iff, assignment]

private theorem represents_clause (c : CNFClause) :
    Represents (clauseCode c) (fun v => CNFClause.Satisfies v c) := by
  obtain ⟨f, hf, pf⟩ := represents_conjunction negLit
    (fun l v => ¬ CNFLiteral.Satisfies v l) represents_negLit c
  refine ⟨.not f, fun r s => ?_, fun w => ?_⟩
  · rw [clauseCode, List.append_assoc, hf]; rfl
  · rw [Word.Satisfies.not_iff, pf]
    simp only [CNFClause.Satisfies, ← not_and, ← not_exists, not_not]

private theorem formulaCode_correct (φ : CNF) :
    ltlEventuallySatisfiabilityDec (bitEncode (formulaCode φ)) = true ↔ CNFSat φ := by
  classical
  have h := represents_conjunction clauseCode (fun c v => CNFClause.Satisfies v c)
    represents_clause φ
  obtain ⟨f, hf, pf⟩ := h.and represents_truth
  have hp : parse (formulaCode φ) [] = some f := by
    simpa only [formulaCode, List.append_nil, parse] using hf [] []
  rw [cnfSat_iff_exists_satisfies]
  simp only [ltlEventuallySatisfiabilityDec, bitDecode_bitEncode, decide_eq_true_eq, WellFormed,
    LTLEventuallySatisfiabilityFeasible, hp, Option.isSome_some, true_and, Option.some.injEq]
  constructor
  · rintro ⟨_, rfl, w, hw⟩
    exact ⟨assignment w, ((pf w).mp hw).1⟩
  · rintro ⟨v, hv⟩
    let w : Cslib.ωSequence (Set ℕ) := ⟨fun _ => atomIndex '' {n | v n = true}⟩
    have he : assignment w = v := by
      funext n
      apply Bool.eq_iff_iff.mpr
      rw [assignment, decide_eq_true_eq]
      exact atomIndex_injective.mem_set_image
    exact ⟨f, rfl, w, (pf w).mpr ⟨by rw [he]; exact hv, trivial⟩⟩

/-! ### Output blocks for the SAT tokenizer -/

private def block : SatVerifier.Sym → List Bool
  | .bit b => [true, b]
  | .lit b => delimit [true, true, true] ++ bitEncode (if b then [1, 0] else [0] : List ℕ)
  | _ => bitEncode ([1, 0] ++ truth)

private theorem literal_block (l : ℕ × Bool) :
    (litToks l).flatMap block = bitEncode (negLit l ++ [0]) := by
  rcases l with ⟨n, b⟩
  rw [litToks, List.flatMap_append, List.flatMap_map, List.flatMap_singleton, negLit,
    List.cons_append, encode_cons, encode_nat, atom_code, Emit3.delimit_eq, List.flatMap_append]
  cases b <;> simp only [block, List.append_assoc] <;> rfl

private theorem clause_block (c : CNFClause) :
    bitEncode truth ++ (clauseToks c).flatMap block = bitEncode (clauseCode c ++ [0]) ++
      bitEncode truth := by
  simp only [clauseToks, List.flatMap_append, List.flatMap_assoc, List.flatMap_singleton,
    literal_block, block, clauseCode, conjunction, encode_append, encode_flatMap, List.append_assoc]
  rfl

private theorem formula_blocks (φ : CNF) :
    bitEncode (truth ++ truth) ++ (toks φ).flatMap block ++ bitEncode ([0] : List ℕ) =
      bitEncode (formulaCode φ) := by
  have h : bitEncode truth ++ (toks φ).flatMap block =
      bitEncode (φ.flatMap fun c => clauseCode c ++ [0]) ++ bitEncode truth := by
    induction φ with
    | nil => simp [toks, encode_nil]
    | cons c φ ih =>
      change bitEncode truth ++ (clauseToks c ++ toks φ).flatMap block = _
      rw [List.flatMap_append, ← List.append_assoc, clause_block, List.append_assoc, ih,
        List.flatMap_cons, encode_append (clauseCode c ++ [0]), List.append_assoc]
  simp only [formulaCode, conjunction, encode_append, List.append_assoc]
  rw [← List.append_assoc (bitEncode truth) ((toks φ).flatMap block), h, List.append_assoc]

/-! ### A linear-time emitter on the reversed token stack -/

open Turing TM2Program Function

-- Stack false holds SAT tokens; stack true holds the output bits.
private abbrev Alphabet : Bool → Type
  | false => SatVerifier.Sym
  | true => Bool

private instance instFintypeAlphabet (k : Bool) : Fintype (Alphabet k) := by
  cases k <;> infer_instance

private abbrev Stmt := TM2.Stmt Alphabet (Option Bool) Bool

private def takeToken (s : SatVerifier.Sym) : Stmt :=
  .pop false (fun _ _ => false) (emitR true (block s) (some true))

private def testToken (s : SatVerifier.Sym) (next : Stmt) : Stmt :=
  .peek false (fun _ t => decide (t = some s)) (.branch id (takeToken s) next)

-- Write the final conjunction first. After the last token, prepend the initial
-- tautologies for the formula and for the first clause.
private def program : Option Bool → Stmt
  | none => .halt
  | some false => emitR true (bitEncode ([0] : List ℕ)) (some true)
  | some true => .peek false (fun _ t => t.isNone) <| .branch id
      (emitR true (bitEncode (truth ++ truth)) none) <|
      testToken (.bit false) <| testToken (.bit true) <|
      testToken (.lit false) <| testToken (.lit true) (takeToken .cl)

private theorem step_token (s : SatVerifier.Sym) (ts : List SatVerifier.Sym) (v : Bool)
    (S : ∀ k, List (Alphabet k)) (ht : S false = s :: ts) :
    Run program 1 ⟨some (some true), v, S⟩
      ⟨some (some true), false, update (update S false ts) true (block s ++ S true)⟩ := by
  apply Run.single
  have pick : TM2.stepAux (program (some true)) v S = TM2.stepAux (takeToken s) true S := by
    cases s with
    | bit b | lit b | val b => cases b <;> simp [program, testToken, TM2.stepAux, ht] <;> rfl
    | _ => simp [program, testToken, TM2.stepAux, ht]; rfl
  rw [pick, takeToken, TM2.stepAux, ht, emitR, emit, stepAux_pushList]
  simp [TM2.stepAux]

private theorem run_tokens (ts : List SatVerifier.Sym) (v : Bool) (S : ∀ k, List (Alphabet k))
    (ht : S false = ts) :
    ∃ T, Run program (ts.length + 1) ⟨some (some true), v, S⟩ ⟨some none, true, T⟩ ∧
      T true = bitEncode (truth ++ truth) ++ ts.reverse.flatMap block ++ S true := by
  induction ts generalizing v S with
  | nil =>
    refine ⟨update S true (bitEncode (truth ++ truth) ++ S true), Run.single ?_, by simp⟩
    simp [program, TM2.stepAux, ht, emitR, emit, stepAux_pushList]
  | cons s ts ih =>
    have hs := step_token s ts v S ht
    obtain ⟨T, hr, he⟩ := ih false (update (update S false ts) true (block s ++ S true)) (by simp)
    refine ⟨T, (hs.trans hr).of_eq (by simp; omega), ?_⟩
    simp [he, List.reverse_cons, List.append_assoc]

private abbrev emitter : Emitter where
  K := Bool
  Γ := Alphabet
  L := Option Bool
  prog := program
  start := some false
  done := none
  start_ne_done := by decide
  prog_done := rfl
  cT := false
  cO := true
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g φ := bitEncode (formulaCode φ)
  noOut := []
  B n := n + 2
  B_mono := fun _ _ h => Nat.add_le_add_right h 2
  run φ v S ht ho _ := by
    have h₀ := emitR_run (M := program) (self := some false) (next := some true)
      (k := true) (ys := bitEncode ([0] : List ℕ)) rfl v S
    obtain ⟨T, hr, he⟩ := run_tokens (toks φ).reverse v
      (update S true (bitEncode ([0] : List ℕ) ++ S true)) (by simpa using ht)
    refine ⟨true, T, (h₀.trans hr).le (by simp; omega), ?_⟩
    simpa only [update_self, ho, List.append_nil, List.reverse_reverse, formula_blocks,
      Equiv.refl_symm, Equiv.coe_refl, List.map_id_fun, id_eq] using he

private theorem poly_output : IsPolyTime (TokThen.out emitter) := by
  exact TokThen.isPolyTime_out emitter [false, true] (by decide) (by intro k; cases k <;> decide)
    (3 * Polynomial.X + 5) (fun n => by simp; omega)

/-- **SAT reduces to LTL(F) SATISFIABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Sistla and Clarke (1985), Theorem 3.5 (ii). -/
public theorem satDec_polyManyOneRed_ltlEventuallySatisfiability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec ltlEventuallySatisfiabilityDec := by
  refine ⟨TokThen.out emitter, poly_output, fun x => ?_⟩
  unfold TokThen.out
  cases hd : decodeCNF x with
  | none =>
    rw [DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hd]
    have h : ¬ WellFormed [] := by unfold WellFormed; decide
    change false = ltlEventuallySatisfiabilityDec (bitEncode ([] : List ℕ))
    simp [ltlEventuallySatisfiabilityDec, bitDecode_bitEncode, h]
  | some φ =>
    rw [decodeCNF_eq_some_iff] at hd
    subst x
    exact Bool.eq_iff_iff.mpr ((DenseSAT.ToBinary.satDec_encodeCNF φ).trans
      (formulaCode_correct φ).symm)

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability
