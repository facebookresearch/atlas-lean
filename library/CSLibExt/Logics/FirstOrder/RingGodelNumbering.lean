/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FinitelyUndecidable
import all CSLibExt.Logics.FinitelyUndecidable
import Mathlib.Computability.Primrec.List

/-!
# Effective Gödel numbering of the language of rings

The language of rings `{+, ·, 0, 1}` with equality, its closed numerals `t 0 = 0`,
`t (n + 1) = t n + 1`, and an injective numbering of its terms and formulas (free variables
`v₀, v₁, …` indexed by `ℕ`). Terms get even codes and formulas odd codes; both reuse the
prefix-token numbering of `CSLibExt/Logics/FinitelyUndecidable.lean` (private declarations
of that module are used through `import all`). The sets of codes of terms, of formulas and of
sentences are decidable by multi-stack machines, decoders invert the codes on their ranges,
and the numeral codes, negation and substitution of a closed term for a variable are
computable on codes.

Sources: Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007,
Sections 5.3, 5.5 and 5.6; The Open Logic Project, *The Open Logic Text*, Chapter 34;
Jochen Koenigsmann, "Undecidability in Number Theory", Section 1.2.
-/

public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

/-- Function symbols of the language of rings: the constants `0` and `1` and the binary
operations `+` and `·`. -/
inductive RingFunctions : ℕ → Type
  /-- The constant `0`. -/
  | zero : RingFunctions 0
  /-- The constant `1`. -/
  | one : RingFunctions 0
  /-- Addition. -/
  | add : RingFunctions 2
  /-- Multiplication. -/
  | mul : RingFunctions 2

/-- The first-order language of rings `{+, ·, 0, 1}`: two constants, two binary function
symbols, and no relation symbols besides equality. Unlike Mathlib's
`FirstOrder.Language.ring`, it has no negation symbol. -/
@[expose] def RingLanguage : FirstOrder.Language where
  Functions := RingFunctions
  Relations := fun _ => Empty

private def ringFunctionIndex : ∀ {l : ℕ}, RingFunctions l → Fin 4
  | _, .zero => 0
  | _, .one => 1
  | _, .add => 2
  | _, .mul => 3

private def ringSymbolIndex : RingLanguage.Symbols → Fin 4 :=
  Sum.elim (fun f => ringFunctionIndex f.2) (fun r => Empty.elim r.2)

private def ringSymbolOfIndex : Fin 4 → RingLanguage.Symbols :=
  ![Sum.inl ⟨0, (RingFunctions.zero : RingLanguage.Functions 0)⟩,
    Sum.inl ⟨0, (RingFunctions.one : RingLanguage.Functions 0)⟩,
    Sum.inl ⟨2, (RingFunctions.add : RingLanguage.Functions 2)⟩,
    Sum.inl ⟨2, (RingFunctions.mul : RingLanguage.Functions 2)⟩]

private def ringSymbolEquiv : RingLanguage.Symbols ≃ Fin 4 where
  toFun := ringSymbolIndex
  invFun := ringSymbolOfIndex
  left_inv := by
    rintro (⟨l, f⟩ | ⟨l, r⟩)
    · change RingFunctions l at f
      cases f <;> rfl
    · change Empty at r
      exact r.elim
  right_inv := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | n + 4, h => exact absurd h (by omega)

/-- The numbering of the four symbols of the ring language: `0, 1, +, ·` get `0, 1, 2, 3`. -/
def ringAlphabet : FirstOrder.Language.Theory.FiniteAlphabet RingLanguage where
  size := 4
  index := ringSymbolEquiv

/-- The closed numeral terms of the ring language: `numeral 0 = 0` and
`numeral (n + 1) = numeral n + 1`. -/
@[expose] def numeral : ℕ → RingLanguage.Term Empty
  | 0 => Term.func (RingFunctions.zero : RingLanguage.Functions 0) Fin.elim0
  | n + 1 => Term.func (RingFunctions.add : RingLanguage.Functions 2)
      ![numeral n, Term.func (RingFunctions.one : RingLanguage.Functions 0) Fin.elim0]

end Cslib.Logic.FOL

namespace FirstOrder.Language.Theory.FiniteAlphabet

open Cslib.Decidability

universe u v

variable {L : Language.{u, v}}

/-- The code of a term with free variables among `v₀, v₁, …`: twice the number of its prefix
token list. Term codes are even. -/
def termCode (A : FiniteAlphabet L) (t : L.Term ℕ) : ℕ := 2 * A.codeOpenTerm t

/-- The code of a formula with free variables among `v₀, v₁, …`: twice the number of its prefix
token list, plus one. Formula codes are odd. -/
def formulaCode (A : FiniteAlphabet L) (φ : L.Formula ℕ) : ℕ := 2 * A.codeFormula φ + 1

/-- The code of a sentence: the formula code of the sentence read as a formula over `ℕ`. It differs
from `FiniteAlphabet.codeSentence`, so that sentence codes are the formula codes that the
substitution claim acts on. -/
def sentenceCode (A : FiniteAlphabet L) (φ : L.Sentence) : ℕ :=
  A.formulaCode (φ.relabel (Empty.elim : Empty → ℕ))

private theorem relabel_inl_relabel (t : L.Term ℕ) :
    (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).relabel (Sum.elim id Fin.elim0) = t := by
  rw [Term.relabel_relabel, Sum.elim_comp_inl, Term.relabel_id]

private theorem codeOpenTerm_injective (A : FiniteAlphabet L) :
    Function.Injective A.codeOpenTerm := by
  intro s t h
  have hf : A.codeFormula (s.equal s) = A.codeFormula (t.equal t) := by
    rw [← A.codeEqual_correct, ← A.codeEqual_correct, h]
  have he : (BoundedFormula.equal (s.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) (s.relabel Sum.inl) :
      L.BoundedFormula ℕ 0) = BoundedFormula.equal (t.relabel Sum.inl) (t.relabel Sum.inl) :=
    A.codeFormula_injective 0 hf
  have h1 := (BoundedFormula.equal.inj he).1
  rw [← relabel_inl_relabel s, ← relabel_inl_relabel t, h1]

/-- No two distinct terms or formulas have the same code: the coding of terms (even codes) and
formulas (odd codes) is injective on their disjoint union. -/
theorem code_injective (A : FiniteAlphabet L) :
    Function.Injective (Sum.elim A.termCode A.formulaCode) := by
  rintro (s | φ) (t | ψ) h
  · simp only [Sum.elim_inl, termCode] at h
    exact congrArg Sum.inl (A.codeOpenTerm_injective (by omega))
  · simp only [Sum.elim_inl, Sum.elim_inr, termCode, formulaCode] at h
    omega
  · simp only [Sum.elim_inl, Sum.elim_inr, termCode, formulaCode] at h
    omega
  · simp only [Sum.elim_inr, formulaCode] at h
    exact congrArg Sum.inr (A.codeFormula_injective 0 (by omega))

private theorem computablePred_of_bool {p : ℕ → Prop} (g : ℕ → Bool) (hg : Computable g)
    (h : ∀ n, p n ↔ g n = true) : ComputablePred p := by
  let b : ℕ → Prop := fun n => g n = true
  let _ : DecidablePred b := fun _ => inferInstanceAs (Decidable (_ = true))
  have hc : Computable (fun n => decide (b n)) :=
    hg.of_eq (fun n => by cases hb : g n <;> simp [b, hb])
  exact hc.computablePred.of_eq (fun n => (h n).symm)

private theorem primrec_half : Primrec (fun n : ℕ => n / 2) :=
  Primrec.nat_div.comp Primrec.id (Primrec.const 2)

private theorem primrec_parity (r : ℕ) : Primrec (fun n : ℕ => decide (n % 2 = r)) :=
  (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const r)).decide

/-- The set of term codes is computable. -/
theorem computablePred_range_termCode (A : FiniteAlphabet L) :
    ComputablePred (· ∈ Set.range A.termCode) := by
  refine computablePred_of_bool (fun n => decide (n % 2 = 0) && A.codeTermOK (n / 2))
    (Primrec.and.comp (primrec_parity 0) (A.primrec_codeTermOK.comp primrec_half)).to_comp ?_
  intro n
  rw [Bool.and_eq_true, decide_eq_true_eq, A.codeTermOK_correct, Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨by unfold termCode; omega, t, by unfold termCode; omega⟩
  · rintro ⟨h2, t, ht⟩
    exact ⟨t, by unfold termCode; omega⟩

/-- The set of formula codes is computable. -/
theorem computablePred_range_formulaCode (A : FiniteAlphabet L) :
    ComputablePred (· ∈ Set.range A.formulaCode) := by
  refine computablePred_of_bool (fun n => decide (n % 2 = 1) && A.checkFormulaCode 0 (n / 2))
    (Primrec.and.comp (primrec_parity 1)
      (A.primrec_checkFormulaCode.comp (Primrec.const 0) primrec_half)).to_comp ?_
  intro n
  rw [Bool.and_eq_true, decide_eq_true_eq, A.checkFormulaCode_correct, Set.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨by unfold formulaCode; omega, φ, by unfold formulaCode; omega⟩
  · rintro ⟨h2, φ, hφ⟩
    exact ⟨φ, by unfold formulaCode; omega⟩

/-- The code of a sentence is twice its fixed sentence code, plus one. -/
theorem sentenceCode_eq (A : FiniteAlphabet L) (φ : L.Sentence) :
    A.sentenceCode φ = 2 * A.codeSentence φ + 1 := by
  rw [sentenceCode, formulaCode, A.codeFormula_relabel_empty]

/-- The set of sentence codes is computable. -/
theorem computablePred_range_sentenceCode (A : FiniteAlphabet L) :
    ComputablePred (· ∈ Set.range A.sentenceCode) := by
  obtain ⟨_, hc⟩ := A.computablePred_range_codeSentence
  refine computablePred_of_bool
    (fun n => decide (n % 2 = 1) && decide (n / 2 ∈ Set.range A.codeSentence))
    (Primrec.and.to_comp.comp (primrec_parity 1).to_comp (hc.comp primrec_half.to_comp)) ?_
  intro n
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    rw [sentenceCode_eq]
    exact ⟨by omega, φ, by omega⟩
  · rintro ⟨h2, φ, hφ⟩
    exact ⟨φ, by rw [sentenceCode_eq]; omega⟩

@[instance_reducible] private def openFormulaEncoding (A : FiniteAlphabet L) :
    Encodable (L.Formula ℕ) :=
  letI := formulaEncoding A ℕ
  Encodable.ofLeftInjection (fun φ => (⟨0, φ⟩ : Σ n, L.BoundedFormula ℕ n))
    (fun s => match s with | ⟨0, φ⟩ => some φ | ⟨_ + 1, _⟩ => none) (fun _ => rfl)

private theorem encode_openFormulaEncoding (A : FiniteAlphabet L) (φ : L.Formula ℕ) :
    @Encodable.encode _ (openFormulaEncoding A) φ = A.codeFormula φ :=
  (A.codeFormula_eq_encode φ).symm

/-- Decode a formula code: the formula with code `n`, or `none` when `n` is not a formula
code. -/
def decodeFormula (A : FiniteAlphabet L) (n : ℕ) : Option (L.Formula ℕ) :=
  if n % 2 = 1 then @Encodable.decode₂ _ (openFormulaEncoding A) (n / 2) else none

/-- The formula decoder returns `φ` exactly on the code of `φ`. -/
theorem decodeFormula_eq_some_iff (A : FiniteAlphabet L) {n : ℕ} {φ : L.Formula ℕ} :
    A.decodeFormula n = some φ ↔ A.formulaCode φ = n := by
  unfold decodeFormula formulaCode
  split_ifs with h
  · rw [@Encodable.decode₂_eq_some (L.Formula ℕ) (openFormulaEncoding A) (n / 2) φ,
      encode_openFormulaEncoding]
    constructor <;> intro h' <;> omega
  · exact ⟨(fun h' => by cases h'), fun h' => (h (by omega)).elim⟩

private def equalLeft : L.Formula ℕ → Option (L.Term ℕ)
  | .equal s _ => some (s.relabel (Sum.elim id Fin.elim0))
  | _ => none

/-- Decode a term code: the term with code `n`, or `none` when `n` is not a term code. -/
def decodeTerm (A : FiniteAlphabet L) (n : ℕ) : Option (L.Term ℕ) :=
  if n % 2 = 0 ∧ A.codeTermOK (n / 2) = true then
    (A.decodeFormula (2 * codeEqual (n / 2) (n / 2) + 1)).bind equalLeft
  else none

private theorem decodeTerm_termCode (A : FiniteAlphabet L) (t : L.Term ℕ) :
    A.decodeTerm (A.termCode t) = some t := by
  have hok : A.codeTermOK (A.codeOpenTerm t) = true := (A.codeTermOK_correct _).mpr ⟨t, rfl⟩
  have hd : 2 * A.codeOpenTerm t / 2 = A.codeOpenTerm t := by omega
  have hdec : A.decodeFormula (2 * codeEqual (A.codeOpenTerm t) (A.codeOpenTerm t) + 1) =
      some (t.equal t) := by
    rw [decodeFormula_eq_some_iff, formulaCode, A.codeEqual_correct]
  unfold decodeTerm termCode
  rw [hd, ite_eq_left (show 2 * A.codeOpenTerm t % 2 = 0 ∧ A.codeTermOK (A.codeOpenTerm t) = true
    from ⟨by omega, hok⟩), hdec]
  exact congrArg some (relabel_inl_relabel t)

/-- The term decoder returns `t` exactly on the code of `t`. -/
theorem decodeTerm_eq_some_iff (A : FiniteAlphabet L) {n : ℕ} {t : L.Term ℕ} :
    A.decodeTerm n = some t ↔ A.termCode t = n := by
  constructor
  · intro h
    by_cases hg : n % 2 = 0 ∧ A.codeTermOK (n / 2) = true
    · obtain ⟨s, hs⟩ := (A.codeTermOK_correct _).mp hg.2
      have hn : n = A.termCode s := by unfold termCode; omega
      rw [hn, A.decodeTerm_termCode] at h
      rw [hn, ← Option.some.inj h]
    · unfold decodeTerm at h
      rw [ite_eq_right hg] at h
      exact nomatch h
  · rintro rfl
    exact A.decodeTerm_termCode t

/-- Decode a sentence code: the sentence with code `n`, or `none` when `n` is not a sentence
code. -/
def decodeSentenceCode (A : FiniteAlphabet L) (n : ℕ) : Option L.Sentence :=
  if n % 2 = 1 then A.decodeSentence (n / 2) else none

/-- The sentence decoder returns `φ` exactly on the code of `φ`. -/
theorem decodeSentenceCode_eq_some_iff (A : FiniteAlphabet L) {n : ℕ} {φ : L.Sentence} :
    A.decodeSentenceCode n = some φ ↔ A.sentenceCode φ = n := by
  rw [sentenceCode_eq]
  unfold decodeSentenceCode
  split_ifs with h
  · rw [A.decodeSentence_eq_some_iff]
    constructor <;> intro h' <;> omega
  · exact ⟨(fun h' => by cases h'), fun h' => (h (by omega)).elim⟩

/-- Negation on codes: from a formula code, the code of the implication from that formula to
falsity. -/
def negCode (n : ℕ) : ℕ := 2 * codeImp (n / 2) codeBottom + 1

/-- Negation on codes sends the code of `φ` to the code of `¬φ`. -/
theorem negCode_formulaCode (A : FiniteAlphabet L) (φ : L.Formula ℕ) :
    negCode (A.formulaCode φ) = A.formulaCode φ.not := by
  have hd : (2 * A.codeFormula φ + 1) / 2 = A.codeFormula φ := by omega
  rw [negCode, formulaCode, hd, A.codeBottom_correct, A.codeImp_correct]
  rfl

/-- Negation on codes is computable. -/
theorem computable_negCode : Computable negCode :=
  ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_codeImp.comp primrec_half (Primrec.const codeBottom)))
      (Primrec.const 1)).to_comp).of_eq fun _ => rfl

private def substTermToken (s : List ℕ × ℕ) (n : ℕ) : List ℕ :=
  if n = 4 * s.2 then s.1 else [n]

private theorem primrec_substTermToken : Primrec₂ substTermToken :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp Primrec.fst) (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂

private def substScopedTermCode (s : List ℕ × ℕ) (n : ℕ) : ℕ :=
  2 * Nat.pair n.div2.unpair.1
    (Encodable.encode ((numericTokens n.div2.unpair.2).flatMap (substTermToken s)))

private theorem primrec_substScopedTermCode : Primrec₂ substScopedTermCode := by
  let P := (List ℕ × ℕ) × ℕ
  have unpack : Primrec (fun q : P => q.2.div2.unpair) :=
    Primrec.unpair.comp (Primrec.nat_div2.comp Primrec.snd)
  have tokens : Primrec (fun q : P => numericTokens q.2.div2.unpair.2) :=
    primrec_numericTokens.comp (Primrec.snd.comp unpack)
  have out : Primrec (fun q : P => (numericTokens q.2.div2.unpair.2).flatMap
      (substTermToken q.1)) :=
    Primrec.list_flatMap tokens
      (primrec_substTermToken.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.fst.comp unpack) (Primrec.encode.comp out))).to₂

private def substFormulaToken (s : List ℕ × ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then substScopedTermCode s n else n

private theorem primrec_substFormulaToken : Primrec₂ substFormulaToken :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    (primrec_substScopedTermCode.comp Primrec.fst Primrec.snd) Primrec.snd).to₂

/-- Substitution on codes. For a formula code `a`, the code `b` of a variable and a term code
`c`, it rewrites every occurrence of that variable inside the term tokens of `a` into the
tokens of `c`. -/
def substCode (a b c : ℕ) : ℕ :=
  2 * Encodable.encode ((numericTokens (a / 2)).map
    (substFormulaToken (numericTokens (c / 2), ((numericTokens (b / 2)).head?.getD 0) / 4))) + 1

/-- Substitution on codes is computable. -/
theorem computable_substCode :
    Computable (fun p : ℕ × ℕ × ℕ => substCode p.1 p.2.1 p.2.2) := by
  let P := ℕ × ℕ × ℕ
  have ta : Primrec (fun p : P => numericTokens (p.1 / 2)) :=
    primrec_numericTokens.comp (primrec_half.comp Primrec.fst)
  have tc : Primrec (fun p : P => numericTokens (p.2.2 / 2)) :=
    primrec_numericTokens.comp (primrec_half.comp (Primrec.snd.comp Primrec.snd))
  have tb : Primrec (fun p : P => ((numericTokens (p.2.1 / 2)).head?.getD 0) / 4) :=
    Primrec.nat_div.comp (Primrec.option_getD.comp (Primrec.list_head?.comp
      (primrec_numericTokens.comp (primrec_half.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.const 0)) (Primrec.const 4)
  have out := Primrec.list_map ta
    (primrec_substFormulaToken.comp ((Primrec.pair tc tb).comp Primrec.fst) Primrec.snd).to₂
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.encode.comp out)) (Primrec.const 1)).to_comp).of_eq fun _ => rfl

private theorem substTermTokens_correct (A : FiniteAlphabet L) (U : L.Term ℕ) (x : ℕ) {k : ℕ}
    (s : L.Term (ℕ ⊕ Fin k)) :
    (A.numericTermTokens s).flatMap
      (substTermToken (A.numericTermTokens (U.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)), x)) =
      A.numericTermTokens (s.subst (Sum.elim
        (Term.relabel Sum.inl ∘ Function.update Term.var x U) (Term.var ∘ Sum.inr))) := by
  apply A.numericTermTokens_subst
  · rintro (y | i)
    · change substTermToken _ (2 * (2 * y)) =
        A.numericTermTokens ((Function.update Term.var x U y).relabel Sum.inl)
      by_cases hy : y = x
      · rw [hy, Function.update_self, substTermToken, ite_eq_left (by omega)]
        exact A.numericTermTokens_relabel_inl U 0 k
      · rw [Function.update_of_ne hy, substTermToken, ite_eq_right (by omega)]
        rfl
    · change substTermToken _ (2 * (2 * i.val + 1)) = [2 * (2 * i.val + 1)]
      rw [substTermToken, ite_eq_right (by omega)]
  · intro n g
    rw [substTermToken, ite_eq_right (by omega)]

private theorem substFormulaToken_scoped (A : FiniteAlphabet L) (U : L.Term ℕ) (x : ℕ)
    {k : ℕ} (s : L.Term (ℕ ⊕ Fin k)) :
    substFormulaToken (A.numericTermTokens (U.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)), x)
        (A.scopedTermToken s) =
      A.scopedTermToken (s.subst (Sum.elim
        (Term.relabel Sum.inl ∘ Function.update Term.var x U) (Term.var ∘ Sum.inr))) := by
  have hd (n : ℕ) : (2 * n).div2 = n := by
    rw [Nat.div2_val]
    exact Nat.mul_div_cancel_left n (by decide)
  rw [substFormulaToken, ite_eq_left (by unfold scopedTermToken; omega)]
  simp only [substScopedTermCode, scopedTermToken, hd, Nat.unpair_pair, numericTokens,
    Encodable.encodek, Option.getD_some, A.substTermTokens_correct U x s]

private theorem substFormulaToken_of_odd (s : List ℕ × ℕ) {m : ℕ} (h : m % 2 = 1) :
    substFormulaToken s m = m := by
  rw [substFormulaToken, ite_eq_right (by omega)]

private theorem tokens_falsum (A : FiniteAlphabet L) {α : Type*} [Encodable α] {k : ℕ} :
    A.boundedFormulaTokens (BoundedFormula.falsum : L.BoundedFormula α k) =
      [4 * (k + 2) + 3] := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons, List.map_nil,
    A.encode_numeralLetter]

private theorem tokens_equal (A : FiniteAlphabet L) {α : Type*} [Encodable α] {k : ℕ}
    (s t : L.Term (α ⊕ Fin k)) :
    A.boundedFormulaTokens (BoundedFormula.equal s t) =
      [A.scopedTermToken s, A.scopedTermToken t] := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons, List.map_nil,
    A.encode_scopedTermLetter]

private theorem tokens_rel (A : FiniteAlphabet L) {α : Type*} [Encodable α] {k l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)) :
    A.boundedFormulaTokens (BoundedFormula.rel R ts) =
      (4 * (A.index (.inr ⟨l, R⟩)).val + 1) :: (4 * k + 3) ::
        (List.finRange l).map (fun i => A.scopedTermToken (ts i)) := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons,
    List.map_map, Function.comp_def, A.encode_relationLetter,
    A.encode_numeralLetter, A.encode_scopedTermLetter, List.cons_append, List.nil_append]

private theorem tokens_imp (A : FiniteAlphabet L) {α : Type*} [Encodable α] {k : ℕ}
    (φ ψ : L.BoundedFormula α k) :
    A.boundedFormulaTokens (φ.imp ψ) =
      (4 * 0 + 3) :: (A.boundedFormulaTokens φ ++ A.boundedFormulaTokens ψ) := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  rw [← A.encode_numeralLetter (α := α) 0]
  simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons, List.map_append,
    List.cons_append]

private theorem tokens_all (A : FiniteAlphabet L) {α : Type*} [Encodable α] {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) :
    A.boundedFormulaTokens φ.all = (4 * 1 + 3) :: A.boundedFormulaTokens φ := by
  let _ := functionEncoding A
  let _ := relationEncoding A
  rw [← A.encode_numeralLetter (α := α) 1]
  simp only [boundedFormulaTokens, BoundedFormula.listEncode, List.map_cons]

private theorem substFormulaTokens_correct (A : FiniteAlphabet L) (U : L.Term ℕ) (x : ℕ)
    {k : ℕ} (φ : L.BoundedFormula ℕ k) :
    (A.boundedFormulaTokens φ).map
        (substFormulaToken (A.numericTermTokens (U.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)), x)) =
      A.boundedFormulaTokens (φ.subst (Function.update Term.var x U)) := by
  induction φ with
  | @falsum k =>
    change _ = A.boundedFormulaTokens (BoundedFormula.falsum : L.BoundedFormula ℕ k)
    rw [tokens_falsum, List.map_cons, List.map_nil,
      substFormulaToken_of_odd (m := 4 * (k + 2) + 3) _ (by omega)]
  | @equal k s t =>
    change _ = A.boundedFormulaTokens (BoundedFormula.equal _ _)
    rw [tokens_equal, tokens_equal, List.map_cons, List.map_cons, List.map_nil,
      A.substFormulaToken_scoped U x s, A.substFormulaToken_scoped U x t]
  | @rel k l R ts =>
    change _ = A.boundedFormulaTokens (BoundedFormula.rel R fun i => (ts i).subst _)
    rw [tokens_rel, tokens_rel, List.map_cons, List.map_cons,
      substFormulaToken_of_odd (m := 4 * (A.index (.inr ⟨l, R⟩)).val + 1) _ (by omega),
      substFormulaToken_of_odd (m := 4 * k + 3) _ (by omega), List.map_map]
    simp only [Function.comp_def, A.substFormulaToken_scoped U x]
  | imp φ ψ hφ hψ =>
    change _ = A.boundedFormulaTokens ((φ.subst _).imp (ψ.subst _))
    rw [tokens_imp, tokens_imp, List.map_cons, List.map_append, hφ, hψ,
      substFormulaToken_of_odd (m := 4 * 0 + 3) _ (by omega)]
  | all φ hφ =>
    change _ = A.boundedFormulaTokens (φ.subst _).all
    rw [tokens_all, tokens_all, List.map_cons, hφ,
      substFormulaToken_of_odd (m := 4 * 1 + 3) _ (by omega)]

/-- Substitution on codes sends the code of `φ`, the code of the variable `x` and the code of a
closed term `u` to the code of `φ` with `u` substituted for `x`. -/
theorem substCode_formulaCode (A : FiniteAlphabet L) (φ : L.Formula ℕ) (x : ℕ)
    (u : L.Term Empty) :
    substCode (A.formulaCode φ) (A.termCode (Term.var x)) (A.termCode (u.relabel Empty.elim)) =
      A.formulaCode (φ.subst (Function.update Term.var x (u.relabel Empty.elim))) := by
  have h1 : (2 * A.codeFormula φ + 1) / 2 = A.codeFormula φ := by omega
  have h2 (m : ℕ) : 2 * m / 2 = m := by omega
  have hx : (numericTokens (A.codeOpenTerm (Term.var x))).head?.getD 0 / 4 = x := by
    rw [A.codeOpenTerm_var, numericTokens, Encodable.encodek]
    simp
  unfold substCode formulaCode termCode
  rw [h1, h2, h2, hx, numericTokens_codeFormula]
  simp only [codeOpenTerm, numericTokens, Encodable.encodek, Option.getD_some]
  rw [A.substFormulaTokens_correct, codeFormula]

end FirstOrder.Language.Theory.FiniteAlphabet

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory.FiniteAlphabet Cslib.Decidability

private def numeralTokens (n : ℕ) : List ℕ := List.replicate n 5 ++ 1 :: List.replicate n 3

private theorem numeralTokens_succ (n : ℕ) :
    numeralTokens (n + 1) = 5 :: (numeralTokens n ++ [3]) := by
  unfold numeralTokens
  rw [List.replicate_succ,
    show List.replicate (n + 1) 3 = List.replicate n 3 ++ [3] from List.replicate_succ']
  simp

private theorem numeral_tokens (g : Empty → ℕ ⊕ Fin 0) (n : ℕ) :
    ringAlphabet.numericTermTokens ((numeral n).relabel g) = numeralTokens n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (ringAlphabet.numericTermTokens_func _ _).trans ?_
    change 5 :: (ringAlphabet.numericTermTokens ((numeral n).relabel g) ++ ([3] ++ [])) = _
    rw [ih, numeralTokens_succ, List.append_nil]

/-- **Effective Gödel numbering of the language of rings.** The coding of the terms (even codes)
and formulas (odd codes) of the ring language `{+, ·, 0, 1}`, with free variables indexed by
`ℕ`, is injective; the sets of codes of terms, of formulas and of sentences are decidable by
multi-stack machines; decoders return the term, formula or sentence of a code and `none` off
the codes; the numeral code map `n ↦ ⌜t n⌝` is computable; and there are computable maps on
codes for negation and for substitution of a closed term for a variable. -/
theorem effective_godelNumbering_ringLanguage :
    Function.Injective (Sum.elim ringAlphabet.termCode ringAlphabet.formulaCode) ∧
    TM2Decidable (· ∈ Set.range ringAlphabet.termCode) ∧
    TM2Decidable (· ∈ Set.range ringAlphabet.formulaCode) ∧
    TM2Decidable (· ∈ Set.range ringAlphabet.sentenceCode) ∧
    (∀ (n : ℕ) (t : RingLanguage.Term ℕ),
      ringAlphabet.decodeTerm n = some t ↔ ringAlphabet.termCode t = n) ∧
    (∀ (n : ℕ) (φ : RingLanguage.Formula ℕ),
      ringAlphabet.decodeFormula n = some φ ↔ ringAlphabet.formulaCode φ = n) ∧
    (∀ (n : ℕ) (φ : RingLanguage.Sentence),
      ringAlphabet.decodeSentenceCode n = some φ ↔ ringAlphabet.sentenceCode φ = n) ∧
    Computable (fun n => ringAlphabet.termCode ((numeral n).relabel Empty.elim)) ∧
    Computable negCode ∧
    (∀ φ : RingLanguage.Formula ℕ,
      negCode (ringAlphabet.formulaCode φ) = ringAlphabet.formulaCode φ.not) ∧
    Computable (fun p : ℕ × ℕ × ℕ => substCode p.1 p.2.1 p.2.2) ∧
    (∀ (φ : RingLanguage.Formula ℕ) (x : ℕ) (u : RingLanguage.Term Empty),
      substCode (ringAlphabet.formulaCode φ) (ringAlphabet.termCode (Term.var x))
          (ringAlphabet.termCode (u.relabel Empty.elim)) =
        ringAlphabet.formulaCode
          (φ.subst (Function.update Term.var x (u.relabel Empty.elim)))) := by
  have hnum : Computable (fun n => ringAlphabet.termCode ((numeral n).relabel Empty.elim)) := by
    have hl : Primrec (fun n : ℕ => (List.range n).map (fun _ => 5) ++
        1 :: (List.range n).map (fun _ => 3)) :=
      Primrec.list_append.comp
        (Primrec.list_map Primrec.list_range (Primrec.const 5).to₂)
        (Primrec.list_cons.comp (Primrec.const 1)
          (Primrec.list_map Primrec.list_range (Primrec.const 3).to₂))
    refine (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.encode.comp hl)).to_comp.of_eq ?_
    intro n
    unfold termCode codeOpenTerm
    rw [Term.relabel_relabel, numeral_tokens, numeralTokens]
    simp only [List.map_const', List.length_range]
  exact ⟨ringAlphabet.code_injective,
    tm2Decidable_iff_computablePred.mpr ringAlphabet.computablePred_range_termCode,
    tm2Decidable_iff_computablePred.mpr ringAlphabet.computablePred_range_formulaCode,
    tm2Decidable_iff_computablePred.mpr ringAlphabet.computablePred_range_sentenceCode,
    fun _ _ => ringAlphabet.decodeTerm_eq_some_iff,
    fun _ _ => ringAlphabet.decodeFormula_eq_some_iff,
    fun _ _ => ringAlphabet.decodeSentenceCode_eq_some_iff,
    hnum, computable_negCode, ringAlphabet.negCode_formulaCode, computable_substCode,
    ringAlphabet.substCode_formulaCode⟩

end Cslib.Logic.FOL
