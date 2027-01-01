/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.Tokens

/-!
# A checker for proofs

`accepts f z o a c w` tests whether the list `c` of lines, whose formulas and terms are lists of
symbols, is a proof in the language of codes of the sentence of `FRLang` with the binary code `w`.
Here `f` recognizes the codes of the axioms, and `z`, `o` and `a` are the codes of `0`, `1` and `+`.
The codes of `0` and `1` must be distinct: otherwise the checker reads `1` as `0`, and rejects the
proof of `1 = 1` by reflexivity. Under this condition the following holds.

* Soundness (`exists_isProof_of_accepts`): a word for which some list is accepted is the code of a
  sentence that has a proof.
* Completeness (`accepts_of_isProof`): for every proof `p` of a sentence, the list `p.map toLine` is
  accepted for the code of the sentence.

An accepted list need not be of the form `p.map toLine`, because the checker ignores the parameters
that a rule does not use.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLength.Internal

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinWanted Cslib.Logic.PresburgerProofLengthWanted

/- A sequent whose formulas are lists of symbols. -/
abbrev RawSeq := List (List Tok) × List Tok

/- Lean does not find this instance, because it is larger than `synthInstance.maxSize` allows. -/
instance instDecidableEqRawSeq : DecidableEq RawSeq := instDecidableEqProd

/- A line of a proof whose formulas and terms are lists of symbols: the sequent, the number of the
rule with its three numerical parameters, and its three parameters that are formulas or terms. -/
abbrev RawLine := RawSeq × (ℕ × ℕ × ℕ × ℕ) × (List Tok × List Tok × List Tok)

/- The entry of the list `l` at the place `i` is `a`. -/
def isAt {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (a : α) : Bool :=
  decide ((l.drop i).take 1 = [a])

private theorem isAt_iff {α : Type*} [DecidableEq α] {l : List α} {i : ℕ} {a : α} :
    isAt l i a = true ↔ l[i]? = some a := by
  rw [isAt, decide_eq_true_eq]
  by_cases h : i < l.length
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h, List.take_succ_cons,
      List.take_zero, Option.some_inj]
    exact ⟨fun h => (List.cons.inj h).1, fun h => by rw [h]⟩
  · rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]
    simp

/- The premises and side conditions of the rule number `r`, numbered as in `encodeProofRule`, with
parameters `i`, `j`, `x`, `φ`, `s` and `t` for the conclusion `χ` under the hypotheses `Γ`. -/
def okRule (f : List Bool → Bool) (prev : List RawSeq) (Γ : List (List Tok)) (χ : List Tok)
    (r i j x : ℕ) (φ s t : List Tok) : Bool :=
  if r = 0 then isAt Γ i χ
  else if r = 1 then f (χ.flatMap bits)
  else if r = 2 then wfF 0 φ && wfF 0 s && decide (χ = (7, 0, 0, 0) :: (φ ++ s)) &&
    isAt prev i (φ :: Γ, s)
  else if r = 3 then wfF 0 φ && isAt prev i (Γ, (7, 0, 0, 0) :: (φ ++ χ)) && isAt prev j (Γ, φ)
  else if r = 4 then
    isAt prev i (((7, 0, 0, 0) :: (χ ++ [(4, 0, 0, 0)])) :: Γ, [((4, 0, 0, 0) : Tok)])
  else if r = 5 then wfF 1 φ && decide (χ = (8, 0, 0, 0) :: φ) && Γ.all (fresh x) && fresh x φ &&
    isAt prev i (Γ, φ.flatMap (inst [((1, x, 0, 0) : Tok)]))
  else if r = 6 then wfF 1 φ && wfT 0 t && decide (χ = φ.flatMap (inst t)) &&
    isAt prev i (Γ, (8, 0, 0, 0) :: φ)
  else if r = 7 then wfT 0 t && decide (χ = (5, 0, 0, 0) :: (t ++ t))
  else wfF 1 φ && wfT 0 s && wfT 0 t && decide (χ = φ.flatMap (inst t)) &&
    isAt prev i (Γ, (5, 0, 0, 0) :: (s ++ t)) && isAt prev j (Γ, φ.flatMap (inst s))

/- The line `l` follows from the sequents in `prev`. -/
def ok (f : List Bool → Bool) (prev : List RawSeq) (l : RawLine) : Bool :=
  l.1.1.all (wfF 0) && wfF 0 l.1.2 &&
    okRule f prev l.1.1 l.1.2 l.2.1.1 l.2.1.2.1 l.2.1.2.2.1 l.2.1.2.2.2 l.2.2.1 l.2.2.2.1 l.2.2.2.2

/- Every line of the list follows from the lines after it. -/
def valid (f : List Bool → Bool) : List RawLine → Bool
  | [] => true
  | l :: ls => ok f (ls.map Prod.fst) l && valid f ls

/- The test whether the lines `c` form a proof of the sentence of `FRLang` with the code `w`, where
the codes `z` and `o` of `0` and `1` are distinct and `a` is the code of `+`. -/
def accepts (f : List Bool → Bool) (z o a : ℕ) (c : List RawLine) (w : List Bool) : Bool :=
  valid f c && !c.isEmpty && ((c.map Prod.fst).headD ([], [])).1.isEmpty &&
    ((c.map Prod.fst).headD ([], [])).2.all (frTok z o a) &&
      decide (((c.map Prod.fst).headD ([], [])).2.flatMap (frBits z) = w)

/-! ### Formulas and terms as parameters -/

/- The symbols of a sequent. -/
def seqTok (s : List (RawLang.Formula ℕ) × RawLang.Formula ℕ) : RawSeq := (s.1.map tokF, tokF s.2)

private theorem seqTok_injective : Function.Injective seqTok := by
  rintro ⟨Γ, χ⟩ ⟨Γ', χ'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (List.map_injective_iff.2 tokF_injective h1) (tokF_injective h2)

/- The symbols of a term without bound variables. -/
def tokT₀ (t : RawLang.Term ℕ) : List Tok := tokT (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))

private theorem wfT_zero_iff {u : List Tok} : wfT 0 u = true ↔ ∃ t, tokT₀ t = u := by
  rw [wfT_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.relabel (Sum.elim id Fin.elim0), ?_⟩
    rw [tokT₀, Term.relabel_relabel]
    have : (Sum.inl : ℕ → ℕ ⊕ Fin 0) ∘ Sum.elim id Fin.elim0 = id := by
      funext x
      rcases x with x | i
      · rfl
      · exact i.elim0
    rw [this, Term.relabel_id]
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩

private theorem all_wfF {Γ : List (List Tok)} :
    Γ.all (wfF 0) = true ↔ ∃ Γ' : List (RawLang.Formula ℕ), Γ'.map tokF = Γ := by
  rw [List.all_eq_true]
  constructor
  · intro h
    induction Γ with
    | nil => exact ⟨[], rfl⟩
    | cons u Γ ih =>
      obtain ⟨φ, hφ⟩ := wfF_iff.1 (h u (by simp))
      obtain ⟨Γ', hΓ⟩ := ih fun v hv => h v (by simp [hv])
      exact ⟨φ :: Γ', by rw [List.map_cons, hΓ, hφ]⟩
  · rintro ⟨Γ', rfl⟩ u hu
    obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hu
    exact wfF_iff.2 ⟨φ, rfl⟩

/-! ### Accepted lists are proofs -/

variable {f : List Bool → Bool} {AX : RawLang.Theory}
  {prev : List (List (RawLang.Formula ℕ) × RawLang.Formula ℕ)}
  {Γ : List (RawLang.Formula ℕ)} {χ : RawLang.Formula ℕ}

private theorem isAt_seqTok {i : ℕ} {s : List (RawLang.Formula ℕ) × RawLang.Formula ℕ} :
    isAt (prev.map seqTok) i (seqTok s) = true ↔ prev[i]? = some s := by
  rw [isAt_iff, List.getElem?_map]
  constructor
  · intro h
    obtain ⟨s', h1, h2⟩ := Option.map_eq_some_iff.1 h
    rw [h1, seqTok_injective h2]
  · intro h
    rw [h]
    rfl

private theorem fresh_all {x : ℕ} : (Γ.map tokF).all (fresh x) = true ↔
    ∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset := by
  rw [List.all_eq_true]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, fresh_tokF]

private theorem instantiate_var (x : ℕ) (φ : RawLang.BoundedFormula ℕ 1) :
    (tokF φ).flatMap (inst [((1, x, 0, 0) : Tok)]) = tokF (FOL.instantiate (Term.var x) φ) :=
  (tokF_instantiate (Term.var x) φ).symm

private theorem instantiate_eq (t : RawLang.Term ℕ) (φ : RawLang.BoundedFormula ℕ 1) :
    (tokF φ).flatMap (inst (tokT₀ t)) = tokF (FOL.instantiate t φ) :=
  (tokF_instantiate t φ).symm

/- The function `f` recognizes the codes of the axioms `AX`. -/
def Recognizes (f : List Bool → Bool) (AX : RawLang.Theory) : Prop :=
  ∀ w, f w = true ↔ ∃ σ ∈ AX, encodeExtendedSentence (L := RawLang) rawCode rawCode σ = w

private theorem recognizes_iff (hf : Recognizes f AX) : f ((tokF χ).flatMap bits) = true ↔
    ∃ σ ∈ AX, χ = σ.relabel (Empty.elim : Empty → ℕ) := by
  rw [hf, flatMap_bits_tokF]
  constructor
  · rintro ⟨σ, h1, h2⟩
    exact ⟨σ, h1, (encodeExtendedFormula_injective h2).symm⟩
  · rintro ⟨σ, h1, rfl⟩
    exact ⟨σ, h1, rfl⟩

private theorem exists_rule (hf : Recognizes f AX) {r i j x : ℕ} {φ s t : List Tok}
    (h : okRule f (prev.map seqTok) (Γ.map tokF) (tokF χ) r i j x φ s t = true) :
    ∃ ρ : ProofRule RawLang, ρ.Valid AX prev Γ χ := by
  unfold okRule at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7
  · refine ⟨.hypothesis i, ?_⟩
    rw [isAt_iff, List.getElem?_map] at h
    obtain ⟨χ', h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact h1.trans (congrArg some (tokF_injective h2))
  · obtain ⟨σ, hσ⟩ := (recognizes_iff hf).1 h
    exact ⟨.theory σ, hσ⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨φ, rfl⟩ := wfF_iff.1 h3
    obtain ⟨ψ, rfl⟩ := wfF_iff.1 h4
    exact ⟨.impIntro φ ψ i, tokF_injective h5, isAt_seqTok.1 h6⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h3, h4⟩, h5⟩ := h
    obtain ⟨φ, rfl⟩ := wfF_iff.1 h3
    exact ⟨.impElim φ i j, isAt_seqTok.1 h4, isAt_seqTok.1 h5⟩
  · exact ⟨.reductio i, isAt_seqTok.1 h⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h
    obtain ⟨φ, rfl⟩ := wfF_iff.1 h3
    rw [instantiate_var] at h7
    exact ⟨.allIntro φ x i, tokF_injective h4, fresh_all.1 h5, (fresh_tokF x φ).1 h6,
      isAt_seqTok.1 h7⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨φ, rfl⟩ := wfF_iff.1 h3
    obtain ⟨t, rfl⟩ := wfT_zero_iff.1 h4
    rw [instantiate_eq] at h5
    exact ⟨.allElim φ t i, tokF_injective h5, isAt_seqTok.1 h6⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h3, h4⟩ := h
    obtain ⟨t, rfl⟩ := wfT_zero_iff.1 h3
    exact ⟨.reflexivity t, tokF_injective h4⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨φ, rfl⟩ := wfF_iff.1 h3
    obtain ⟨s, rfl⟩ := wfT_zero_iff.1 h4
    obtain ⟨t, rfl⟩ := wfT_zero_iff.1 h5
    rw [instantiate_eq] at h6 h8
    exact ⟨.substitution φ s t i j, tokF_injective h6, isAt_seqTok.1 h7, isAt_seqTok.1 h8⟩

private theorem exists_validProof (hf : Recognizes f AX) {c : List RawLine} (h : valid f c = true) :
    ∃ p : List (ProofLine RawLang), ValidProof AX p ∧
      c.map Prod.fst = (p.map ProofLine.sequent).map seqTok := by
  induction c with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons l c ih =>
    simp only [valid, ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨p, h5, h6⟩ := ih h4
    obtain ⟨Γ, h7⟩ := all_wfF.1 h1
    obtain ⟨χ, h8⟩ := wfF_iff.1 h2
    rw [h6, ← h7, ← h8] at h3
    obtain ⟨ρ, hρ⟩ := exists_rule hf h3
    refine ⟨⟨Γ, χ, ρ⟩ :: p, ⟨hρ, h5⟩, ?_⟩
    rw [List.map_cons, h6, List.map_cons, List.map_cons]
    refine congrArg (· :: _) ?_
    rw [seqTok, ProofLine.sequent, h7, h8]

variable {κ : FRLang →ᴸ RawLang}

private theorem img_eq (φ : FRLang.Sentence) :
    img κ φ = (κ.onSentence φ).relabel (Empty.elim : Empty → ℕ) :=
  (FOL.formula_relabel_eq_rename _ _).symm

/- Soundness: if `0` and `1` have distinct codes, then every word for which some list is accepted is
the code of a sentence of `FRLang` whose image has a proof from `AX`. -/
theorem exists_isProof_of_accepts (hf : Recognizes f AX) (h : oCode κ ≠ zCode κ) {c : List RawLine}
    {w : List Bool} (hc : accepts f (zCode κ) (oCode κ) (aCode κ) c w = true) :
    ∃ φ : FRLang.Sentence, encodeSentence φ = w ∧ ∃ p, IsProof AX (κ.onSentence φ) p := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true]
    at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  obtain ⟨p, h6, h7⟩ := exists_validProof hf h1
  rw [h7] at h3 h4 h5
  cases p with
  | nil =>
    rw [List.map_eq_nil_iff.1 h7] at h2
    simp at h2
  | cons l p =>
    simp only [List.map_cons, List.headD_cons, seqTok, ProofLine.sequent, List.map_eq_nil_iff]
      at h3 h4 h5
    obtain ⟨φ, hφ⟩ := exists_img (κ := κ) l.conclusion h4
    refine ⟨φ, ?_, l :: p, h6, ?_⟩
    · rw [← h5, hφ, (tokF_img h φ).2]
      rfl
    · rw [List.head?_cons, Option.map_some, ProofLine.sequent, h3, hφ, img_eq]

/-! ### Proofs are accepted -/

/- The number of a rule and its numerical parameters. -/
def ruleNums : ProofRule RawLang → ℕ × ℕ × ℕ × ℕ
  | .hypothesis i => (0, i, 0, 0)
  | .theory _ => (1, 0, 0, 0)
  | .impIntro _ _ i => (2, i, 0, 0)
  | .impElim _ i j => (3, i, j, 0)
  | .reductio i => (4, i, 0, 0)
  | .allIntro _ x i => (5, i, 0, x)
  | .allElim _ _ i => (6, i, 0, 0)
  | .reflexivity _ => (7, 0, 0, 0)
  | .substitution _ _ _ i j => (8, i, j, 0)

/- The parameters of a rule that are formulas or terms. -/
def ruleToks : ProofRule RawLang → List Tok × List Tok × List Tok
  | .hypothesis _ => ([], [], [])
  | .theory _ => ([], [], [])
  | .impIntro φ ψ _ => (tokF φ, tokF ψ, [])
  | .impElim φ _ _ => (tokF φ, [], [])
  | .reductio _ => ([], [], [])
  | .allIntro φ _ _ => (tokF φ, [], [])
  | .allElim φ t _ => (tokF φ, [], tokT₀ t)
  | .reflexivity t => ([], [], tokT₀ t)
  | .substitution φ s t _ _ => (tokF φ, tokT₀ s, tokT₀ t)

/- A line of a proof as the checker reads it. -/
def toLine (l : ProofLine RawLang) : RawLine := (seqTok l.sequent, ruleNums l.rule, ruleToks l.rule)

private theorem okRule_of_valid (hf : Recognizes f AX) {ρ : ProofRule RawLang}
    (h : ρ.Valid AX prev Γ χ) : okRule f (prev.map seqTok) (Γ.map tokF) (tokF χ) (ruleNums ρ).1
      (ruleNums ρ).2.1 (ruleNums ρ).2.2.1 (ruleNums ρ).2.2.2 (ruleToks ρ).1 (ruleToks ρ).2.1
      (ruleToks ρ).2.2 = true := by
  cases ρ with
  | hypothesis i =>
    change isAt _ i _ = true
    rw [isAt_iff, List.getElem?_map, show Γ[i]? = some χ from h]
    rfl
  | theory σ => exact (recognizes_iff hf).2 ⟨σ, h⟩
  | impIntro φ ψ i =>
    obtain ⟨rfl, h⟩ := h
    simp only [okRule, ruleNums, ruleToks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Bool.and_eq_true]
    exact ⟨⟨⟨wfF_iff.2 ⟨φ, rfl⟩, wfF_iff.2 ⟨ψ, rfl⟩⟩, decide_eq_true rfl⟩, isAt_seqTok.2 h⟩
  | impElim φ i j =>
    simp only [okRule, ruleNums, ruleToks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true]
    exact ⟨⟨wfF_iff.2 ⟨φ, rfl⟩, isAt_seqTok.2 h.1⟩, isAt_seqTok.2 h.2⟩
  | reductio i => exact isAt_seqTok.2 (show prev[i]? = some _ from h)
  | allIntro φ x i =>
    obtain ⟨rfl, h1, h2, h3⟩ := h
    simp only [okRule, ruleNums, ruleToks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true, instantiate_var]
    exact ⟨⟨⟨⟨wfF_iff.2 ⟨φ, rfl⟩, decide_eq_true rfl⟩, fresh_all.2 h1⟩, (fresh_tokF x φ).2 h2⟩,
      isAt_seqTok.2 h3⟩
  | allElim φ t i =>
    obtain ⟨rfl, h⟩ := h
    simp only [okRule, ruleNums, ruleToks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, instantiate_eq]
    exact ⟨⟨⟨wfF_iff.2 ⟨φ, rfl⟩, wfT_zero_iff.2 ⟨t, rfl⟩⟩, trivial⟩, isAt_seqTok.2 h⟩
  | reflexivity t =>
    obtain rfl : χ = t.equal t := h
    simp only [okRule, ruleNums, ruleToks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true]
    exact ⟨wfT_zero_iff.2 ⟨t, rfl⟩, decide_eq_true rfl⟩
  | substitution φ s t i j =>
    obtain ⟨rfl, h1, h2⟩ := h
    simp only [okRule, ruleNums, ruleToks, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, instantiate_eq]
    exact ⟨⟨⟨⟨⟨wfF_iff.2 ⟨φ, rfl⟩, wfT_zero_iff.2 ⟨s, rfl⟩⟩, wfT_zero_iff.2 ⟨t, rfl⟩⟩, trivial⟩,
      isAt_seqTok.2 h1⟩, isAt_seqTok.2 h2⟩

private theorem valid_toLine (hf : Recognizes f AX) {p : List (ProofLine RawLang)}
    (h : ValidProof AX p) : valid f (p.map toLine) = true := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have h1 : (p.map toLine).map Prod.fst = (p.map ProofLine.sequent).map seqTok := by
      simp only [List.map_map]
      rfl
    simp only [List.map_cons, valid, ok, Bool.and_eq_true, h1]
    exact ⟨⟨⟨all_wfF.2 ⟨_, rfl⟩, wfF_iff.2 ⟨_, rfl⟩⟩, okRule_of_valid hf h.1⟩, ih h.2⟩

/- Completeness: if `0` and `1` have distinct codes, then the lines that `toLine` gives for a proof
of the image of a sentence of `FRLang` are accepted for the code of the sentence. -/
theorem accepts_of_isProof (hf : Recognizes f AX) (h : oCode κ ≠ zCode κ) {φ : FRLang.Sentence}
    {p : List (ProofLine RawLang)} (hp : IsProof AX (κ.onSentence φ) p) :
    accepts f (zCode κ) (oCode κ) (aCode κ) (p.map toLine) (encodeSentence φ) = true := by
  obtain ⟨h1, h2⟩ := hp
  cases p with
  | nil => simp at h2
  | cons l p =>
    rw [List.head?_cons, Option.map_some, Option.some_inj, ProofLine.sequent, Prod.mk.injEq,
      ← img_eq] at h2
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true,
      List.map_cons, List.headD_cons]
    refine ⟨⟨⟨⟨valid_toLine hf h1, by simp⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [toLine, seqTok, ProofLine.sequent, h2.1]
    · simp only [toLine, seqTok, ProofLine.sequent, h2.2]
      exact (tokF_img h φ).1
    · simp only [toLine, seqTok, ProofLine.sequent, h2.2]
      exact (tokF_img h φ).2

end Cslib.Logic.PresburgerProofLength.Internal
