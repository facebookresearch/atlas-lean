/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.NaturalDeduction
public import CSLibExt.TheoryOfComputation.PresburgerLowerBoundDefs
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Binary codes of first-order proofs

The definitions in which lower bounds on the length of proofs in extensions of Presburger
arithmetic are stated.

* `encodeExtendedTerm`, `encodeExtendedFormula` and `encodeExtendedSentence` are binary codes of the
  terms, formulas and sentences of a first-order language `L` whose function and relation symbols
  have natural-number codes `fc` and `rc` at each arity. With injective symbol codes at each arity,
  they are prefix codes on the expressions with a given number of bound variables.
* A proof (`IsProof`) is a finite list of annotated sequents (`ProofLine`), each of which follows
  from later members of the list by a rule of classical natural deduction with equality
  (`ProofRule`, `ProofRule.Valid`); the first member is the sequent that is proved.
* `proofLength` is the number of bits of a binary code of such a list.
* `PolynomialTimeAxioms` says that a multi-stack Turing machine recognizes the codes of the axioms
  in polynomial time.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLengthWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinWanted

/-- The code of a term with free variables in `ℕ` and `n` bound variables: `00` and `encNat x` for
the free variable `x`, `01` and `encNat` of the index counted from the innermost one for a bound
variable, and `1`, `encNat k`, `encNat (fc k f)` and the codes of the arguments for the application
of a function symbol `f` of arity `k`. -/
def encodeExtendedTerm {L : Language} (fc : ∀ n, L.Functions n → ℕ) {n : ℕ} :
    L.Term (ℕ ⊕ Fin n) → List Bool
  | .var (.inl x) => [false, false] ++ encNat x
  | .var (.inr i) => [false, true] ++ encNat (n - 1 - i.val)
  | .func (l := k) f ts =>
      [true] ++ encNat k ++ encNat (fc k f) ++
        (List.finRange k).flatMap (fun i => encodeExtendedTerm fc (ts i))

/-- The code of a formula with free variables in `ℕ` and `n` bound variables: a tag (`00` for
falsity, `01` for an equation, `100` for an atomic formula, `101` for an implication, `11` for a
universal quantifier) followed by the codes of the parts, where an atomic formula also records the
arity `k` and the code `rc k r` of its relation symbol `r`. -/
def encodeExtendedFormula {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) :
    {n : ℕ} → L.BoundedFormula ℕ n → List Bool
  | _, .falsum => [false, false]
  | _, .equal s t =>
      [false, true] ++ encodeExtendedTerm fc s ++ encodeExtendedTerm fc t
  | _, .rel (l := k) r ts =>
      [true, false, false] ++ encNat k ++ encNat (rc k r) ++
        (List.finRange k).flatMap (fun i => encodeExtendedTerm fc (ts i))
  | _, .imp φ ψ =>
      [true, false, true] ++ encodeExtendedFormula fc rc φ ++ encodeExtendedFormula fc rc ψ
  | _, .all φ => [true, true] ++ encodeExtendedFormula fc rc φ

/-- The code of a sentence is its code as a formula with free variables in `ℕ`. -/
def encodeExtendedSentence {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (φ : L.Sentence) : List Bool :=
  encodeExtendedFormula fc rc (φ.relabel (Empty.elim : Empty → ℕ))

/-- The rules of classical natural deduction with equality, with their parameters. The numbers `i`
and `j` point to an open hypothesis (in `hypothesis`) or to premises, and `x` is the variable that
`allIntro` generalizes. -/
inductive ProofRule (L : Language) where
  | hypothesis (i : ℕ)
  | theory (σ : L.Sentence)
  | impIntro (φ ψ : L.Formula ℕ) (i : ℕ)
  | impElim (φ : L.Formula ℕ) (i j : ℕ)
  | reductio (i : ℕ)
  | allIntro (φ : L.BoundedFormula ℕ 1) (x i : ℕ)
  | allElim (φ : L.BoundedFormula ℕ 1) (t : L.Term ℕ) (i : ℕ)
  | reflexivity (t : L.Term ℕ)
  | substitution (φ : L.BoundedFormula ℕ 1) (s t : L.Term ℕ) (i j : ℕ)

/-- A line of a proof: a list of open hypotheses, a conclusion and the rule that yields them. -/
structure ProofLine (L : Language) where
  hypotheses : List (L.Formula ℕ)
  conclusion : L.Formula ℕ
  rule : ProofRule L

/-- The sequent of a line of a proof: its hypotheses and its conclusion. -/
def ProofLine.sequent {L : Language} (l : ProofLine L) :
    List (L.Formula ℕ) × L.Formula ℕ :=
  (l.hypotheses, l.conclusion)

/-- `ρ.Valid AX previous Γ χ` says that the rule `ρ` yields the conclusion `χ` under the open
hypotheses `Γ`, with its premises at the given places of the list `previous` and with axioms in
`AX`. -/
def ProofRule.Valid {L : Language} (AX : L.Theory)
    (previous : List (List (L.Formula ℕ) × L.Formula ℕ))
    (Γ : List (L.Formula ℕ)) (χ : L.Formula ℕ) : ProofRule L → Prop
  | .hypothesis i => Γ[i]? = some χ
  | .theory σ => σ ∈ AX ∧ χ = σ.relabel (Empty.elim : Empty → ℕ)
  | .impIntro φ ψ i => χ = φ.imp ψ ∧ previous[i]? = some (φ :: Γ, ψ)
  | .impElim φ i j => previous[i]? = some (Γ, φ.imp χ) ∧ previous[j]? = some (Γ, φ)
  | .reductio i => previous[i]? = some (χ.not :: Γ, ⊥)
  | .allIntro φ x i => χ = φ.all ∧ (∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) ∧
      x ∉ φ.freeVarFinset ∧ previous[i]? = some (Γ, FOL.instantiate (Term.var x) φ)
  | .allElim φ t i => χ = FOL.instantiate t φ ∧ previous[i]? = some (Γ, φ.all)
  | .reflexivity t => χ = t.equal t
  | .substitution φ s t i j => χ = FOL.instantiate t φ ∧
      previous[i]? = some (Γ, s.equal t) ∧ previous[j]? = some (Γ, FOL.instantiate s φ)

/-- Every line of the list follows by its rule from the lines after it, with axioms in `AX`. -/
def ValidProof {L : Language} (AX : L.Theory) : List (ProofLine L) → Prop
  | [] => True
  | l :: p => l.rule.Valid AX (p.map ProofLine.sequent) l.hypotheses l.conclusion ∧
      ValidProof AX p

/-- The list `p` is a proof of the sentence `σ` from the axioms `AX`: all its lines are valid, and
the first one concludes `σ` from no open hypothesis. -/
def IsProof {L : Language} (AX : L.Theory) (σ : L.Sentence)
    (p : List (ProofLine L)) : Prop :=
  ValidProof AX p ∧ p.head?.map ProofLine.sequent =
    some ([], σ.relabel (Empty.elim : Empty → ℕ))

/-- The code of a term with free variables in `ℕ` and no bound variable. -/
def encodeFreeTerm {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (t : L.Term ℕ) : List Bool :=
  encodeExtendedTerm fc (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))

/-- The code of a rule: a number for its kind, followed by the codes of its parameters. -/
def encodeProofRule {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) : ProofRule L → List Bool
  | .hypothesis i => encNat 0 ++ encNat i
  | .theory σ => encNat 1 ++ encodeExtendedSentence fc rc σ
  | .impIntro φ ψ i => encNat 2 ++
      encodeExtendedFormula fc rc φ ++ encodeExtendedFormula fc rc ψ ++ encNat i
  | .impElim φ i j => encNat 3 ++ encodeExtendedFormula fc rc φ ++ encNat i ++ encNat j
  | .reductio i => encNat 4 ++ encNat i
  | .allIntro φ x i => encNat 5 ++ encodeExtendedFormula fc rc φ ++ encNat x ++ encNat i
  | .allElim φ t i =>
      encNat 6 ++ encodeExtendedFormula fc rc φ ++ encodeFreeTerm fc t ++ encNat i
  | .reflexivity t => encNat 7 ++ encodeFreeTerm fc t
  | .substitution φ s t i j => encNat 8 ++ encodeExtendedFormula fc rc φ ++
      encodeFreeTerm fc s ++ encodeFreeTerm fc t ++ encNat i ++ encNat j

/-- The code of a line: the number of its hypotheses, followed by the codes of the hypotheses, the
conclusion and the rule. -/
def encodeProofLine {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (l : ProofLine L) : List Bool :=
  encNat l.hypotheses.length ++
    l.hypotheses.flatMap (encodeExtendedFormula fc rc) ++
    encodeExtendedFormula fc rc l.conclusion ++ encodeProofRule fc rc l.rule

/-- The number of bits of the code of a list of lines, which consists of the number of lines and
their codes. -/
def proofLength {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (p : List (ProofLine L)) : ℕ :=
  (encNat p.length ++ p.flatMap (encodeProofLine fc rc)).length

/-- The codes of the axioms `AX` are recognized in polynomial time: some multi-stack Turing machine
computes, in time polynomial in the length of a word, whether the word is the code of a member of
`AX`. -/
def PolynomialTimeAxioms {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (AX : L.Theory) : Prop :=
  ∃ f : List Bool → Bool,
    (∀ w, f w = true ↔ ∃ σ ∈ AX, encodeExtendedSentence fc rc σ = w) ∧
      Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) f)

end Cslib.Logic.PresburgerProofLengthWanted
