/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.NaturalDeduction
public import CSLibExt.TheoryOfComputation.PresburgerLowerBoundDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace Cslib.Logic.PresburgerProofLengthWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinWanted

def encodeExtendedTerm {L : Language} (fc : ∀ n, L.Functions n → ℕ) {n : ℕ} :
    L.Term (ℕ ⊕ Fin n) → List Bool
  | .var (.inl x) => [false, false] ++ encNat x
  | .var (.inr i) => [false, true] ++ encNat (n - 1 - i.val)
  | .func (l := k) f ts =>
      [true] ++ encNat k ++ encNat (fc k f) ++
        (List.finRange k).flatMap (fun i => encodeExtendedTerm fc (ts i))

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

def encodeExtendedSentence {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (φ : L.Sentence) : List Bool :=
  encodeExtendedFormula fc rc (φ.relabel (Empty.elim : Empty → ℕ))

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

structure ProofLine (L : Language) where
  hypotheses : List (L.Formula ℕ)
  conclusion : L.Formula ℕ
  rule : ProofRule L

def ProofLine.sequent {L : Language} (l : ProofLine L) :
    List (L.Formula ℕ) × L.Formula ℕ :=
  (l.hypotheses, l.conclusion)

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

def ValidProof {L : Language} (AX : L.Theory) : List (ProofLine L) → Prop
  | [] => True
  | l :: p => l.rule.Valid AX (p.map ProofLine.sequent) l.hypotheses l.conclusion ∧
      ValidProof AX p

def IsProof {L : Language} (AX : L.Theory) (σ : L.Sentence)
    (p : List (ProofLine L)) : Prop :=
  ValidProof AX p ∧ p.head?.map ProofLine.sequent =
    some ([], σ.relabel (Empty.elim : Empty → ℕ))

def encodeFreeTerm {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (t : L.Term ℕ) : List Bool :=
  encodeExtendedTerm fc (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))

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

def encodeProofLine {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (l : ProofLine L) : List Bool :=
  encNat l.hypotheses.length ++
    l.hypotheses.flatMap (encodeExtendedFormula fc rc) ++
    encodeExtendedFormula fc rc l.conclusion ++ encodeProofRule fc rc l.rule

def proofLength {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (p : List (ProofLine L)) : ℕ :=
  (encNat p.length ++ p.flatMap (encodeProofLine fc rc)).length

def PolynomialTimeAxioms {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (AX : L.Theory) : Prop :=
  ∃ f : List Bool → Bool,
    (∀ w, f w = true ↔ ∃ σ ∈ AX, encodeExtendedSentence fc rc σ = w) ∧
      Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) f)

/-- **Proofs in Presburger arithmetic are doubly exponentially long.** Let `PATheory`,
`FRLang` and `sentenceLength` be as in the Fischer–Rabin lower bound. There is a real
constant `c > 0`, independent of the axiom system, such that every axiom system `AX`
in a language `L` containing `FRLang` by an injective language map has a threshold `n₀`
with the following property, provided its provable `FRLang` sentences are exactly
`PATheory` and its axiom codes are recognizable in polynomial time. For every `n > n₀`
there is a sentence `φ ∈ PATheory` of length exactly `n` such that every proof of its
translation from `AX` has more than `2 ^ (2 ^ (c * n))` symbols.

Here provability means existence of an `IsProof` certificate: a finite sequence of
annotated sequents implementing the classical first-order natural-deduction rules
with equality of `FOL.Derivable`. Closed axioms of `AX` are available under any open
context. Universal introduction requires its eigenvariable to be free neither in
the open context nor in the body before instantiation. The conclusion has empty
open context. Premise indices refer to the following suffix of the stored sequence,
so premises may be shared. Symbols mean bits of the fixed prefix encoding
`proofLength`, including contexts, conclusions, rule tags, parameters and indices.
Function and relation symbols have injective natural-number codes at
each arity; free variables are natural numbers and bound variables use innermost-first
de Bruijn indices. Polynomial-time axiom recognition uses Mathlib's finite TM2
machines on binary inputs and rejects every word that is not an axiom code.
Sentence length remains the prerequisite's fixed binary length. No comparison of
arbitrary encodings is asserted.

Source: M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger
arithmetic", MIT Project MAC Technical Memorandum 43, 1974, also in Complexity of
Computation, SIAM-AMS Proceedings 7:27–41, 1974, abstract and Section 1, Theorem 2;
transcription at
https://en.wikisource.org/wiki/Index:Super-exponential_Complexity_of_Presburger_Arithmetic_by_Fischer_and_Rabin_(1974)_-_MIT-LCS-TM-043.pdf -/
public theorem_wanted presburger_proof_length : ∃ c : ℝ, 0 < c ∧
    ∀ (L : Language) (ι : FRLang →ᴸ L)
      (fc : ∀ n, L.Functions n → ℕ) (rc : ∀ n, L.Relations n → ℕ),
      ι.Injective → (∀ n, Function.Injective (fc n)) →
      (∀ n, Function.Injective (rc n)) → ∀ AX : L.Theory,
      (∀ φ : FRLang.Sentence,
        (∃ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p) ↔ φ ∈ PATheory) →
      PolynomialTimeAxioms fc rc AX → ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ φ : FRLang.Sentence, sentenceLength φ = n ∧ φ ∈ PATheory ∧
          ∀ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p →
            (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (proofLength fc rc p : ℝ)

end Cslib.Logic.PresburgerProofLengthWanted
