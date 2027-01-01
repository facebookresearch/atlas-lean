/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerCertificate
public import CSLibExt.TheoryOfComputation.PresburgerProofLength
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Tests for the lower bounds on proofs and certificates in Presburger arithmetic

* The codes of `0 = 0` and of `∀ x, x = x`, and proofs of these sentences in one and in two lines;
  the length of the first proof is computed.
* A variable that is free in a hypothesis cannot be generalized, and the empty list proves nothing.
* A single axiom is recognized in polynomial time.
* The proofs and the certificates of some true sentences are longer than any given bound.
-/

@[expose] public section

namespace PresburgerProofLengthTest

open FirstOrder FirstOrder.Language Cslib.Logic
open Cslib.Logic.FischerRabinWanted Cslib.Logic.PresburgerProofLengthWanted
open MetaMathlibExt.ComplexityTheory

/-- Codes of the function symbols: `0` and `+` have the code `0`, and `1` has the code `1`. -/
def funcCode : ∀ n, FRLang.Functions n → ℕ
  | _, FRFunc.zero => 0
  | _, FRFunc.one => 1
  | _, FRFunc.add => 0

/-- Codes of the relation symbols, of which there are none. -/
def relCode : ∀ n, FRLang.Relations n → ℕ := fun _ r => nomatch r

/-- The term `0`. -/
def zero {α : Type} : FRLang.Term α := .func FRFunc.zero Fin.elim0

@[simp] theorem relabel_zero {α β : Type} (g : α → β) : zero.relabel g = zero :=
  congrArg (Term.func (L := FRLang) FRFunc.zero) (Subsingleton.elim _ _)

/-- The formula `0 = 0`. -/
def zeroEqZero {α : Type} : FRLang.Formula α := zero.equal zero

/-- The formula `x = x` about a bound variable `x`. -/
def selfEq {α : Type} : FRLang.BoundedFormula α 1 := .equal (.var (.inr 0)) (.var (.inr 0))

theorem relabel_zeroEqZero : Formula.relabel (Empty.elim : Empty → ℕ) zeroEqZero = zeroEqZero := by
  simp [FOL.formula_relabel_eq_rename, zeroEqZero, Term.equal, Term.bdEqual, FOL.renameTerm]

theorem relabel_all_selfEq : Formula.relabel (Empty.elim : Empty → ℕ) (.all selfEq) =
    (.all selfEq : FRLang.Formula ℕ) := by
  rw [FOL.formula_relabel_eq_rename]
  rfl

example : encodeExtendedSentence funcCode relCode zeroEqZero =
    [false, true, true, true, false, false, true, false, false,
      true, true, false, false, true, false, false] := by
  rw [encodeExtendedSentence, relabel_zeroEqZero]
  simp [zeroEqZero, zero, Term.equal, Term.bdEqual, Term.relabel, encodeExtendedFormula,
    encodeExtendedTerm, encNat, funcCode]

example : encodeExtendedSentence funcCode relCode (.all selfEq) =
    [true, true, false, true, false, true, true, false, false, false, true, true, false, false] := by
  rw [encodeExtendedSentence, relabel_all_selfEq]
  simp [selfEq, encodeExtendedFormula, encodeExtendedTerm, encNat]

/-- A proof of `0 = 0` in one line. -/
def proofZero : List (ProofLine FRLang) := [⟨[], zeroEqZero, .reflexivity zero⟩]

example : IsProof ∅ zeroEqZero proofZero :=
  ⟨⟨rfl, trivial⟩, by rw [relabel_zeroEqZero]; rfl⟩

example : proofLength funcCode relCode proofZero = 36 := by
  simp [proofLength, proofZero, encodeProofLine, encodeProofRule, encodeFreeTerm, zeroEqZero, zero,
    Term.equal, Term.bdEqual, Term.relabel, encodeExtendedFormula, encodeExtendedTerm, encNat,
    funcCode, Nat.toDigits_eq_ite]

/-- A proof of `∀ x, x = x` in two lines. -/
def proofAll : List (ProofLine FRLang) :=
  [⟨[], .all selfEq, .allIntro selfEq 0 0⟩,
    ⟨[], (Term.var 0).equal (.var 0), .reflexivity (.var 0)⟩]

example : IsProof ∅ (.all selfEq) proofAll := by
  refine ⟨⟨⟨rfl, by simp, by simp [selfEq, BoundedFormula.freeVarFinset], ?_⟩, rfl, trivial⟩, ?_⟩
  · simp [ProofLine.sequent, selfEq, Term.equal, Term.bdEqual, Term.relabel]
  · rw [relabel_all_selfEq]
    rfl

/-- The variable `0` is free in the hypothesis that it equals the constant `0`, so it cannot be
generalized. -/
theorem not_valid_allIntro (AX : FRLang.Theory) (i : ℕ)
    (prev : List (List (FRLang.Formula ℕ) × FRLang.Formula ℕ)) :
    ¬ (ProofRule.allIntro selfEq 0 i).Valid AX prev [(Term.var 0).equal zero] (.all selfEq) :=
  fun h => h.2.1 _ (List.mem_singleton_self _)
    (by simp [Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset])

/-- The empty list proves nothing. -/
theorem not_isProof_nil (AX : FRLang.Theory) (σ : FRLang.Sentence) : ¬ IsProof AX σ [] :=
  fun h => nomatch h.2

/-- A single axiom is recognized in polynomial time. -/
theorem polynomialTimeAxioms_singleton {L : Language} (fc : ∀ n, L.Functions n → ℕ)
    (rc : ∀ n, L.Relations n → ℕ) (σ : L.Sentence) : PolynomialTimeAxioms fc rc {σ} := by
  refine ⟨fun w => decide (w = encodeExtendedSentence fc rc σ), fun w => by simp [eq_comm], ?_⟩
  have h : Cslib.Complexity.PolynomialEncoding.PolyRaw fun w : List Bool =>
      [decide (w = encodeExtendedSentence fc rc σ)] := by fun_prop
  obtain ⟨m⟩ := Cslib.Complexity.Preimage.raw_computable h.isPolyTime
  exact ⟨{ m with outputsFun := m.outputsFun }⟩

theorem exists_lt_two_pow_two_pow {c : ℝ} (hc : 0 < c) (n₀ N : ℕ) :
    ∃ n > n₀, (N : ℝ) < 2 ^ ((2 : ℝ) ^ (c * (n : ℝ))) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / c)
  refine ⟨n₀ + 1 + m, by omega, ?_⟩
  have h1 : (N : ℝ) ≤ c * ((n₀ + 1 + m : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hc] at hm
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
  have h2 : ∀ x : ℝ, (N : ℝ) ≤ x → (N : ℝ) < 2 ^ x := fun x hx =>
    calc (N : ℝ) < 2 ^ (N : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
      _ ≤ 2 ^ x := Real.rpow_le_rpow_of_exponent_le one_le_two hx
  exact h2 _ (h2 _ h1).le

/-- If the axioms of a system in the language of Presburger arithmetic are recognized in polynomial
time and prove exactly the true sentences, then the proofs of some true sentence are longer than any
given bound. -/
theorem exists_proofLength_gt {AX : FRLang.Theory} (h : PolynomialTimeAxioms funcCode relCode AX)
    (hAX : ∀ φ : FRLang.Sentence, (∃ p, IsProof AX φ p) ↔ φ ∈ PATheory) (N : ℕ) :
    ∃ φ ∈ PATheory, ∀ p, IsProof AX φ p → N < proofLength funcCode relCode p := by
  obtain ⟨c, hc, H⟩ := presburger_proof_length
  obtain ⟨n₀, hn₀⟩ := H FRLang (LHom.id FRLang) funcCode relCode
    ⟨fun {_ _ _} h => h, fun {_ _ _} h => h⟩
    (by rintro n (_ | _ | _) (_ | _ | _) h <;> first | rfl | exact nomatch h)
    (fun _ r => nomatch r) AX (by simpa [LHom.onSentence, LHom.onFormula] using hAX) h
  obtain ⟨n, hn, hN⟩ := exists_lt_two_pow_two_pow hc n₀ N
  obtain ⟨φ, -, h1, h2⟩ := hn₀ n hn
  exact ⟨φ, h1, fun p hp => by
    exact_mod_cast hN.trans (h2 p (by simpa [LHom.onSentence, LHom.onFormula] using hp))⟩

/-- If certificates that exist exactly for the codes of true sentences are checked in polynomial
time, then those of some true sentence are longer than any given bound. -/
theorem exists_certificate_length_gt {V : List Bool × List Bool → Bool} (hV : IsPolyTime V)
    (h : ∀ w, (∃ y, V (w, y) = true) ↔ w ∈ PACodes) (N : ℕ) :
    ∃ φ ∈ PATheory, ∀ y, V (encodeSentence φ, y) = true → N < y.length := by
  obtain ⟨c, hc, H⟩ := PresburgerCertificate.presburger_certificate_length
  obtain ⟨n₀, hn₀⟩ := H V hV h
  obtain ⟨n, hn, hN⟩ := exists_lt_two_pow_two_pow hc n₀ N
  obtain ⟨φ, -, h1, h2⟩ := hn₀ n hn
  exact ⟨φ, h1, fun y hy => by exact_mod_cast hN.trans (h2 y hy)⟩

end PresburgerProofLengthTest
