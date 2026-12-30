/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerProofLengthDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.TheoryOfComputation.PresburgerCertificate
import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.CheckerPolyTime
import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.CheckerSize
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Proofs in Presburger arithmetic are doubly exponentially long

`presburger_proof_length` is the lower bound of Fischer and Rabin on the length of proofs; its
docstring cites the source.

This formalisation makes no claim of independence or priority.

The theorem follows from `PresburgerCertificate.presburger_certificate_length`, because a proof of a
sentence is a certificate for its truth that can be checked in polynomial time. The certificates are
written by means of the following modules.

* `Internal.Translation`: symbols are replaced by their codes, so that all proofs are written in one
  language `RawLang`.
* `Internal.Tokens`: formulas of `RawLang` as lists of symbols.
* `Internal.Checker`: a checker for proofs whose formulas are lists of symbols.
* `Internal.CheckerPolyTime`: the checker runs in polynomial time.
* `Internal.CheckerSize`: what the checker reads is only polynomially longer than the proof.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLengthWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinWanted

open PresburgerProofLength.Internal
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/- The word `x.2` is the code of lines that the checker accepts for the word `x.1`. -/
private def certifies (f : List Bool → Bool) (z o a : ℕ) (x : List Bool × List Bool) : Bool :=
  (bitDecode (α := List RawLine × List Bool) (delimit x.2 ++ bitEncode x.1)).elim false
    fun q => accepts f z o a q.1 q.2

private theorem certifies_iff {f : List Bool → Bool} {z o a : ℕ} {w y : List Bool} :
    certifies f z o a (w, y) = true ↔ ∃ c, bitDecode y = some c ∧ accepts f z o a c w = true := by
  rw [certifies, bitDecode_prod_of_undelimit (undelimit_delimit y (bitEncode w)),
    bitDecode_bitEncode]
  cases h : bitDecode (α := List RawLine) y with
  | none => simp
  | some c => simp

private theorem isPolyTime_certifies {f : List Bool → Bool}
    (hf : Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) f)) (z o a : ℕ) :
    IsPolyTime (certifies f z o a) := by
  obtain ⟨m⟩ := hf
  have h1 := (polyRaw_accepts (PolyRaw.of_bits
    (tm2ComputableInPolyTime_comp DenseSAT.DecodeBits.computable m)) z o a).isPolyTime
  have h2 : IsPolyTime fun s => (bitDecode (α := List RawLine × List Bool) s).elim false
      fun q => accepts f z o a q.1 q.2 := by
    refine PolyTime.of_eq (IsPolyTime.combine (· && ·)
      (PolyDecode.isPolyTime_isSome (α := List RawLine × List Bool))
        (PolyDecode.isPolyTime_decodeD.comp h1)) fun s => ?_
    simp only [Function.comp_apply, decodeD]
    cases bitDecode (α := List RawLine × List Bool) s <;> rfl
  have h3 : PolyRaw fun x : List Bool × List Bool => delimit x.2 ++ bitEncode x.1 :=
    PolyRaw.append (PolyRaw.comp PolyRaw.snd (PolyRaw.of_bits polyDelimit))
      (PolyRaw.comp PolyRaw.fst (PolyRaw.of_bits polyEncode))
  exact h3.isPolyTime.comp h2

/- Halving the constant in the exponent makes up for a polynomial. -/
private theorem lt_of_le_pow {c : ℝ} (hc : 0 < c) {l m n : ℕ} (hn : 8 / c ≤ n)
    (h1 : m ≤ (l + 100) ^ 6) (h2 : (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < m) :
    (2 : ℝ) ^ ((2 : ℝ) ^ (c / 2 * (n : ℝ))) < l := by
  by_contra h3
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ (c / 2 * (n : ℝ)) := ⟨_, rfl⟩
  have h4 : (16 : ℝ) ≤ t := by
    rw [ht, show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [div_le_iff₀ hc] at hn
    linarith
  have h5 : (2 : ℝ) ^ (c * (n : ℝ)) = t * t := by
    rw [ht, ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [← ht] at h3
  rw [h5] at h2
  have h6 : (100 : ℝ) ≤ 2 ^ t := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two h4)
    norm_num
  have h7 : (m : ℝ) ≤ (2 : ℝ) ^ (t * t) := by
    calc (m : ℝ) ≤ ((l : ℝ) + 100) ^ 6 := by exact_mod_cast h1
      _ ≤ ((2 : ℝ) ^ t * 2 ^ t) ^ 6 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 6
          nlinarith [not_lt.1 h3]
      _ = (2 : ℝ) ^ (t * 12) := by
          rw [Real.rpow_mul zero_le_two, ← pow_two, ← pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (t * t) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  linarith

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
theorem presburger_proof_length : ∃ c : ℝ, 0 < c ∧
    ∀ (L : Language) (ι : FRLang →ᴸ L)
      (fc : ∀ n, L.Functions n → ℕ) (rc : ∀ n, L.Relations n → ℕ),
      ι.Injective → (∀ n, Function.Injective (fc n)) →
      (∀ n, Function.Injective (rc n)) → ∀ AX : L.Theory,
      (∀ φ : FRLang.Sentence,
        (∃ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p) ↔ φ ∈ PATheory) →
      PolynomialTimeAxioms fc rc AX → ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ φ : FRLang.Sentence, sentenceLength φ = n ∧ φ ∈ PATheory ∧
          ∀ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p →
            (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (proofLength fc rc p : ℝ) := by
  obtain ⟨c, hc, H⟩ := PresburgerCertificate.presburger_certificate_length
  refine ⟨c / 2, by positivity, fun L ι fc rc hι hfc hrc AX hAX ⟨f, hf, hm⟩ => ?_⟩
  -- replace the language by the language of the codes of its symbols
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = codeHom fc rc ι := ⟨_, rfl⟩
  obtain ⟨AX', hAX'⟩ : ∃ AX' : RawLang.Theory, AX' = {τ | ∃ σ ∈ AX, (toRaw fc rc).form σ = τ} :=
    ⟨_, rfl⟩
  have hinj : oCode κ ≠ zCode κ := fun h => by
    subst hκ
    exact nomatch hι.onFunction (hfc 0 h)
  have hrec : Recognizes f AX' := fun w => by
    rw [hf, hAX']
    constructor
    · rintro ⟨σ, h1, h2⟩
      exact ⟨_, ⟨σ, h1, rfl⟩, (encodeExtendedSentence_toRaw fc rc σ).trans h2⟩
    · rintro ⟨_, ⟨σ, h1, rfl⟩, h2⟩
      exact ⟨σ, h1, (encodeExtendedSentence_toRaw fc rc σ).symm.trans h2⟩
  have hform : ∀ φ : FRLang.Sentence, (toRaw fc rc).form (ι.onSentence φ) = κ.onSentence φ :=
    fun φ => by rw [hκ]; exact toRaw_onBoundedFormula fc rc ι φ
  have hto : ∀ (φ : FRLang.Sentence) (p : List (ProofLine L)), IsProof AX (ι.onSentence φ) p →
      certifies f (zCode κ) (oCode κ) (aCode κ)
        (encodeSentence φ, bitEncode ((p.map (toRaw fc rc).line).map toLine)) = true :=
    fun φ p hp => by
      refine certifies_iff.2 ⟨_, bitDecode_bitEncode _, accepts_of_isProof hrec hinj ?_⟩
      rw [← hform]
      exact SymMap.isProof (fun σ h => hAX' ▸ ⟨σ, h, rfl⟩) hp
  obtain ⟨n₀, hn₀⟩ := H _ (isPolyTime_certifies hm (zCode κ) (oCode κ) (aCode κ)) fun w => by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨q, -, hq⟩ := certifies_iff.1 hy
      obtain ⟨φ, h1, p, hp⟩ := exists_isProof_of_accepts hrec hinj hq
      refine ⟨φ, h1, (hAX φ).1 ⟨p.map (ofRaw fc rc (ι.onFunction FRFunc.zero)).line, ?_⟩⟩
      have h2 := SymMap.isProof (θ := ofRaw fc rc (ι.onFunction FRFunc.zero)) (AX' := AX)
        (fun σ h => by
          rw [hAX'] at h
          obtain ⟨τ, h3, rfl⟩ := h
          rwa [ofRaw_form_toRaw hfc hrc]) hp
      rwa [← hform, ofRaw_form_toRaw hfc hrc] at h2
    · rintro ⟨φ, rfl, hφ⟩
      obtain ⟨p, hp⟩ := (hAX φ).2 hφ
      exact ⟨_, hto φ p hp⟩
  -- the code of a proof is at most polynomially longer than the proof
  refine ⟨max n₀ ⌈8 / c⌉₊, fun n hn => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := hn₀ n ((le_max_left _ _).trans_lt hn)
  refine ⟨φ, h1, h2, fun p hp => lt_of_le_pow hc ?_ ?_ (h3 _ (hto φ p hp))⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans_lt hn).le)
  · rw [← proofLength_toRaw]
    exact length_encode_toLine _

end Cslib.Logic.PresburgerProofLengthWanted
