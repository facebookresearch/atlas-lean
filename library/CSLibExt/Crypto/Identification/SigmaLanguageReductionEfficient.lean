/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Crypto.Identification.SigmaLanguageReduction.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Efficient simulation and verification along a statement map

`SigmaProtocol.derive` runs a Sigma protocol on the image `g x` of each new statement `x`. On
words, `mapStatementWord gw` keeps the index word and the rest of an (index word, statement word,
rest) triple, and replaces the statement word by `gw` applied to the index and statement words.
It is polynomial-time when `gw` is, so precomposing it keeps a simulator's budget function and
evaluator, and a verifier, polynomial-time. When `gw` also agrees with the statement map `g` on
encodings, the precomposed programs realize the pulled-back simulator law and the derived
verifier. When the statement and witness maps send valid pairs to valid pairs, an exact reference
law and a statistical-distance bound of the original protocol transfer to the valid pairs of the
derived protocol.

## Main definitions

* `Cslib.Crypto.Identification.SigmaProtocol.mapStatementWord`: replace the statement word of a
  word triple by the image of the index and statement words under a word map.
* `Cslib.Crypto.Identification.SigmaProtocol.SimulatorPMF`: the output law of a word program run
  on as many independent fair bits as the length of its budget word.

## Main results

* `Cslib.Crypto.Identification.SigmaProtocol.derive_efficient`: efficient special-HVZK
  simulation and efficient verification transfer along a polynomial-time statement map.

## Implementation notes

The word map is computed on raw encodings, by reading frames with `StreamScan.field`;
`StreamScan.polyEncoded` then transfers its polynomial running time to the encoded triples.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§19.4, Definitions 19.3
  and 19.5; §20.2, p. 829)][boneh2023cryptography]
-/

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Probability.PMF
open scoped NNReal

/-- For a word triple `u = (index word ι, statement word s, rest r)`,
`mapStatementWord gw u = (ι, gw (ι, s), r)`: replace the statement word by `gw` applied
to the index word and the old statement word, keeping the index word and the remaining
input unchanged. -/
def mapStatementWord {α : Type} (gw : List Bool × List Bool → List Bool)
    (u : List Bool × List Bool × α) : List Bool × List Bool × α :=
  (u.1, gw (u.1, u.2.1), u.2.2)

/-- For a triple u of bitstrings, let n be the length of the bitstring returned by the budget
function at u. The simulator distribution is the law of run(u, r), where run is the supplied
evaluator and r is chosen uniformly from the bitstrings of length n. -/
noncomputable def SimulatorPMF (budget : List Bool × List Bool × List Bool → List Bool)
    (run : (List Bool × List Bool × List Bool) × List Bool → List Bool)
    (u : List Bool × List Bool × List Bool) : PMF (List Bool) :=
  (uniformOfFintype (Fin (budget u).length → Bool)).map fun r => run (u, List.ofFn r)

section WordMaps

open Cslib.Complexity.PolynomialEncoding.StreamScan

-- Pairing two polynomial-time bit-string maps, as the private `StreamScan.polyPair` does.
private theorem isPolyTime_pair {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

-- Writing out the encoding of a bit list: `PHCollapse.polyEncode` at `List Bool`, from the same
-- encoder machine, without importing that module.
private theorem isPolyTime_bitEncode : IsPolyTime (fun l : List Bool => bitEncode l) :=
  ⟨{ Cslib.Complexity.DenseSAT.EncodeBits.computable with
      outputsFun := fun l => Cslib.Complexity.DenseSAT.EncodeBits.computable.outputsFun
        (bitEncode l) }⟩

-- `mapStatementWord gw` on raw encodings: on the encoding of `(ι, s, r)`, keep the frame of `ι`
-- and the encoding of `r`, and replace the frame of `s` by the frame of the encoding of
-- `gw (ι, s)`.
private def rawMapStatementWord (gw : List Bool × List Bool → List Bool) (w : List Bool) :
    List Bool :=
  delimit (field true false w) ++
    (delimit (bitEncode (gw (unframeBits (field true false w),
      unframeBits (field true false (field false true w))))) ++
        field false true (field false true w))

private theorem rawMapStatementWord_bitEncode {α : Type} [BitstringEncoding α]
    (gw : List Bool × List Bool → List Bool) (u : List Bool × List Bool × α) :
    rawMapStatementWord gw (bitEncode u) = bitEncode (mapStatementWord gw u) := by
  obtain ⟨ι, s, r⟩ := u
  change rawMapStatementWord gw (delimit (bitEncode ι) ++ (delimit (bitEncode s) ++ bitEncode r)) =
    delimit (bitEncode ι) ++ (delimit (bitEncode (gw (ι, s))) ++ bitEncode r)
  simp only [rawMapStatementWord, field_delimit, unframeBits_encode, ↓reduceIte,
    Bool.false_eq_true, List.append_nil, List.nil_append]

private theorem isPolyTime_rawMapStatementWord {gw : List Bool × List Bool → List Bool}
    (hgw : IsPolyTime gw) : IsPolyTime (rawMapStatementWord gw) := by
  have hι : IsPolyTime (fun w => unframeBits (field true false w)) :=
    (polyField true false).comp (polyBlocks _ _ _)
  have hs : IsPolyTime (fun w => unframeBits (field true false (field false true w))) :=
    ((polyField false true).comp (polyField true false)).comp (polyBlocks _ _ _)
  exact polyAppend ((polyField true false).comp polyDelimit)
    (polyAppend ((((isPolyTime_pair hι hs).comp hgw).comp isPolyTime_bitEncode).comp polyDelimit)
      ((polyField false true).comp (polyField false true)))

private theorem isPolyTime_mapStatementWord {α : Type} [BitstringEncoding α]
    {gw : List Bool × List Bool → List Bool} (hgw : IsPolyTime gw) :
    IsPolyTime (mapStatementWord (α := α) gw) :=
  polyEncoded (isPolyTime_rawMapStatementWord hgw) (rawMapStatementWord_bitEncode gw)

private theorem isPolyTime_mapStatementWord_fst {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {gw : List Bool × List Bool → List Bool} (hgw : IsPolyTime gw) :
    IsPolyTime (fun ur : (List Bool × List Bool × α) × β => (mapStatementWord gw ur.1, ur.2)) := by
  refine polyEncoded
    (f := fun w => delimit (rawMapStatementWord gw (field true false w)) ++ field false true w)
    (polyAppend (((polyField true false).comp (isPolyTime_rawMapStatementWord hgw)).comp
      polyDelimit) (polyField false true)) ?_
  rintro ⟨u, r⟩
  change delimit (rawMapStatementWord gw (field true false (delimit (bitEncode u) ++
      bitEncode r))) ++ field false true (delimit (bitEncode u) ++ bitEncode r) =
    delimit (bitEncode (mapStatementWord gw u)) ++ bitEncode r
  simp only [field_delimit, rawMapStatementWord_bitEncode, ↓reduceIte, Bool.false_eq_true,
    List.append_nil, List.nil_append]

end WordMaps

-- The fixed statement names hypotheses it never mentions again; the proof uses each of them.
set_option linter.unusedVariables false in
/-- **Efficient simulation and verification transfer along a statement map.** Let the protocols be
indexed, with bitstring encodings for the index, both statement types, commitments, challenges and
responses. At every index the honest prover uses uniform coins from a finite nonempty type, and the
commitment and response types are finite. The challenge type need not be finite. A single
deterministic polynomial-time word map, on the encoded index and new statement, agrees on all such
inputs with the statement map from the new protocol to the old one.

For simulation, assume that the witness and statement maps take every valid new pair to a valid old
pair. Suppose one polynomial-time budget function and one polynomial-time evaluator realize the
encoded simulator law on every old statement and challenge, using as many independent fair bits as
the length of the budget word. Suppose there is an exact reference law that equals the honest
commitment–response law for every valid old pair and fixed challenge, and the simulator law is
within statistical distance δᵢ of this reference there. Precomposing the budget and evaluator with
the word map on the statement leaves both polynomial-time. They realize the pulled-back simulator
law on every new statement and challenge; the pulled-back reference law is exact on valid new pairs,
and the same bound δᵢ holds there for every fixed challenge.

Independently, if one deterministic polynomial-time test agrees with the old verifier on every
encoded statement and transcript, mapping the statement first gives a polynomial-time test agreeing
with the derived verifier on every encoded statement and transcript. The witness map need not be
efficient; no efficiency assertion is made for the honest prover.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§19.4, Definitions 19.3 and 19.5, and §20.2, p. 829, for the protocol and language-reduction
construction. The indexed word-program formulation and its statistical-error bound are the
formulation here. -/
theorem derive_efficient {I : Type} (X W X' W' K Cm Ch Z : I → Type)
    [BitstringEncoding I] [∀ i, BitstringEncoding (X i)]
    [∀ i, BitstringEncoding (X' i)] [∀ i, BitstringEncoding (Cm i)]
    [∀ i, BitstringEncoding (Ch i)] [∀ i, BitstringEncoding (Z i)]
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    [∀ i, Fintype (Cm i)] [∀ i, Fintype (Z i)]
    (P : ∀ i, SigmaProtocol (X' i) (W' i) (K i) (Cm i) (Ch i) (Z i))
    (R : ∀ i, X i → W i → Prop) (g : ∀ i, X i → X' i)
    (f : ∀ i, X i → W i → W' i) (δ : I → ℝ≥0)
    (gw : List Bool × List Bool → List Bool) (hgw : IsPolyTime gw)
    (hEncode : ∀ i x, gw (bitEncode i, bitEncode x) = bitEncode (g i x)) :
    (∀ (hForward : ∀ i x w, R i x w → (P i).Rel (g i x) (f i x w))
        (budget : List Bool × List Bool × List Bool → List Bool)
        (run : (List Bool × List Bool × List Bool) × List Bool → List Bool)
        (sim exact : ∀ i, X' i → Ch i → PMF (Cm i × Z i))
        (hBudget : IsPolyTime budget) (hRun : IsPolyTime run)
        (hExact : ∀ i, (P i).SpecialHVZK (exact i))
        (hLaw : ∀ i x e, SimulatorPMF budget run (bitEncode i, bitEncode x, bitEncode e) =
          (sim i x e).map bitEncode)
        (hDistance : ∀ i x w, (P i).Rel x w → ∀ e,
          StatisticallyClose (sim i x e) (exact i x e) (δ i)),
        IsPolyTime (fun u => budget (mapStatementWord gw u)) ∧
        IsPolyTime (fun ur : (List Bool × List Bool × List Bool) × List Bool =>
          run (mapStatementWord gw ur.1, ur.2)) ∧
        (∀ i, ((P i).derive (R i) (g i) (f i)).SpecialHVZK
          (fun x e => exact i (g i x) e)) ∧
        (∀ i x e,
          SimulatorPMF (fun u => budget (mapStatementWord gw u))
            (fun ur : (List Bool × List Bool × List Bool) × List Bool =>
              run (mapStatementWord gw ur.1, ur.2))
            (bitEncode i, bitEncode x, bitEncode e) =
              (sim i (g i x) e).map bitEncode) ∧
        (∀ i x w, R i x w → ∀ e,
          StatisticallyClose (sim i (g i x) e) (exact i (g i x) e) (δ i))) ∧
    (∀ (verify : List Bool × List Bool × List Bool × List Bool × List Bool → Bool)
      (hVerifyTime : IsPolyTime verify)
      (hVerify : ∀ i x a e z,
        verify (bitEncode i, bitEncode x, bitEncode a, bitEncode e, bitEncode z) =
          (P i).verify x a e z),
      IsPolyTime (fun u => verify (mapStatementWord gw u)) ∧
      (∀ i x a e z,
        verify (mapStatementWord gw
          (bitEncode i, bitEncode x, bitEncode a, bitEncode e, bitEncode z)) =
            ((P i).derive (R i) (g i) (f i)).verify x a e z)) := by
  refine ⟨fun hForward budget run sim ex hBudget hRun hExact hLaw hDistance =>
    ⟨(isPolyTime_mapStatementWord hgw).comp hBudget,
      (isPolyTime_mapStatementWord_fst hgw).comp hRun,
      fun i => (P i).derive_specialHVZK (R i) (g i) (f i) (hForward i) (hExact i),
      fun i x e => ?_, fun i x w hw e => hDistance i (g i x) (f i x w) (hForward i x w hw) e⟩,
    fun verify hVerifyTime hVerify =>
      ⟨(isPolyTime_mapStatementWord hgw).comp hVerifyTime, fun i x a e z => ?_⟩⟩
  · change SimulatorPMF budget run
      (mapStatementWord gw (bitEncode i, bitEncode x, bitEncode e)) = _
    simp only [mapStatementWord, hEncode]
    exact hLaw i (g i x) e
  · simp only [mapStatementWord, hEncode, hVerify, derive_verify]

end Cslib.Crypto.Identification.SigmaProtocol
