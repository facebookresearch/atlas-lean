/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# LONGEST COMMON SUBSEQUENCE belongs to NP

This module defines longest-common-subsequence instances, feasibility, and the decision problem
under the canonical bitstring encoding, and proves membership in `Cslib.Complexity.NP`.
Undecodable inputs are rejected. A certificate encodes a binary string `w`, and the verifier checks
that, for every string of the collection, `w` has length at least `K` and is a subsequence of that
string. For a nonempty collection such a `w` is no longer than the raw input. For an empty
collection the check is vacuous, and the empty certificate is accepted for every `K`.

The verifier is composed from the tests on decoded data of
`Cslib.Complexity.PolynomialEncoding.Decoded`. The subsequence test is a greedy match, a left fold
over the string that is polynomial-time by `Cslib.Complexity.PolynomialEncoding.PolyRaw.foldl`.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON
SUBSEQUENCE; D. Maier, "The complexity of some problems on subsequences and supersequences"
(1978).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

/-- **Longest-common-subsequence instances.** A longest-common-subsequence instance is a pair
$(R, K)$ of a finite list $R$ of binary strings (finite lists of booleans) and a natural number
$K$. -/
abbrev LongestCommonSubsequenceInstance := List (List Bool) × ℕ

/-- **Feasible longest-common-subsequence instances.** A longest-common-subsequence instance
$(R, K)$ is feasible when there is a binary string $w$ of length at least $K$ that is a
subsequence of every string in $R$, that is, $w$ is obtained from each string in $R$ by deleting
some of its entries. -/
def LongestCommonSubsequenceFeasible
    (i : LongestCommonSubsequenceInstance) : Prop :=
  ∃ common : List Bool, i.2 ≤ common.length ∧ ∀ s ∈ i.1, common.Sublist s

open Classical in
/-- **The LONGEST COMMON SUBSEQUENCE decision problem.** LONGEST COMMON SUBSEQUENCE is the
decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding, to a feasible longest-common-subsequence instance. Bitstrings that do not
decode are rejected. -/
noncomputable def longestCommonSubsequenceDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := LongestCommonSubsequenceInstance) x with
  | some i => decide (LongestCommonSubsequenceFeasible i)
  | none => false

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.Decoded Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The subsequence test -/

/-- One step of the greedy match of `w` against a string read from the left: on `(w, b)`, the entry
`b` of the string removes the first entry of `w` if that entry is `b`. -/
private def greedyStep (q : List Bool × Bool) : List Bool :=
  if q.1.headD false == q.2 then q.1.tail else q.1

private theorem foldl_greedyStep (s w : List Bool) :
    s.foldl (fun w b => greedyStep (w, b)) w = [] ↔ w.Sublist s := by
  induction s generalizing w with
  | nil => simp
  | cons b s ih =>
    rw [List.foldl_cons, ih]
    cases w with
    | nil => simp [greedyStep]
    | cons a w =>
      by_cases hab : a = b
      · simp [greedyStep, hab]
      · simp [greedyStep, hab, List.sublist_cons_iff]

private theorem length_foldl_greedyStep_le (s w : List Bool) :
    (s.foldl (fun w b => greedyStep (w, b)) w).length ≤ w.length := by
  induction s generalizing w with
  | nil => simp
  | cons b s ih =>
    refine (ih _).trans ?_
    dsimp only [greedyStep]
    split <;> simp

/-- Whether one readable bit string is a subsequence of another is a polynomial-time test. -/
private theorem test_sublist {Γ : Type} [MetaMathlibExt.BitstringEncoding Γ]
    {f g : Γ → List Bool} (hf : Readable f) (hg : Readable g) :
    Test fun x => (f x).Sublist (g x) := by
  have hstep : PolyRaw greedyStep :=
    ((PolyRaw.fst.comp (.of_bits (polyHead polyId))).boolOp (· == ·) PolyRaw.snd).ite
      (PolyRaw.fst.comp (.of_bits polyTail)) PolyRaw.fst
  have hfold := hstep.foldl Polynomial.X fun w s => by
    have := length_foldl_greedyStep_le s w
    simp only [PolyRaw.encode_pair, length_bitEncode_bits, Polynomial.eval_X, List.length_append,
      length_delimit]
    omega
  have hc := polyCanonical_list polyCanonical_bool
  have hd := polyDecodable_list polyDecodable_bool
  obtain ⟨F, hF, h⟩ := hf.pair hg
  refine ⟨_, hF.comp (PolyRaw.decodeElim (polyCanonical_prod hc hc)
    (polyDecodable_prod hd hd) (hfold.comp (.of_bits polyIsEmpty)) false), fun x a hx => ?_⟩
  simp [h x a hx, foldl_greedyStep]

/-! ### The verifier -/

/-- For every string `s` of the instance, `w` has length at least the bound of the instance and is a
subsequence of `s`. -/
private def Certifies (i : LongestCommonSubsequenceInstance) (w : List Bool) : Prop :=
  ∀ s ∈ i.1, i.2 ≤ w.length ∧ w.Sublist s

private theorem test_certifies :
    Test fun q : LongestCommonSubsequenceInstance × List Bool => Certifies q.1 q.2 :=
  Test.all Readable.input.fst.fst
    ((Test.le Readable.input.fst.fst.snd Readable.input.fst.snd.len).and
      (test_sublist Readable.input.fst.snd Readable.input.snd))

private theorem feasible_of_certifies {i : LongestCommonSubsequenceInstance} {w : List Bool}
    (h : Certifies i w) : LongestCommonSubsequenceFeasible i := by
  obtain ⟨_ | ⟨s, strings⟩, k⟩ := i
  · exact ⟨List.replicate k false, by simp⟩
  · exact ⟨w, (h s (by simp)).1, fun t ht => (h t ht).2⟩

private theorem exists_certificate {x : List Bool} {i : LongestCommonSubsequenceInstance}
    (hx : bitDecode x = some i) (h : LongestCommonSubsequenceFeasible i) :
    ∃ w : List Bool, w.length ≤ x.length ∧ Certifies i w := by
  obtain ⟨_ | ⟨s, strings⟩, k⟩ := i
  · exact ⟨[], by simp [Certifies]⟩
  · obtain ⟨w, hk, hw⟩ := h
    refine ⟨w, ?_, fun t ht => ⟨hk, hw t ht⟩⟩
    have hs := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le)
      (decode_pair_fields hx).1
    have hl := length_frames x
    have hw := (hw s (by simp)).length_le
    simp only [List.map_cons, List.sum_cons] at hs
    omega

/-- **LONGEST COMMON SUBSEQUENCE of a list of binary strings belongs to NP.** The number of
strings is part of the input. A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem longestCommonSubsequence_mem_NP :
    longestCommonSubsequenceDec ∈ Cslib.Complexity.NP := by
  have hb := polyDecodable_list polyDecodable_bool
  obtain ⟨V, hV, h⟩ := Test.verifier test_certifies
    (polyDecodable_prod (polyDecodable_list hb) polyDecodable_nat) hb
  refine ⟨Polynomial.C 3 * Polynomial.X, V, hV, fun x => ?_⟩
  simp only [h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases hx : bitDecode (α := LongestCommonSubsequenceInstance) x with
  | none => simp [longestCommonSubsequenceDec, hx]
  | some i =>
    simp only [longestCommonSubsequenceDec, hx, decide_eq_true_eq]
    constructor
    · intro hi
      obtain ⟨w, hw, hc⟩ := exists_certificate hx hi
      exact ⟨bitEncode w, by rw [length_bitEncode_bits]; omega,
        i, w, rfl, bitDecode_bitEncode w, hc⟩
    · rintro ⟨_, _, _, _, ⟨⟩, _, hc⟩
      exact feasible_of_certifies hc

end MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
