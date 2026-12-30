/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP

This module proves `jobSequencingWithProcessingTimes_mem_NP`. A certificate for an instance `(J, K)`
is a list of job indices, in the order in which the scheduled jobs run, and the verifier checks the
conditions in the definition of feasibility on the decoded instance and the decoded list. The
indices in the list are distinct and below the number of jobs, so for a bit string `x` that decodes
to `(J, K)` the certificate has at most `|x| (2 |x| + 1)` bits.

The verifier is composed from the tests on decoded data of
`Cslib.Complexity.PolynomialEncoding.Decoded`. The number of distinct indices, the range of the
positions, and the lists of processing times and profits to be summed are polynomial-time by the
closure rules of `Cslib.Complexity.PolynomialEncoding.PolyRaw`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.Decoded
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-- The list `order` of job indices satisfies the conditions that
`JobSequencingWithProcessingTimesFeasible` asks of a witness for the instance `i`. -/
private def Certifies (i : JobSequencingWithProcessingTimesInstance) (order : List ℕ) : Prop :=
  order.Nodup ∧ (∀ j ∈ order, j < i.1.length) ∧
    i.2 ≤ (order.map fun j => (i.1.getD j (0, 0, 0)).2.2).sum ∧
    ∀ t < order.length, ((order.take (t + 1)).map fun j => (i.1.getD j (0, 0, 0)).1).sum ≤
      (i.1.getD (order.getD t 0) (0, 0, 0)).2.1

/-- A raw polynomial-time map from a polynomial-time canonicalizable type is readable. -/
private theorem readable_of_polyRaw {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {f : α → β} (hc : PolyCanonical α) (hf : PolyRaw f) :
    Readable f := by
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨F, hF, hFe⟩ := hf
  exact ⟨_, ((PolyRaw.of_bits hC).comp (.of_bits hF)).isPolyTime, fun s a hs => by
    simp [hCe s a hs, hFe]⟩

private theorem test_certifies :
    Test fun q : JobSequencingWithProcessingTimesInstance × List ℕ => Certifies q.1 q.2 := by
  have hn := polyCanonical_nat
  have hc : PolyCanonical (JobSequencingWithProcessingTimesInstance × List ℕ) :=
    polyCanonical_prod (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod hn (polyCanonical_prod hn hn))) hn) (polyCanonical_list hn)
  have hnodup := Test.eq (readable_of_polyRaw hc (f := fun q => q.2.dedup.length) (by fun_prop))
    Readable.input.snd.len
  simp only [← List.nodup_iff_length_dedup_eq] at hnodup
  have hdeadline := Test.all
    (R := fun q t => ((q.2.take (t + 1)).map fun j => (q.1.1.getD j (0, 0, 0)).1).sum ≤
      (q.1.1.getD (q.2.getD t 0) (0, 0, 0)).2.1)
    (readable_of_polyRaw hc (f := fun q => List.range q.2.length) (by fun_prop))
    (Test.le (readable_of_polyRaw (polyCanonical_prod hc hn) (by fun_prop)).sum
      (Readable.input.fst.fst.fst.get
        (Readable.input.fst.snd.get Readable.input.snd 0) (0, 0, 0)).snd.fst)
  simp only [List.mem_range] at hdeadline
  exact hnodup.and ((Test.all Readable.input.snd
    (Test.lt Readable.input.snd Readable.input.fst.fst.fst.len)).and
      ((Test.le Readable.input.fst.snd (readable_of_polyRaw hc (by fun_prop)).sum).and hdeadline))

/-- If `x` decodes to `i`, then a list of distinct indices below the number of jobs of `i` has an
encoding of at most `|x| (2 |x| + 1)` bits. -/
private theorem length_order_le {x : List Bool} {i : JobSequencingWithProcessingTimesInstance}
    (hx : bitDecode x = some i) {order : List ℕ} (hnd : order.Nodup)
    (hlt : ∀ j ∈ order, j < i.1.length) :
    (bitEncode order).length ≤ listSize x.length x.length := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have ho := (hnd.subperm fun j hj => List.mem_range.mpr (hlt j hj)).length_le
  rw [List.length_range] at ho
  refine list_bound (ho.trans hn) fun j hj => ?_
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact ((hlt j hj).trans_le hn).trans Nat.lt_two_pow_self

/-- **JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem jobSequencingWithProcessingTimes_mem_NP :
    jobSequencingWithProcessingTimesDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  obtain ⟨V, hV, h⟩ := Test.verifier test_certifies (polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod hn (polyDecodable_prod hn hn))) hn) (polyDecodable_list hn)
  refine ⟨listSize Polynomial.X Polynomial.X, V, hV, fun x => ?_⟩
  simp only [h]
  cases hx : bitDecode (α := JobSequencingWithProcessingTimesInstance) x with
  | none => simp [jobSequencingWithProcessingTimesDec, hx]
  | some i =>
    simp only [jobSequencingWithProcessingTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨order, ho⟩
      exact ⟨bitEncode order, by simpa [listSize] using length_order_le hx ho.1 ho.2.1,
        i, order, rfl, bitDecode_bitEncode order, ho⟩
    · rintro ⟨_, -, _, order, ⟨⟩, -, ho⟩
      exact ⟨order, ho⟩

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
