/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Iterated finite-state scans in polynomial time

A finite-state bitstring scan whose output length increases by at most a constant per pass can be
iterated a linear number of times (bounded by three times the starting length plus one) inside
`MetaMathlibExt.ComplexityTheory.IsPolyTime`.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.StreamScan

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.DenseSAT.Converter (length_bitEncode_list)

/-- Potential-function upper bound on the output length of a scan `scan step finish`:
if every transition increases length plus potential by at most `1` and `finish q` has length at most
`φ q`, then `scan step finish q l` has length at most `l.length + φ q`. -/
public theorem scan_length_le {Q : Type} (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (φ : Q → ℕ)
    (hstep : ∀ q b, (step q b).2.length + φ (step q b).1 ≤ φ q + 1)
    (hfin : ∀ q, (finish q).length ≤ φ q) (q : Q) (l : List Bool) :
    (scan step finish q l).length ≤ l.length + φ q := by
  induction l generalizing q with
  | nil => simpa [scan] using hfin q
  | cons b l ih =>
    have h1 := ih (step q b).1
    have h2 := hstep q b
    simp only [scan, List.length_append, List.length_cons]
    omega

/-- Iterating a finite-state scan `3 * (init x).length + 1` times between two polynomial-time
bitstring maps `init` and `ex` is polynomial-time whenever one pass adds at most a constant `c` to
the bitstring length. -/
public theorem isPolyTime_iter {init ex : List Bool → List Bool} (hi : IsPolyTime init)
    (he : IsPolyTime ex) {Q : Type} [Finite Q] (st : Q → Bool → Q × List Bool)
    (fi : Q → List Bool) (q : Q) (c : ℕ)
    (hc : ∀ l, (scan st fi q l).length ≤ l.length + c) :
    IsPolyTime (fun x => ex ((scan st fi q)^[3 * (init x).length + 1] (init x))) := by
  have hit := (polyScan st fi q).iterate (3 * c) (fun l => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := hc l
    omega)
  have h := (hi.comp hit).comp he
  simpa [Function.comp_def, length_bitEncode_list] using h

end Cslib.Complexity.PolynomialEncoding.StreamScan
