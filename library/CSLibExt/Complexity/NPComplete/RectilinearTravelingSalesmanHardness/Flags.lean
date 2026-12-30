/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Reading the padded dense formula

The padding machine writes two unary headers followed by two flags per
slot. These are a positive and a negative occurrence flag. Read each from
its own frame in the canonical encoding of the remaining bit list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit

open ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open DominatingSetPartialGrid.Construction

@[expose] public section

/-- Scan the leading run of true bits, selecting either this prefix
or the suffix after its terminator. -/
def header (front : Bool) : List Bool → List Bool :=
  StreamScan.scan (fun lead x =>
    (lead && x, if (if front then lead && x else !lead) then [x] else []))
    (fun _ => []) true

/-- Read one bit as the head of its canonical frame. -/
def flag (w : List Bool) (i : ℕ) := (frameAt (bitEncode i) (bitEncode w)).headD false

/-- Interpret a pair of padded occurrence flags. -/
def sign (p q : Bool) : Option Bool :=
  if p then some true else if q then some false else none

/-- Look up slot `j` in row `i` of a table with `n` variables. -/
def lookup (w : List Bool) (n i j : ℕ) :=
  sign (flag w (i * (2 * n) + 2 * j)) (flag w (i * (2 * n) + (2 * j + 1)))

end

/-- Both header scans run in polynomial time by `StreamScan.polyScan`. -/
public theorem poly_header (b : Bool) : IsPolyTime (header b) := polyScan _ _ _

/-- The front scan recovers the unary part before the first false
bit. The back scan skips that bit and returns the whole suffix. -/
public theorem header_eq (n : ℕ) (w : List Bool) :
    header true (List.replicate n true ++ false :: w) = List.replicate n true ∧
    header false (List.replicate n true ++ false :: w) = w := by
  have aux (b : Bool) (l : List Bool) :
      StreamScan.scan (fun lead x =>
        (lead && x, if (if b then lead && x else !lead) then [x] else []))
        (fun _ => []) false l = if b then [] else l := by
    induction l with
    | nil => simp [StreamScan.scan]
    | cons x l ih =>
      cases b
      · exact congrArg (x :: ·) ih
      · exact ih
  unfold header
  induction n with
  | zero => exact ⟨aux true w, aux false w⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

/-- For a polynomial-time bit list and unary index, use `polyFrameAt` and
`polyHead` to read the indexed bit in polynomial time. -/
public theorem poly_flag {f : List Bool → List Bool} {k : List Bool → ℕ}
    (hf : IsPolyTime f) (hk : PolyCount k) : IsPolyTime fun x => flag (f x) (k x) :=
  polyHead (polyFrameAt hk.binary (hf.comp polyEncode))

private theorem flag_eq (w : List Bool) (i : ℕ) (hi : i < w.length) :
    flag w i = w.getD i false := by
  have he : Computability.decodeNat (bitEncode i) = i := by
    rw [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  have hd := frameAt_decode (bitDecode_bitEncode w)
    (j := bitEncode i) (by rw [he]; exact hi)
  rw [flag, bool_eq_of_decode hd, List.getD_eq_getElem _ _ hi]
  simp

private theorem length_flags {n : ℕ} {φ : CNF} (h : ∀ c ∈ φ, c.length ≤ n) :
    (paddedBits n φ).length = φ.length * (2 * n) := by
  induction φ with
  | nil => simp [paddedBits]
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    rw [paddedBits, List.flatMap_cons, List.length_append, length_padClause h.1,
      List.length_cons, Nat.succ_mul cs.length, Nat.add_comm]
    exact congrArg (· + 2 * n) (ih h.2)

/-- Under the clause width bound, lookup at a valid row and column
recovers its dense slot from the two flags given by `getD_paddedBits`.
A missing slot is read as absent. -/
public theorem lookup_eq {n : ℕ} {φ : CNF} (h : ∀ c ∈ φ, c.length ≤ n)
    {i j : ℕ} (hi : i < φ.length) (hj : j < n) :
    lookup (paddedBits n φ) n i j = (φ.getD i [])[j]?.join := by
  have bit (k) (hk : k < 2 * n) :
      flag (paddedBits n φ) (i * (2 * n) + k) = true ↔
        (φ[i])[k / 2]? = some (some (decide (k % 2 = 0))) := by
    have hl := Nat.mul_le_mul_right (2 * n) hi
    rw [Nat.succ_mul] at hl
    rw [flag_eq _ _ (by rw [length_flags h]; omega)]
    exact getD_paddedBits h hi hk
  have hp := bit (2 * j) (by omega)
  have hn := bit (2 * j + 1) (by omega)
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at hp
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at hn
  rw [lookup, sign, List.getD_eq_getElem _ _ hi]
  simp only [hp, hn]
  rcases (φ[i])[j]? with _ | (_ | (_ | _)) <;> rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit
