/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polynomial-time binary arithmetic
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Polynomial-time binary arithmetic

Natural numbers carry their canonical binary encoding, least significant bit first, and bit
strings are lists of Booleans. This file shows that the following maps are polynomial-time:
addition, the length of a bit string as a number, concatenation of bit strings,
$(n, \ell) \mapsto n \cdot 2^{|\ell|}$, the map
$(n, \ell) \mapsto \lfloor (n + 2^{|\ell| - 1}) / 2^{|\ell|} \rfloor$ with truncated subtraction
(for $|\ell| \ge 1$ the quotient of $n$ by $2^{|\ell|}$ rounded to the nearest integer, halves up;
for empty $\ell$ it is $n + 1$), and $n \mapsto 1^{s(n)}$ for the binary length $s(n)$ of $n$.

Addition runs a ripple-carry adder one bit a step, and the quotient halves once a step, both by
bounded iteration; the other maps are single streaming passes over the encodings, except the
length, which reuses the unary-to-binary converter. Small maps on numbers (binary digits and
back, halving, division by a unary power of two) and two facts on decoded numbers are recorded
for reuse.
-/

public section

namespace MetaMathlibExt.ComplexityTheory.PolyTime

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

-- An encoded bit string is the sequence of the frames of its one-bit encodings.
private theorem bitEncode_bits (l : List Bool) :
    bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl

/-! ### Decoding and small maps on numbers -/

-- A raw payload that decodes to the number `n` names `n`.
theorem decodeNat_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- The two fields of a raw pair `δ(v) b` of a number and a Boolean.
theorem natBool_fields {p : List Bool} {l : ℕ × Bool} (h : bitDecode p = some l) :
    decodeNat (firstFrame p) = l.1 ∧ (afterFrame p).headD false = l.2 := by
  obtain ⟨v, b⟩ := l
  obtain ⟨hv, hb⟩ := decode_pair_fields h
  exact ⟨decodeNat_of_decode hv, by rw [bool_eq_of_decode hb]; rfl⟩

/-- **Binary digits are polynomial-time.** The map sending a natural number to the bit string of
its binary digits, least significant first, is polynomial-time computable.

Source: derived here. -/
theorem natBits : IsPolyTime (fun n : ℕ => encodeNat n) :=
  polyEncoded (polyEncode (α := List Bool)) fun _ => rfl

/-- **Reading binary digits is polynomial-time.** The map sending a bit string to the natural
number that Mathlib's binary decoder assigns to it is polynomial-time computable. On a canonical
string $(b_0, \dots, b_{k-1})$, empty or ending in true, that number is
$\sum_{i < k} b_i 2^i$; the decoder reads a nonempty string ending in false as if a final true digit
were appended, so the one-digit string $(\mathrm{false})$ names $2$.

Source: derived here. -/
theorem bitsNat : IsPolyTime (fun l : List Bool => decodeNat l) := by
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyEncoded (hU.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) fun l => ?_
  rw [Function.comp_apply, unframeBits_encode, FramedCNF.normalizeNat_eq_encode_decode]
  rfl

/-- **Halving is polynomial-time.** The map $n \mapsto \lfloor n / 2 \rfloor$ on natural numbers
written in binary is polynomial-time computable.

Source: derived here. -/
theorem natHalf : IsPolyTime (fun n : ℕ => n / 2) :=
  polyEncoded polyTail fun n => SSVerify.tail_encodeNat n

/-! ### Addition -/

private theorem length_tail_lt {u p : List Bool} (h : ¬(u = [] ∧ p = [])) :
    u.tail.length + p.tail.length < u.length + p.length := by
  rcases u with _ | ⟨a, u⟩ <;> rcases p with _ | ⟨b, p⟩
  · exact absurd ⟨rfl, rfl⟩ h
  all_goals
    simp only [List.tail_cons, List.tail_nil, List.length_cons, List.length_nil]
    omega

-- Ripple-carry addition of two bit strings with an incoming carry, least significant bit first.
private def add (c : Bool) (u p : List Bool) : List Bool :=
  if _h : u = [] ∧ p = [] then (if c then [true] else [])
  else (u.headD false ^^ p.headD false ^^ c) ::
    add (SSVerify.carry (u.headD false) (p.headD false) c) u.tail p.tail
termination_by u.length + p.length
decreasing_by exact length_tail_lt _h

private theorem add_nil (c : Bool) : add c [] [] = if c then [true] else [] := by
  rw [add]
  simp

private theorem add_cons {c : Bool} {u p : List Bool} (h : ¬(u = [] ∧ p = [])) :
    add c u p = (u.headD false ^^ p.headD false ^^ c) ::
      add (SSVerify.carry (u.headD false) (p.headD false) c) u.tail p.tail := by
  rw [add]
  split
  · contradiction
  · rfl

private theorem encodeNat_eq_nil {m : ℕ} (h : encodeNat m = []) : m = 0 := by
  by_contra hm
  rw [TM2Recursive.encodeNat_eq_cons hm] at h
  exact List.cons_ne_nil _ _ h

private theorem add_encodeNat (c : Bool) (m n : ℕ) :
    add c (encodeNat m) (encodeNat n) = encodeNat (m + n + c.toNat) := by
  induction hs : m + n using Nat.strong_induction_on generalizing c m n with
  | _ s ih =>
    by_cases h0 : m = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h0
      subst hs
      rw [show encodeNat 0 = [] from rfl, add_nil]
      cases c
      · rfl
      · rw [show 0 + 0 + true.toNat = 1 from rfl, TM2Recursive.encodeNat_eq_cons one_ne_zero]
        rfl
    · have hne : ¬(encodeNat m = [] ∧ encodeNat n = []) := fun h =>
        h0 ⟨encodeNat_eq_nil h.1, encodeNat_eq_nil h.2⟩
      rw [add_cons hne, SSVerify.headD_encodeNat, SSVerify.headD_encodeNat,
        SSVerify.tail_encodeNat, SSVerify.tail_encodeNat,
        ih (m / 2 + n / 2) (by omega) _ _ _ rfl, ← hs,
        TM2Recursive.encodeNat_eq_cons (n := m + n + c.toNat) (by omega)]
      congr 2 <;> cases c <;> rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> simp [h, h', SSVerify.carry] <;>
        omega

-- The adder state: the two remaining summands, the carry and the bits written so far.
private abbrev AddState := List Bool × List Bool × Bool × List Bool

-- One step of the adder.
private def addStep (s : AddState) : AddState :=
  if s.1.isEmpty && s.2.1.isEmpty then
    ([], [], false, if s.2.2.1 then s.2.2.2 ++ [true] else s.2.2.2)
  else
    (s.1.tail, s.2.1.tail, SSVerify.carry (s.1.headD false) (s.2.1.headD false) s.2.2.1,
      s.2.2.2 ++ [s.1.headD false ^^ s.2.1.headD false ^^ s.2.2.1])

private theorem addStep_iterate (k : ℕ) (u p : List Bool) (c : Bool) (out : List Bool)
    (hk : u.length + p.length + 1 ≤ k) :
    (addStep^[k] (u, p, c, out)).2.2.2 = out ++ add c u p := by
  induction k generalizing u p c out with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : u = [] ∧ p = []
    · obtain ⟨rfl, rfl⟩ := h
      have hfix : addStep ([], [], false, out ++ add c [] []) = ([], [], false, out ++ add c [] [])
        := by simp [addStep]
      have hs : addStep ([], [], c, out) = ([], [], false, out ++ add c [] []) := by
        rw [add_nil]
        cases c <;> simp [addStep]
      rw [hs, Function.iterate_fixed hfix]
    · have he : (u.isEmpty && p.isEmpty) = false := by
        cases u <;> cases p <;> simp_all
      have hs : addStep (u, p, c, out) = (u.tail, p.tail,
          SSVerify.carry (u.headD false) (p.headD false) c,
          out ++ [u.headD false ^^ p.headD false ^^ c]) := by
        simp only [addStep, he, Bool.false_eq_true, ↓reduceIte]
      have hl : u.tail.length + p.tail.length + 1 ≤ k := by
        have := length_tail_lt h
        omega
      rw [hs, ih _ _ _ _ hl, add_cons h, List.append_assoc, List.singleton_append]

private theorem length_addStep (s : AddState) :
    (bitEncode (addStep s)).length ≤ (bitEncode s).length + 3 := by
  obtain ⟨u, p, c, out⟩ := s
  have hb := len_bits
  simp only [addStep]
  split_ifs <;> simp only [len_pair, len_bool, hb, List.length_append, List.length_tail,
    List.length_nil, List.length_singleton] <;> omega

private theorem polyAddStep : IsPolyTime addStep := by
  have hU : IsPolyTime (fun s : AddState => s.1) := fst
  have hP : IsPolyTime (fun s : AddState => s.2.1) := snd.comp fst
  have hC : IsPolyTime (fun s : AddState => s.2.2.1) := (snd.comp snd).comp fst
  have hO : IsPolyTime (fun s : AddState => s.2.2.2) := (snd.comp snd).comp snd
  have h1 := hU.comp (headD false)
  have h2 := hP.comp (headD false)
  have hcond := (pair (hU.comp isEmpty) (hP.comp isEmpty)).comp band
  have hcarry := (pair ((pair h1 h2).comp band) ((pair hC ((pair h1 h2).comp bxor)).comp band)).comp
    bor
  have hbit := (pair ((pair h1 h2).comp bxor) hC).comp bxor
  have hdone := pair (const (α := AddState) ([] : List Bool))
    (pair (const (α := AddState) ([] : List Bool)) (pair (const (α := AddState) false)
      (ite hC ((pair hO (const (α := AddState) true)).comp snoc) hO)))
  have hmore := pair (hU.comp tail) (pair (hP.comp tail) (pair hcarry ((pair hO hbit).comp snoc)))
  exact ite hcond hdone hmore

/-- **Addition is polynomial-time.** Addition of two natural numbers, written in binary, is
polynomial-time computable.

Source: derived here. -/
theorem natAdd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have hinit := pair (fst.comp natBits) (pair (snd.comp natBits)
    (pair (const (α := ℕ × ℕ) false) (const (α := ℕ × ℕ) ([] : List Bool))))
  have hO : IsPolyTime (fun s : AddState => s.2.2.2) := (snd.comp snd).comp snd
  refine of_eq (((hinit.comp (polyAddStep.iterate 3 length_addStep)).comp hO).comp bitsNat)
    fun q => ?_
  obtain ⟨m, n⟩ := q
  simp only [Function.comp_apply]
  rw [addStep_iterate, List.nil_append, add_encodeNat, Bool.toNat_false, Nat.add_zero,
    decode_encodeNat]
  simp only [len_pair, len_bool, len_bits]
  omega

/-! ### Lengths, concatenation and powers of two -/

private theorem marks_bits (l : List Bool) :
    marks [false] (bitEncode l) = List.replicate l.length false := by
  rw [bitEncode_bits, marks_frames, List.flatten_replicate_singleton, List.length_map]

/-- **Length is polynomial-time.** The length of a bit string, written in binary, is
polynomial-time computable.

Source: derived here. -/
theorem length : IsPolyTime (fun l : List Bool => l.length) := by
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  refine polyEncoded ((hm.comp polyFramedLength).comp (polyField true false)) fun l => ?_
  rw [Function.comp_apply, Function.comp_apply, marks_bits, List.length_replicate,
    ← List.append_nil (delimit _), field_delimit]
  simp

/-- **Concatenation is polynomial-time.** Concatenation of two bit strings is polynomial-time
computable.

Source: derived here. -/
theorem append : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) :=
  polyEncoded (polyAppend (polyField true false) (polyField false true)) fun p => by
    obtain ⟨x, y⟩ := p
    rw [bitEncode_pair, field_delimit, field_delimit]
    simp [bitEncode_bits]

private theorem encodeNat_mul_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    encodeNat (n * 2 ^ k) = List.replicate k false ++ encodeNat n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : n * 2 ^ (k + 1) ≠ 0 := by positivity
    rw [TM2Recursive.encodeNat_eq_cons hpos, List.replicate_succ, List.cons_append, ← ih]
    congr 2
    · simp [pow_succ, ← mul_assoc]
    · rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ two_pos]

/-- **Shifting by a unary amount is polynomial-time.** The map sending a natural number $n$ and
a bit string $\ell$ to $n \cdot 2^{|\ell|}$ is polynomial-time computable.

Source: derived here. -/
theorem shiftUnary : IsPolyTime (fun p : ℕ × List Bool => p.1 * 2 ^ p.2.length) := by
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  refine polyEncoded (polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst [])
    (polyAppend (polyAfterFrame.comp hm) polyFirstFrame)) fun p => ?_
  obtain ⟨n, l⟩ := p
  rw [bitEncode_pair]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, marks_bits]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.zero_mul]
    rfl
  · have hne : (encodeNat n).isEmpty = false := by
      rw [TM2Recursive.encodeNat_eq_cons hn.ne']
      rfl
    rw [bitEncode_nat, hne, bitEncode_nat, encodeNat_mul_pow hn.ne']
    rfl

/-! ### Halving and rounding -/

-- One halving step: drop a unary digit and halve the number.
private def halfStep (s : List Bool × ℕ) : List Bool × ℕ :=
  if s.1.isEmpty then s else (s.1.tail, s.2 / 2)

private theorem halfStep_iterate (l : List Bool) (n k : ℕ) (hk : l.length ≤ k) :
    halfStep^[k] (l, n) = ([], n / 2 ^ l.length) := by
  induction l generalizing n k with
  | nil =>
    simp only [List.length_nil, pow_zero, Nat.div_one]
    exact Function.iterate_fixed (by simp [halfStep]) k
  | cons b l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hs : halfStep (b :: l, n) = (l, n / 2) := by simp [halfStep]
    rw [hs, ih _ _ (by simpa using hk), Nat.div_div_eq_div_mul, List.length_cons, pow_succ,
      mul_comm]

private theorem length_halfStep (s : List Bool × ℕ) :
    (bitEncode (halfStep s)).length ≤ (bitEncode s).length + 0 := by
  obtain ⟨l, n⟩ := s
  simp only [halfStep]
  split_ifs
  · omega
  · simp only [len_pair, len_bits, bitEncode_nat, List.length_tail,
      ← SSVerify.tail_encodeNat]
    omega

private theorem polyHalfStep : IsPolyTime halfStep :=
  ite (fst.comp isEmpty) (pair fst snd) (pair (fst.comp tail) (snd.comp natHalf))

/-- **Dividing by a unary power of two is polynomial-time.** The map sending a natural number
$n$ and a bit string $\ell$ to $\lfloor n / 2^{|\ell|} \rfloor$ is polynomial-time computable.

Source: derived here. -/
theorem divShiftUnary : IsPolyTime (fun p : ℕ × List Bool => p.1 / 2 ^ p.2.length) := by
  refine of_eq (((pair snd fst).comp (polyHalfStep.iterate 0 length_halfStep)).comp snd)
    fun p => ?_
  obtain ⟨n, l⟩ := p
  simp only [Function.comp_apply]
  rw [halfStep_iterate]
  simp only [len_pair, len_bits]
  omega

/-- **Rounded shifting is polynomial-time.** The map sending a natural number $n$ and a bit
string $\ell$ to $\lfloor (n + 2^{|\ell| - 1}) / 2^{|\ell|} \rfloor$, the quotient of $n$ by
$2^{|\ell|}$ rounded to the nearest integer with halves rounded up when $|\ell| \ge 1$, is
polynomial-time computable.

Source: derived here. -/
theorem roundShiftUnary :
    IsPolyTime (fun p : ℕ × List Bool => (p.1 + 2 ^ (p.2.length - 1)) / 2 ^ p.2.length) := by
  have hpow := (pair (const (α := ℕ × List Bool) 1) (snd.comp tail)).comp shiftUnary
  refine of_eq ((pair ((pair fst hpow).comp natAdd) snd).comp divShiftUnary) fun p => ?_
  simp [List.length_tail]

/-! ### Binary length in unary -/

private theorem scan_ones (x : List Bool) :
    scan (fun (_ : Unit) (_ : Bool) => ((), [true, true, false])) (fun _ => []) () x =
      bitEncode (List.replicate x.length true) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.replicate_succ, scan, ih]
    rfl

/-- **Binary length in unary is polynomial-time.** The map sending a natural number $n$ to the
bit string of $s(n)$ ones, where $s(n)$ is the length of the binary representation of $n$, is
polynomial-time computable.

Source: derived here. -/
theorem sizeUnary : IsPolyTime (fun n : ℕ => List.replicate n.size true) :=
  polyEncoded (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true, true, false])) (fun _ => []) ())
    fun n => by rw [scan_ones, bitEncode_nat, length_encodeNat]

end MetaMathlibExt.ComplexityTheory.PolyTime
