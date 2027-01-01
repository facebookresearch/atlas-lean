/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Ring

/-!
# Computing with binary payloads

Addition reads the target produced by the PARTITION reduction on a two-entry list.
Multiplication uses Horner's rule on the multiplier's bits, most significant first. Starting
with the leading one already processed bounds the growth of the accumulator by two bits per
step. A guard enforces this bound even on arbitrary strings presented to the step function.
Signed integer maps represented as differences of two polynomial-time binary payloads
(`PolySigned`) close under addition, subtraction, multiplication, equality and order tests.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode)
open MetaMathlibExt.Complexity.NPComplete.Partition
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF

private abbrev Bits := List Bool

/-- For polynomial-time bit-string maps `a` and `b`, the canonical binary encoding of the
sum of their decoded natural numbers is polynomial-time, even on noncanonical payloads. -/
public theorem polyEncodeAdd {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (decodeNat (a s) + decodeNat (b s)) := by
  have h := (polyPack ha (hb.comp polyDelimit)).comp
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert h using 2 with s
  have hd : bitDecode (α := List ℕ) (delimit (a s) ++ delimit (b s)) =
      some [decodeNat (a s), decodeNat (b s)] := by
    have he := undelimitBlocks_flatten_delimit [a s, b s]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at he
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he]
    rfl
  simp [Function.comp_def, reduceToSubsetSum, hd, Karp.encodeSS]

private theorem polySelf : IsPolyTime (id : Bits → Bits) :=
  polyFromRaw (f := unframeBits) (polyBlocks [] (fun b => [b]) (fun _ => [])) unframeBits_encode

private def flipStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ (firstFrame s).headD false :: afterFrame s

private theorem flip_run (r t : Bits) (k : ℕ) (hk : r.length ≤ k) :
    afterFrame (flipStep^[k] (delimit r ++ t)) = r.reverse ++ t := by
  induction r generalizing k t with
  | nil =>
    rw [Function.iterate_fixed (f := flipStep) (by simp [flipStep])]
    simp
  | cons b r ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      have he : flipStep (delimit (b :: r) ++ t) = delimit r ++ b :: t := by
        simp [flipStep]
      rw [he, ih _ _ (by simpa using hk)]
      simp

public theorem polyFlip : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hs : IsPolyTime flipStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
      (polyPack (polyFirstFrame.comp polyTail)
        (polyAppend ((polyHead polyFirstFrame).comp polyEncode) polyAfterFrame))
  have hi := hs.iterate 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold flipStep
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_cons, List.length_tail]
      omega
  have h := ((polyPack polySelf (polyConst [])).comp hi).comp polyAfterFrame
  convert h using 1
  funext s
  exact (List.append_nil s.reverse).symm.trans (flip_run s []
    ((bitEncode (delimit s ++ [])).length + 1) (by
      simp [length_bitEncode_bits, length_delimit]; omega)).symm

private def digit (y a : ℕ) (b : Bool) := a + a + if b then y else 0

private def step (s : Bits) : Bits :=
  let r := firstFrame s
  let y := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  if r.isEmpty then s else if decide (decodeNat a < decodeNat y) then s else
    delimit r.tail ++ (delimit y ++ encodeNat (digit (decodeNat y) (decodeNat a) (r.headD false)))

private theorem polyStep : IsPolyTime step := by
  have hy := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have ht := polyEncodeAdd ha ha
  have hd := polyIte (polyHead polyFirstFrame) (polyEncodeAdd ht hy) ht
  have he : IsPolyTime fun s => encodeNat (digit (decodeNat (firstFrame (afterFrame s)))
      (decodeNat (afterFrame (afterFrame s))) ((firstFrame s).headD false)) := by
    convert hd using 2 with s
    simp [digit]
    split <;> simp
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyIte (polyNatLt ha hy) polySelf
      (polyPack (polyFirstFrame.comp polyTail) (polyPack hy he)))

private theorem step_bound (s : Bits) : (step s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_normalizeNat_le (afterFrame (afterFrame s))
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h₃
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · omega
  next h =>
    have hg : ∀ {a y : ℕ}, ¬ a < y → ∀ b, (digit y a b).size ≤ a.size + 2 := by
      intro a y h b
      rw [Nat.size_le, pow_add]
      have := Nat.lt_size_self a
      unfold digit
      split <;> omega
    have := hg h ((firstFrame s).headD false)
    simp only [List.length_append, length_delimit, List.length_tail,
      BinaryNatEncoding.length_encodeNat]
    omega

private def state (r : Bits) (y a : ℕ) := delimit r ++ (delimit (encodeNat y) ++ encodeNat a)

private theorem step_run (r : Bits) (y a k : ℕ) (ha : y ≤ a) (hk : r.length ≤ k) :
    afterFrame (afterFrame (step^[k] (state r y a))) = encodeNat (r.foldl (digit y) a) := by
  induction r generalizing a k with
  | nil =>
    rw [Function.iterate_fixed (f := step) (by simp [state, step])]
    simp [state]
  | cons b r ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have he : step (state (b :: r) y a) = state r y (digit y a b) := by
        simp [step, state, not_lt.mpr ha]
      rw [Function.iterate_succ_apply, he, List.foldl_cons]
      exact ih _ k (by unfold digit; omega) (by simpa using hk)

private theorem digits_mul (n y : ℕ) :
    (if (encodeNat n).isEmpty then 0 else
      (encodeNat n).reverse.tail.foldl (digit y) y) = n * y := by
  have hp (p : PosNum) : (encodePosNum p).reverse.tail.foldl (digit y) y = (p : ℕ) * y := by
    induction p with
    | one => simp [encodePosNum]
    | bit0 p ih | bit1 p ih =>
      have hn : (encodePosNum p).reverse ≠ [] := by simp [encodePosNum_nonempty]
      simp only [encodePosNum, List.reverse_cons, List.tail_append_of_ne_nil hn,
        List.foldl_append, ih, List.foldl_cons, List.foldl_nil, PosNum.cast_bit0,
        PosNum.cast_bit1]
      simp [digit, add_mul]
  unfold encodeNat
  generalize h : (n : Num) = m
  have hm : (m : ℕ) = n := h ▸ Num.to_of_nat n
  rw [← hm]
  cases m with
  | zero => simp [encodeNum]
  | pos p => simpa [encodeNum, encodePosNum_nonempty] using hp p

/-- For polynomial-time bit-string maps `a` and `b`, the canonical binary encoding of the
product of their decoded natural numbers is polynomial-time, even on noncanonical payloads. -/
public theorem polyEncodeMul {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (decodeNat (a s) * decodeNat (b s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hx := ha.comp hn
  have hy := hb.comp hn
  have hi := polyPack ((hx.comp polyFlip).comp polyTail) (polyPack hy hy)
  have hloop := polyStep.iterate 15 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_bound s
    omega
  have h := polyIte (hx.comp polyIsEmpty) (polyConst (encodeNat 0))
    (((hi.comp hloop).comp polyAfterFrame).comp polyAfterFrame)
  convert h using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  rw [← digits_mul]
  split
  · rfl
  · exact (step_run _ _ _ _ le_rfl (by
      simp [length_bitEncode_bits, length_delimit]; omega)).symm

/-- **Polynomial-time difference representation of an integer-valued map.** Write $\mathrm{val}(p)$
for the natural number that the binary decoding of natural numbers assigns to a bit string $p$,
canonical or not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string
has value $0$, and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. A map $z$ from bit strings to $\mathbb{Z}$ admits a
*polynomial-time difference representation* when there exist polynomial-time computable maps $p$ and
$n$ from bit strings to bit strings such that $z(s) = \mathrm{val}(p(s)) - \mathrm{val}(n(s))$ for
every bit string $s$. Polynomial-time computability refers to the canonical bitstring encoding of
bit strings.

Source: derived here. -/
@[expose] public def PolySigned (z : List Bool → ℤ) : Prop :=
  ∃ p n : List Bool → List Bool, IsPolyTime p ∧ IsPolyTime n ∧
    ∀ s, z s = (decodeNat (p s) : ℤ) - decodeNat (n s)

/-- **The zero integer map admits a polynomial-time difference representation.** Write
$\mathrm{val}(p)$ for the natural number that the binary decoding of natural numbers assigns to a
bit string $p$ (empty bit string $0$, and $(p_0, \dots, p_m)$ given value
$\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$).
There exist polynomial-time computable maps $p$ and $n$ from bit strings to bit strings such that
$0 = \mathrm{val}(p(s)) - \mathrm{val}(n(s))$ for every bit string $s$, with respect to the
canonical bitstring encoding of bit strings.

Source: derived here. -/
public theorem PolySigned.zero : PolySigned fun _ => 0 :=
  ⟨fun _ => [], fun _ => [], polyConst [], polyConst [], fun _ => rfl⟩

/-- **A polynomial-time natural-valued map admits a polynomial-time difference representation.**
Write $\mathrm{val}(p)$ for the natural number that the binary decoding of natural numbers assigns
to a bit string $p$, canonical or not. If $f$ is a polynomial-time computable map from bit strings
to bit strings, then the map $s \mapsto \mathrm{val}(f(s)) \in \mathbb{Z}$ admits a
polynomial-time difference representation, with respect to the canonical bitstring encoding of bit
strings.

Source: derived here. -/
public theorem PolySigned.ofNat {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolySigned fun s => (decodeNat (f s) : ℤ) :=
  ⟨f, fun _ => [], hf, polyConst [], fun _ => (sub_zero _).symm⟩

/-- **Sum of polynomial-time difference-represented integer maps.** If $x$ and $y$ are maps from
bit strings to $\mathbb{Z}$ that each admit a polynomial-time difference representation, then so
does $s \mapsto x(s) + y(s)$.

Source: derived here. -/
public theorem PolySigned.add {x y : List Bool → ℤ} (hx : PolySigned x) (hy : PolySigned y) :
    PolySigned fun s => x s + y s := by
  obtain ⟨p, n, hp, hn, ex⟩ := hx
  obtain ⟨q, m, hq, hm, ey⟩ := hy
  refine ⟨_, _, polyEncodeAdd hp hq, polyEncodeAdd hn hm, fun s => ?_⟩
  simp [ex, ey]
  ring

/-- **Difference of polynomial-time difference-represented integer maps.** If $x$ and $y$ are maps
from bit strings to $\mathbb{Z}$ that each admit a polynomial-time difference representation, then
so does $s \mapsto x(s) - y(s)$.

Source: derived here. -/
public theorem PolySigned.sub {x y : List Bool → ℤ} (hx : PolySigned x) (hy : PolySigned y) :
    PolySigned fun s => x s - y s := by
  obtain ⟨p, n, hp, hn, ex⟩ := hx
  obtain ⟨q, m, hq, hm, ey⟩ := hy
  refine ⟨_, _, polyEncodeAdd hp hm, polyEncodeAdd hn hq, fun s => ?_⟩
  simp [ex, ey]
  ring

/-- **Product of polynomial-time difference-represented integer maps.** If $x$ and $y$ are maps
from bit strings to $\mathbb{Z}$ that each admit a polynomial-time difference representation, then
so does $s \mapsto x(s) \cdot y(s)$.

Source: derived here. -/
public theorem PolySigned.mul {x y : List Bool → ℤ} (hx : PolySigned x) (hy : PolySigned y) :
    PolySigned fun s => x s * y s := by
  obtain ⟨p, n, hp, hn, ex⟩ := hx
  obtain ⟨q, m, hq, hm, ey⟩ := hy
  refine ⟨_, _, polyEncodeAdd (polyEncodeMul hp hq) (polyEncodeMul hn hm),
    polyEncodeAdd (polyEncodeMul hp hm) (polyEncodeMul hn hq), fun s => ?_⟩
  simp [ex, ey]
  ring

/-- **Equality of polynomial-time difference-represented integer maps is polynomial-time.** If $x$
and $y$ are maps from bit strings to $\mathbb{Z}$ that each admit a polynomial-time difference
representation, then the test sending a bit string $s$ to $\mathrm{true}$ when $x(s) = y(s)$ and to
$\mathrm{false}$ otherwise is polynomial-time computable, with respect to the canonical bitstring
encodings of bit strings and Booleans.

Source: derived here. -/
public theorem PolySigned.eq {x y : List Bool → ℤ} (hx : PolySigned x) (hy : PolySigned y) :
    IsPolyTime fun s => decide (x s = y s) := by
  obtain ⟨p, n, hp, hn, e⟩ := hx.sub hy
  dsimp only at e
  convert polyNatEq hp hn using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← sub_eq_zero, e s,
    sub_eq_zero, Int.ofNat_inj]

/-- **Strict order on polynomial-time difference-represented integer maps is polynomial-time.** If
$x$ and $y$ are maps from bit strings to $\mathbb{Z}$ that each admit a polynomial-time difference
representation, then the test sending a bit string $s$ to $\mathrm{true}$ when $x(s) < y(s)$ and to
$\mathrm{false}$ otherwise is polynomial-time computable, with respect to the canonical bitstring
encodings of bit strings and Booleans.

Source: derived here. -/
public theorem PolySigned.lt {x y : List Bool → ℤ} (hx : PolySigned x) (hy : PolySigned y) :
    IsPolyTime fun s => decide (x s < y s) := by
  obtain ⟨p, n, hp, hn, e⟩ := hx.sub hy
  dsimp only at e
  convert polyNatLt hp hn using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← sub_lt_zero, e s,
    sub_lt_zero, Int.ofNat_lt]

/-- **Non-strict order on polynomial-time difference-represented integer maps is polynomial-time.**
If $x$ and $y$ are maps from bit strings to $\mathbb{Z}$ that each admit a polynomial-time
difference representation, then the test sending a bit string $s$ to $\mathrm{true}$ when
$x(s) \le y(s)$ and to $\mathrm{false}$ otherwise is polynomial-time computable, with respect to
the canonical bitstring encodings of bit strings and Booleans.

Source: derived here. -/
public theorem PolySigned.le {x y : List Bool → ℤ} (hx : PolySigned x) (hy : PolySigned y) :
    IsPolyTime fun s => decide (x s ≤ y s) := by
  convert polyNotB (hy.lt hx) using 2 with s
  rw [Bool.eq_iff_iff]
  simp

/-- **Signed integer decoded from a raw framed pair of binary naturals.** Write $uv$ for the
concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $w$, let
$\mathrm{first}(w)$ be the payload of the first self-delimiting frame of $w$ and
$\mathrm{after}(w)$ the bits after that frame ($\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$; when $w$ has no complete first frame, $\mathrm{first}(w)$ holds
the payload bits read before $w$ ends and $\mathrm{after}(w)$ is empty). Write $\mathrm{val}(p)$
for the natural number assigned to $p$ by the binary decoding of natural numbers (canonical or
not). Then the signed integer decoded from $w$ is
$\mathrm{val}(\mathrm{first}(w)) - \mathrm{val}(\mathrm{after}(w)) \in \mathbb{Z}$.

Source: derived here. -/
@[expose] public def rawInt (w : List Bool) : ℤ :=
  (decodeNat (firstFrame w) : ℤ) - decodeNat (afterFrame w)

/-- **Decoding a pair of natural numbers gives its integer difference.** Let $\mathrm{first}(w)$
be the payload of the first self-delimiting frame of $w$, $\mathrm{after}(w)$ the bits following
that frame, and $\mathrm{val}$ the binary decoding of natural numbers. If a bit string $w$ decodes
under the canonical pair encoding of $\mathbb{N} \times \mathbb{N}$ to $(a, b)$, then
$\mathrm{val}(\mathrm{first}(w)) - \mathrm{val}(\mathrm{after}(w)) = a - b \in \mathbb{Z}$.

Source: derived here. -/
public theorem rawInt_decode {w : List Bool} {p : ℕ × ℕ} (h : bitDecode w = some p) :
    rawInt w = (p.1 : ℤ) - p.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  change some (decodeNat (firstFrame w)) = some p.1 at h₁
  change some (decodeNat (afterFrame w)) = some p.2 at h₂
  rw [rawInt, Option.some.inj h₁, Option.some.inj h₂]

/-- **Signed integer from a polynomial-time bit-string map admits a polynomial-time difference
representation.** Let $\mathrm{first}(w)$ be the payload of the first self-delimiting frame of $w$,
$\mathrm{after}(w)$ the bits following that frame, and $\mathrm{val}$ the binary decoding of
natural numbers. If $f$ is a polynomial-time computable map from bit strings to bit strings, then
the map $s \mapsto \mathrm{val}(\mathrm{first}(f(s))) - \mathrm{val}(\mathrm{after}(f(s))) \in
\mathbb{Z}$ admits a polynomial-time difference representation, with respect to the canonical
bitstring encoding of bit strings.

Source: derived here. -/
public theorem PolySigned.ofRawInt {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolySigned fun s => rawInt (f s) :=
  ⟨_, _, hf.comp polyFirstFrame, hf.comp polyAfterFrame, fun _ => rfl⟩

end Cslib.Complexity.PolynomialEncoding.FrameLoop
