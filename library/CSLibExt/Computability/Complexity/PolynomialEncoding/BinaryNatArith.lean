/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time binary arithmetic on natural numbers

Natural numbers are encoded in binary, least significant bit first, by Mathlib's
`Computability.encodingNatBool`, and a pair `(a, b)` by `delimit (encodeNat a) ++ encodeNat b`.
For these canonical encodings this module proves that the schoolbook operations are
polynomial-time: addition, truncated subtraction, multiplication, division and remainder (with
Lean's conventions `a / 0 = 0` and `a % 0 = a`), and the comparisons `a ≤ b` and `a < b`. Each
result is stated both for the typed map (`isPolyTime_natAdd`, ...) and as a polynomial-time map on
raw bit strings that sends the encoding of the input to the encoding of the output
(`natAdd_raw`, ...), the form that composes with other raw-string constructions.

Addition is one lockstep scan of the two operands
(`Cslib.Complexity.PolynomialEncoding.BinaryNatArith.polyZipScan`) followed by the removal of
high zero bits. Each comparison is one lockstep scan that outputs the encoding of a truth value,
with no trimming. Truncated subtraction first runs the comparison scan for $a < b$ and outputs the
encoding of $0$ when it holds; otherwise it runs a second lockstep scan, the subtraction, and
removes high zero bits.

Multiplication is shift-and-add and division is long division; each is a bounded iteration
(`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) of a step built from scans. In each state
one register has fixed width (the accumulator for multiplication, the remainder for division),
and the others change by one bit per step: in multiplication the shifted multiplicand grows and
the remaining multiplier shrinks; in division the shifted divisor and the counter shrink and the
quotient grows. Every step therefore lengthens the state by at most a constant: three bits for
multiplication and four for division. The iteration count is padded to the length of the encoded
initial state plus one. Only the first steps change the state, one per bit of the multiplier, or
one per bit of the dividend plus one; once the multiplier or the counter is empty, the remaining
iterations leave the state unchanged.

Source: derived here; the algorithms are the schoolbook ones, and their correctness and running
time bounds are proved in this module.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.BinaryNatArith

open MetaMathlibExt MetaMathlibExt.BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons bitsVal_nil
  bitsVal_cons bitsVal_lt encodeNat_eq_nil_iff)
open Cslib.Complexity.PolynomialEncoding.ZipXor (splitDelim scan_const_eq_flatMap)

/-! ### Values of bit strings -/

private theorem bitsVal_replicate_append (k : ℕ) (l : List Bool) :
    bitsVal (List.replicate k false ++ l) = 2 ^ k * bitsVal l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, bitsVal_cons, ih, pow_succ]
    simp
    ring

private theorem bitsVal_replicate (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  simpa [bitsVal_nil] using bitsVal_replicate_append k []

private theorem bitsVal_append_replicate (k : ℕ) (l : List Bool) :
    bitsVal (l ++ List.replicate k false) = bitsVal l := by
  induction l with
  | nil => simp [bitsVal_replicate, bitsVal_nil]
  | cons b l ih => simp [bitsVal_cons, ih]

private theorem bitEncode_natPair (a b : ℕ) :
    bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl

/-! ### Removing high zero bits -/

-- Removing high zero bits: a bit string with its trailing `false` bits removed.
private def trimZeros : List Bool → List Bool
  | [] => []
  | b :: l => if b = false ∧ trimZeros l = [] then [] else b :: trimZeros l

private theorem trimZeros_eq (l : List Bool) : trimZeros l = encodeNat (bitsVal l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [trimZeros, ih, encodeNat_eq_nil_iff, bitsVal_cons]
    by_cases h : b = false ∧ bitsVal l = 0
    · obtain ⟨rfl, h0⟩ := h
      simp [h0, MetaMathlibExt.TM2Recursive.encodeNat_zero]
    · have hne : b.toNat + 2 * bitsVal l ≠ 0 := by cases b <;> simp_all
      have h1 : decide ((b.toNat + 2 * bitsVal l) % 2 = 1) = b := by
        cases b <;> simp [Nat.add_mod]
      have h2 : (b.toNat + 2 * bitsVal l) / 2 = bitsVal l := by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      simp only [eq_false h, ↓reduceIte]
      rw [encodeNat_eq_cons hne, h1, h2]

-- Drop leading `false` bits; in state `true` copy every bit.
private def dropStep (q b : Bool) : Bool × List Bool := if q || b then (true, [b]) else (false, [])

private theorem scan_dropStep_true (l : List Bool) : scan dropStep (fun _ => []) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, dropStep, ih]

private theorem scan_dropStep_append (l₁ l₂ : List Bool) :
    scan dropStep (fun _ => []) false (l₁ ++ l₂) =
      if scan dropStep (fun _ => []) false l₁ = [] then scan dropStep (fun _ => []) false l₂
      else scan dropStep (fun _ => []) false l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp [scan]
  | cons c l₁ ih =>
    cases c
    · simpa [scan, dropStep] using ih
    · simp [scan, dropStep, scan_dropStep_true]

-- Removing high zero bits on raw strings: reverse, drop leading zeros, reverse.
private def trimRaw (l : List Bool) : List Bool :=
  (scan dropStep (fun _ => []) false l.reverse).reverse

private theorem trimRaw_eq (l : List Bool) : trimRaw l = encodeNat (bitsVal l) := by
  rw [← trimZeros_eq]
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [trimRaw] at ih ⊢
    rw [List.reverse_cons, scan_dropStep_append, trimZeros]
    have hl : scan dropStep (fun _ => []) false l.reverse = [] ↔ trimZeros l = [] := by
      rw [← ih, List.reverse_eq_nil_iff]
    by_cases h : trimZeros l = []
    · simp only [eq_true (hl.2 h), ↓reduceIte]
      cases b <;> simp [scan, dropStep, h]
    · simp only [eq_false (fun h' => h (hl.1 h')),
        eq_false (show ¬(b = false ∧ trimZeros l = []) by tauto), ↓reduceIte]
      rw [List.reverse_append, ih]
      rfl

private theorem polyTrimRaw : IsPolyTime trimRaw :=
  (isPolyTime_reverse.comp (polyScan dropStep (fun _ => []) false)).comp isPolyTime_reverse

/-! ### The lockstep scans -/

-- A lockstep scan applied to a raw pair `delimit a ++ b`.
private def zr {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
    (finish : Q → List Bool) (q : Q) (x : List Bool) : List Bool :=
  zipScan step finish q (splitDelim x).1 (splitDelim x).2

private theorem zr_delimit {Q : Type} (step : Q → Option Bool → Option Bool → Q × List Bool)
    (finish : Q → List Bool) (q : Q) (a b : List Bool) :
    zr step finish q (delimit a ++ b) = zipScan step finish q a b := by
  simp [zr]

private theorem polyZr {Q : Type} [Finite Q]
    (step : Q → Option Bool → Option Bool → Q × List Bool) (finish : Q → List Bool) (q : Q) :
    IsPolyTime (zr step finish q) :=
  polyZipScan step finish q

-- Full addition with carry `c`.
private def addStep (c : Bool) (oa ob : Option Bool) : Bool × List Bool :=
  let x := oa.getD false
  let y := ob.getD false
  ((x && y) || (x && c) || (y && c), [xor (xor x y) c])

private def addFin (c : Bool) : List Bool := if c then [true] else []

private theorem bitsVal_addRight (c : Bool) (b : List Bool) :
    bitsVal (zipScanRight addStep addFin c b) = bitsVal b + c.toNat := by
  induction b generalizing c with
  | nil => cases c <;> rfl
  | cons y b ih =>
    simp only [zipScanRight, List.singleton_append, addStep, bitsVal_cons, ih]
    cases y <;> cases c <;> simp <;> omega

private theorem bitsVal_add (c : Bool) :
    ∀ a b : List Bool, bitsVal (zipScan addStep addFin c a b) = bitsVal a + bitsVal b + c.toNat
  | [], b => by simp [zipScan, bitsVal_addRight, bitsVal_nil]
  | x :: a, [] => by
    have ih := bitsVal_add (addStep c (some x) none).1 a []
    simp only [zipScan, List.singleton_append, addStep, bitsVal_cons, bitsVal_nil] at ih ⊢
    rw [ih]
    cases x <;> cases c <;> simp <;> omega
  | x :: a, y :: b => by
    have ih := bitsVal_add (addStep c (some x) (some y)).1 a b
    simp only [zipScan, List.singleton_append, addStep, bitsVal_cons] at ih ⊢
    rw [ih]
    cases x <;> cases y <;> cases c <;> simp <;> omega

-- `(o + 2 z) mod 2^(n+1) = o + 2 (z mod 2^n)` for a bit `o`.
private theorem int_bit_emod (o z : ℤ) (n : ℕ) (ho : 0 ≤ o ∧ o ≤ 1) :
    (o + 2 * z) % 2 ^ (n + 1) = o + 2 * (z % 2 ^ n) := by
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  have h1 : z = z % 2 ^ n + 2 ^ n * (z / 2 ^ n) := by
    rw [Int.emod_def]
    ring
  have h2 := Int.emod_nonneg z hN.ne'
  have h3 := Int.emod_lt_of_pos z hN
  rw [pow_succ]
  generalize (2 : ℤ) ^ n = N at *
  have : o + 2 * z = (o + 2 * (z % N)) + (N * 2) * (z / N) := by
    conv_lhs => rw [h1]
    ring
  rw [this, Int.add_mul_emod_self_left]
  generalize z % N = r at *
  exact Int.emod_eq_of_lt (by omega) (by omega)

-- Addition truncated to the length of the first string.
private def addTStep (c : Bool) : Option Bool → Option Bool → Bool × List Bool
  | some x, ob => addStep c (some x) ob
  | none, _ => (c, [])

-- Subtraction with borrow `c`, truncated to the length of the first string.
private def subTStep (c : Bool) : Option Bool → Option Bool → Bool × List Bool
  | some x, ob =>
    let y := ob.getD false
    ((!x && (y || c)) || (x && y && c), [xor (xor x y) c])
  | none, _ => (c, [])

private def nilFin (_ : Bool) : List Bool := []

private theorem zipScanRight_trunc (st : Bool → Option Bool → Option Bool → Bool × List Bool)
    (hst : ∀ c ob, st c none ob = (c, [])) (c : Bool) (b : List Bool) :
    zipScanRight st nilFin c b = [] := by
  induction b generalizing c with
  | nil => rfl
  | cons y b ih => simp [zipScanRight, hst, ih]

private theorem length_zipScan_trunc (st : Bool → Option Bool → Option Bool → Bool × List Bool)
    (hst : ∀ c ob, st c none ob = (c, [])) (hs : ∀ c x ob, (st c (some x) ob).2.length = 1) :
    ∀ (c : Bool) (a b : List Bool), (zipScan st nilFin c a b).length = a.length
  | c, [], b => by simp [zipScan, zipScanRight_trunc st hst]
  | c, x :: a, [] => by
    simp only [zipScan, List.length_append, hs, length_zipScan_trunc st hst hs _ a [],
      List.length_cons]
    omega
  | c, x :: a, y :: b => by
    simp only [zipScan, List.length_append, hs, length_zipScan_trunc st hst hs _ a b,
      List.length_cons]
    omega

private theorem length_addT (c : Bool) (a b : List Bool) :
    (zipScan addTStep nilFin c a b).length = a.length :=
  length_zipScan_trunc addTStep (fun _ _ => rfl) (fun _ _ _ => rfl) c a b

private theorem length_subT (c : Bool) (a b : List Bool) :
    (zipScan subTStep nilFin c a b).length = a.length :=
  length_zipScan_trunc subTStep (fun _ _ => rfl) (fun _ _ _ => rfl) c a b

-- A truncated scan whose step satisfies `x + s y + s c = o + 2 s c'` computes
-- `a + s b + s c` modulo `2 ^ |a|`.
private theorem bitsVal_trunc (st : Bool → Option Bool → Option Bool → Bool × List Bool) (s : ℤ)
    (hst : ∀ c ob, st c none ob = (c, []))
    (hs : ∀ c x ob, (st c (some x) ob).2 = [(st c (some x) ob).2.headD false] ∧
      (x.toNat : ℤ) + s * (ob.getD false).toNat + s * c.toNat =
        ((st c (some x) ob).2.headD false).toNat + 2 * s * (st c (some x) ob).1.toNat) :
    ∀ (c : Bool) (a b : List Bool), (bitsVal (zipScan st nilFin c a b) : ℤ) =
      ((bitsVal a : ℤ) + s * bitsVal b + s * c.toNat) % 2 ^ a.length
  | c, [], b => by simp [zipScan, zipScanRight_trunc st hst, bitsVal_nil]
  | c, x :: a, [] => by
    have ih := bitsVal_trunc st s hst hs (st c (some x) none).1 a []
    obtain ⟨h1, h2⟩ := hs c x none
    rw [zipScan, h1, List.singleton_append, bitsVal_cons]
    push_cast
    rw [ih, List.length_cons, ← int_bit_emod _ _ _ ⟨by positivity, by
      cases (st c (some x) none).2.headD false <;> simp⟩, bitsVal_cons]
    simp only [bitsVal_nil, Option.getD_none, Bool.toNat_false, Nat.cast_zero, mul_zero,
      add_zero] at h2 ⊢
    congr 1
    push_cast
    linear_combination -h2
  | c, x :: a, y :: b => by
    have ih := bitsVal_trunc st s hst hs (st c (some x) (some y)).1 a b
    obtain ⟨h1, h2⟩ := hs c x (some y)
    rw [zipScan, h1, List.singleton_append, bitsVal_cons]
    push_cast
    rw [ih, List.length_cons, ← int_bit_emod _ _ _ ⟨by positivity, by
      cases (st c (some x) (some y)).2.headD false <;> simp⟩, bitsVal_cons, bitsVal_cons]
    simp only [Option.getD_some] at h2
    congr 1
    push_cast
    linear_combination -h2

private theorem bitsVal_addT_of_lt (a b : List Bool) (h : bitsVal a + bitsVal b < 2 ^ a.length) :
    bitsVal (zipScan addTStep nilFin false a b) = bitsVal a + bitsVal b := by
  have := bitsVal_trunc addTStep 1 (fun _ _ => rfl) (by decide) false a b
  rw [Int.emod_eq_of_lt (by positivity) (by simpa using (by exact_mod_cast h :
    ((bitsVal a + bitsVal b : ℕ) : ℤ) < ((2 ^ a.length : ℕ) : ℤ)))] at this
  simp at this
  omega

private theorem bitsVal_subT_of_le (a b : List Bool) (h : bitsVal b ≤ bitsVal a) :
    bitsVal (zipScan subTStep nilFin false a b) = bitsVal a - bitsVal b := by
  have hlt := bitsVal_lt a
  have := bitsVal_trunc subTStep (-1) (fun _ _ => rfl) (by decide) false a b
  rw [Int.emod_eq_of_lt (by simp; omega) (by
    have : ((bitsVal a : ℕ) : ℤ) < ((2 ^ a.length : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this
    simp
    omega)] at this
  simp at this
  omega

-- Comparison: the state is the answer for the bits read so far, compared from the low end.
private def cmpStep (c : Bool) (oa ob : Option Bool) : Bool × List Bool :=
  (if oa.getD false == ob.getD false then c else ob.getD false, [])

private def cmpFin (c : Bool) : List Bool := [c]

private theorem cmpRight (c : Bool) (b : List Bool) :
    zipScanRight cmpStep cmpFin c b =
      [if 0 = bitsVal b then c else decide (0 < bitsVal b)] := by
  induction b generalizing c with
  | nil => simp [zipScanRight, cmpFin, bitsVal_nil]
  | cons y b ih =>
    have h := cmp_bit false y 0 (bitsVal b) c
    simp only [Bool.toNat_false, mul_zero, add_zero] at h
    rw [zipScanRight, ih, bitsVal_cons]
    simpa [cmpStep] using congrArg (fun t => [t]) h

private theorem cmp_eq :
    ∀ (c : Bool) (a b : List Bool), zipScan cmpStep cmpFin c a b =
      [if bitsVal a = bitsVal b then c else decide (bitsVal a < bitsVal b)]
  | c, [], b => by rw [zipScan, cmpRight, bitsVal_nil]
  | c, x :: a, [] => by
    have h := cmp_bit x false (bitsVal a) 0 c
    simp only [Bool.toNat_false, mul_zero, add_zero] at h
    rw [zipScan, cmp_eq, bitsVal_cons, bitsVal_nil]
    simpa [cmpStep, bitsVal_nil] using congrArg (fun t => [t]) h
  | c, x :: a, y :: b => by
    have h := cmp_bit x y (bitsVal a) (bitsVal b) c
    rw [zipScan, cmp_eq, bitsVal_cons, bitsVal_cons]
    simpa [cmpStep] using congrArg (fun t => [t]) h

/-! ### Raw maps and typed maps -/

private theorem of_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {g : α → β}
    (h : ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ a, F (bitEncode a) = bitEncode (g a)) :
    IsPolyTime g := by
  obtain ⟨F, hF, he⟩ := h
  exact polyEncoded hF he

private theorem isPolyTime_idRaw : IsPolyTime (fun s : List Bool => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

/-! ### Addition, comparison and subtraction -/

/-- **Binary addition on raw strings.** There is a polynomial-time map on bit strings that sends
the canonical encoding of every pair $(a, b)$ of natural numbers to the canonical encoding of
$a + b$.

Source: derived here. -/
theorem natAdd_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (p.1 + p.2) := by
  refine ⟨fun x => trimRaw (zr addStep addFin false x), (polyZr _ _ _).comp polyTrimRaw,
    fun ⟨a, b⟩ => ?_⟩
  simp [bitEncode_natPair, zr_delimit, trimRaw_eq, bitsVal_add, bitsVal_encodeNat]

/-- **Binary addition is polynomial-time.** The map $(a, b) \mapsto a + b$ on pairs of natural
numbers is polynomial-time computable for the binary encodings.

Source: derived here. -/
theorem isPolyTime_natAdd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := of_raw natAdd_raw

/-- **Binary comparison on raw strings.** There is a polynomial-time map on bit strings that
sends the canonical encoding of every pair $(a, b)$ of natural numbers to the encoding of the
truth value of $a \le b$.

Source: derived here. -/
theorem natLe_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (decide (p.1 ≤ p.2)) := by
  refine ⟨zr cmpStep cmpFin true, polyZr _ _ _, fun ⟨a, b⟩ => ?_⟩
  simp only [bitEncode_natPair, zr_delimit, cmp_eq, bitsVal_encodeNat]
  change _ = [_]
  by_cases h : a = b
  · simp [h]
  · simp [h, Nat.lt_iff_le_and_ne]

/-- **Binary comparison is polynomial-time.** The test $(a, b) \mapsto [a \le b]$ on pairs of
natural numbers is polynomial-time computable for the binary encodings.

Source: derived here. -/
theorem isPolyTime_natLe : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := of_raw natLe_raw

/-- **Strict binary comparison on raw strings.** There is a polynomial-time map on bit strings
that sends the canonical encoding of every pair $(a, b)$ of natural numbers to the encoding of
the truth value of $a < b$.

Source: derived here. -/
theorem natLt_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (decide (p.1 < p.2)) := by
  refine ⟨zr cmpStep cmpFin false, polyZr _ _ _, fun ⟨a, b⟩ => ?_⟩
  simp only [bitEncode_natPair, zr_delimit, cmp_eq, bitsVal_encodeNat]
  change _ = [_]
  by_cases h : a = b <;> simp [h]

/-- **Strict binary comparison is polynomial-time.** The test $(a, b) \mapsto [a < b]$ on pairs
of natural numbers is polynomial-time computable for the binary encodings.

Source: derived here. -/
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := of_raw natLt_raw

/-- **Truncated binary subtraction on raw strings.** There is a polynomial-time map on bit
strings that sends the canonical encoding of every pair $(a, b)$ of natural numbers to the
canonical encoding of $a \mathbin{\dot -} b$, which is $a - b$ if $b \le a$ and $0$ otherwise.

Source: derived here. -/
theorem natSub_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (p.1 - p.2) := by
  refine ⟨fun x => if (zr cmpStep cmpFin false x).headD false then []
      else trimRaw (zr subTStep nilFin false x),
    polyIte (polyHead (polyZr _ _ _)) (polyConst []) ((polyZr _ _ _).comp polyTrimRaw),
    fun ⟨a, b⟩ => ?_⟩
  simp only [bitEncode_natPair, zr_delimit, cmp_eq, bitsVal_encodeNat, List.headD_cons,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  by_cases h : a < b
  · simp [h.ne, h, Nat.sub_eq_zero_of_le h.le, MetaMathlibExt.TM2Recursive.encodeNat_zero]
  · have hb : bitsVal (encodeNat b) ≤ bitsVal (encodeNat a) := by
      rw [bitsVal_encodeNat, bitsVal_encodeNat]
      omega
    simp only [h, decide_false, ite_self, Bool.false_eq_true, ↓reduceIte, trimRaw_eq,
      bitsVal_subT_of_le _ _ hb, bitsVal_encodeNat]

/-- **Truncated binary subtraction is polynomial-time.** The map
$(a, b) \mapsto a \mathbin{\dot -} b$ on pairs of natural numbers, which is $a - b$ if $b \le a$
and $0$ otherwise, is polynomial-time computable for the binary encodings.

Source: derived here. -/
theorem isPolyTime_natSub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := of_raw natSub_raw

/-! ### Multiplication -/

-- As many zeros as the input has bits.
private def zeros : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()

private theorem zeros_eq (l : List Bool) : zeros l = List.replicate l.length false := by
  rw [show zeros l = l.flatMap fun _ => [false] from scan_const_eq_flatMap _ l]
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih, List.replicate_succ]

private theorem polyZeros : IsPolyTime zeros := polyScan _ _ _

-- One shift-and-add step on the state `delimit acc ++ delimit A ++ B`, where `acc` has fixed
-- width: if `B` is nonempty, add `A` to `acc` when the low bit of `B` is set, double `A` and
-- halve `B`.
private def mulStep (s : List Bool) : List Bool :=
  if (afterFrame (afterFrame s)).isEmpty then s else
    delimit (if (afterFrame (afterFrame s)).headD false then
        zr addTStep nilFin false (delimit (firstFrame s) ++ firstFrame (afterFrame s))
      else firstFrame s) ++
      (delimit ([false] ++ firstFrame (afterFrame s)) ++ (afterFrame (afterFrame s)).tail)

private theorem polyMulStep : IsPolyTime mulStep := by
  have hA : IsPolyTime (fun s => firstFrame (afterFrame s)) := polyAfterFrame.comp polyFirstFrame
  have hB : IsPolyTime (fun s => afterFrame (afterFrame s)) := polyAfterFrame.comp polyAfterFrame
  have hS : IsPolyTime (fun s =>
      zr addTStep nilFin false (delimit (firstFrame s) ++ firstFrame (afterFrame s))) :=
    (polyPack polyFirstFrame hA).comp (polyZr addTStep nilFin false)
  exact polyIte (hB.comp polyIsEmpty) isPolyTime_idRaw
    (polyPack (polyIte (polyHead hB) hS polyFirstFrame)
      (polyPack (polyAppend (polyConst [false]) hA) (hB.comp polyTail)))

private theorem length_mulStep (s : List Bool) : (mulStep s).length ≤ s.length + 3 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  unfold mulStep
  split_ifs with hE hH
  · omega
  · have : afterFrame (afterFrame s) ≠ [] := by simpa using hE
    have := List.length_pos_of_ne_nil this
    simp only [List.length_append, length_delimit, zr_delimit, length_addT, List.length_tail,
      List.length_cons, List.length_nil]
    omega
  · have : afterFrame (afterFrame s) ≠ [] := by simpa using hE
    have := List.length_pos_of_ne_nil this
    simp only [List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega

private theorem drop_cons_of_lt (l : List Bool) (k : ℕ) (hk : k < l.length) :
    ∃ h, l.drop k = h :: l.drop (k + 1) := by
  cases hd : l.drop k with
  | nil =>
    rw [List.drop_eq_nil_iff] at hd
    omega
  | cons h t =>
    refine ⟨h, ?_⟩
    rw [← List.tail_drop, hd]
    rfl

private theorem mulStep_iter (la lb : List Bool) (W : ℕ) (hW : la.length + lb.length ≤ W) :
    ∀ k ≤ lb.length, ∃ acc : List Bool, acc.length = W ∧
      mulStep^[k] (delimit (List.replicate W false) ++ (delimit la ++ lb)) =
        delimit acc ++ (delimit (List.replicate k false ++ la) ++ lb.drop k) ∧
      bitsVal acc + 2 ^ k * bitsVal la * bitsVal (lb.drop k) = bitsVal la * bitsVal lb := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨List.replicate W false, by simp, by simp, by simp [bitsVal_replicate]⟩
  | succ k ih =>
    intro hk
    obtain ⟨acc, hl, hs, hv⟩ := ih (by omega)
    obtain ⟨h, hd⟩ := drop_cons_of_lt lb k (by omega)
    rw [hd, bitsVal_cons] at hv
    have hlt : bitsVal la * bitsVal lb < 2 ^ W :=
      calc bitsVal la * bitsVal lb < 2 ^ la.length * 2 ^ lb.length :=
            Nat.mul_lt_mul'' (bitsVal_lt la) (bitsVal_lt lb)
        _ = 2 ^ (la.length + lb.length) := (pow_add _ _ _).symm
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    rw [Function.iterate_succ_apply', hs, hd]
    simp only [mulStep, afterFrame_delimit, firstFrame_delimit, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    have hA : [false] ++ (List.replicate k false ++ la) = List.replicate (k + 1) false ++ la := by
      simp [List.replicate_succ]
    rw [hA]
    cases h <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine ⟨acc, hl, rfl, ?_⟩
      rw [pow_succ]
      simp only [Bool.toNat_false, zero_add] at hv
      linarith
    · refine ⟨_, by rw [zr_delimit, length_addT, hl], rfl, ?_⟩
      have hsum : bitsVal acc + bitsVal (List.replicate k false ++ la) < 2 ^ acc.length := by
        rw [bitsVal_replicate_append, hl]
        simp only [Bool.toNat_true] at hv
        have : 2 ^ k * bitsVal la ≤ 2 ^ k * bitsVal la * (1 + 2 * bitsVal (lb.drop (k + 1))) :=
          Nat.le_mul_of_pos_right _ (by omega)
        linarith
      rw [zr_delimit, bitsVal_addT_of_lt _ _ hsum, bitsVal_replicate_append, pow_succ]
      simp only [Bool.toNat_true] at hv
      linarith

-- The product of the pair encoded by `x`.
private def natMulRaw (x : List Bool) : List Bool :=
  trimRaw (firstFrame
    (mulStep^[(bitEncode (delimit (zeros x) ++ x)).length + 1] (delimit (zeros x) ++ x)))

private theorem polyNatMulRaw : IsPolyTime natMulRaw := by
  have hc : ∀ s, (bitEncode (mulStep s)).length ≤ (bitEncode s).length + 9 := fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_mulStep s
    omega
  exact ((polyPack polyZeros isPolyTime_idRaw).comp (IsPolyTime.iterate polyMulStep 9 hc)).comp
    (polyFirstFrame.comp polyTrimRaw)

private theorem natMulRaw_spec (a b : ℕ) :
    natMulRaw (delimit (encodeNat a) ++ encodeNat b) = encodeNat (a * b) := by
  set la := encodeNat a
  set lb := encodeNat b
  set x := delimit la ++ lb with hx
  have hW : la.length + lb.length ≤ x.length := by simp [hx]; omega
  obtain ⟨acc, -, hs, hv⟩ := mulStep_iter la lb x.length hW lb.length le_rfl
  simp only [List.drop_length, bitsVal_nil, mul_zero, add_zero] at hs hv
  have hfix : mulStep (delimit acc ++ (delimit (List.replicate lb.length false ++ la) ++ [])) =
      delimit acc ++ (delimit (List.replicate lb.length false ++ la) ++ []) := by
    simp only [mulStep, afterFrame_delimit, List.isEmpty_nil, ↓reduceIte]
  unfold natMulRaw
  rw [zeros_eq]
  set n := (bitEncode (delimit (List.replicate x.length false) ++ x)).length + 1 with hn
  have hn' : lb.length ≤ n := by
    rw [hn, length_bitEncode_bits]
    simp [hx]
    omega
  rw [show n = (n - lb.length) + lb.length by omega, Function.iterate_add_apply, hs,
    Function.iterate_fixed hfix, firstFrame_delimit, trimRaw_eq, hv, bitsVal_encodeNat,
    bitsVal_encodeNat]

/-- **Binary multiplication on raw strings.** There is a polynomial-time map on bit strings that
sends the canonical encoding of every pair $(a, b)$ of natural numbers to the canonical encoding
of $a b$.

Source: derived here. -/
theorem natMul_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (p.1 * p.2) :=
  ⟨natMulRaw, polyNatMulRaw, fun ⟨a, b⟩ => natMulRaw_spec a b⟩

/-- **Binary multiplication is polynomial-time.** The map $(a, b) \mapsto a b$ on pairs of
natural numbers is polynomial-time computable for the binary encodings. The shift-and-add
machine iterates a step that lengthens the state by at most a constant, as many times as the
encoded initial state is long plus one; only the first iterations, one per bit of $b$, change
the state, and the later ones leave it unchanged.

Source: derived here. -/
theorem isPolyTime_natMul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := of_raw natMul_raw

/-! ### Division and remainder -/

private theorem mod_two_mul (a M : ℕ) (hM : 0 < M) :
    a % M = if M ≤ a % (2 * M) then a % (2 * M) - M else a % (2 * M) := by
  have h1 : a % (2 * M) % M = a % M := by
    rw [mul_comm]
    exact Nat.mod_mul_right_mod a M 2
  have h2 : a % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
  rw [← h1]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem div_two_mul (a M : ℕ) (hM : 0 < M) :
    a / M = 2 * (a / (2 * M)) + (if M ≤ a % (2 * M) then 1 else 0) := by
  have h := Nat.div_add_mod a (2 * M)
  have h2 : a % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
  set q := a / (2 * M)
  set r := a % (2 * M)
  rw [← h, show 2 * M * q + r = r + M * (2 * q) by ring, Nat.add_mul_div_left _ _ hM]
  split_ifs with hr
  · rw [Nat.div_eq_of_lt_le (show 1 * M ≤ r by omega) (show r < (1 + 1) * M by omega)]
    ring
  · rw [Nat.div_eq_of_lt (by omega)]
    ring

-- One long-division step on the state `delimit rem ++ delimit D ++ delimit Q ++ C`: while the
-- counter `C` is nonempty, compare `D ≤ rem`; if so subtract `D` from `rem` (fixed width); push
-- the comparison bit onto the quotient `Q`, halve `D` and shorten `C`.
private def divStep (s : List Bool) : List Bool :=
  if (afterFrame (afterFrame (afterFrame s))).isEmpty then s else
    delimit (if (zr cmpStep cmpFin true
          (delimit (firstFrame (afterFrame s)) ++ firstFrame s)).headD false then
        zr subTStep nilFin false (delimit (firstFrame s) ++ firstFrame (afterFrame s))
      else firstFrame s) ++
    (delimit (firstFrame (afterFrame s)).tail ++
      (delimit ([(zr cmpStep cmpFin true
          (delimit (firstFrame (afterFrame s)) ++ firstFrame s)).headD false] ++
        firstFrame (afterFrame (afterFrame s))) ++
      (afterFrame (afterFrame (afterFrame s))).tail))

private theorem polyDivStep : IsPolyTime divStep := by
  have hD : IsPolyTime (fun s => firstFrame (afterFrame s)) := polyAfterFrame.comp polyFirstFrame
  have hQ : IsPolyTime (fun s => firstFrame (afterFrame (afterFrame s))) :=
    (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hC : IsPolyTime (fun s => afterFrame (afterFrame (afterFrame s))) :=
    (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hGe : IsPolyTime (fun s => (zr cmpStep cmpFin true
      (delimit (firstFrame (afterFrame s)) ++ firstFrame s)).headD false) :=
    polyHead ((polyPack hD polyFirstFrame).comp (polyZr cmpStep cmpFin true))
  have hSub : IsPolyTime (fun s =>
      zr subTStep nilFin false (delimit (firstFrame s) ++ firstFrame (afterFrame s))) :=
    (polyPack polyFirstFrame hD).comp (polyZr subTStep nilFin false)
  exact polyIte (hC.comp polyIsEmpty) isPolyTime_idRaw
    (polyPack (polyIte hGe hSub polyFirstFrame)
      (polyPack (hD.comp polyTail)
        (polyPack (polyAppend (hGe.comp isPolyTime_singleton) hQ) (hC.comp polyTail))))

private theorem length_divStep (s : List Bool) : (divStep s).length ≤ s.length + 4 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  unfold divStep
  split_ifs with hE hG
  · omega
  · have : afterFrame (afterFrame (afterFrame s)) ≠ [] := by simpa using hE
    have := List.length_pos_of_ne_nil this
    simp only [List.length_append, length_delimit, zr_delimit, length_subT, List.length_tail,
      List.length_cons, List.length_nil]
    omega
  · have : afterFrame (afterFrame (afterFrame s)) ≠ [] := by simpa using hE
    have := List.length_pos_of_ne_nil this
    simp only [List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega

private theorem divStep_iter (la ld : List Bool) (hd : 0 < bitsVal ld) :
    ∀ j ≤ la.length + 1, ∃ rem Q : List Bool, rem.length = la.length + ld.length ∧
      divStep^[j] (delimit (la ++ List.replicate ld.length false) ++
        (delimit (List.replicate la.length false ++ ld) ++ (delimit [] ++ (true :: la)))) =
        delimit rem ++ (delimit ((List.replicate la.length false ++ ld).drop j) ++
          (delimit Q ++ (true :: la).drop j)) ∧
      bitsVal rem = bitsVal la % (bitsVal ld * 2 ^ (la.length + 1 - j)) ∧
      bitsVal Q = bitsVal la / (bitsVal ld * 2 ^ (la.length + 1 - j)) := by
  have ha := bitsVal_lt la
  intro j
  induction j with
  | zero =>
    intro _
    have hlt : bitsVal la < bitsVal ld * 2 ^ (la.length + 1 - 0) := by
      rw [Nat.sub_zero, pow_succ]
      nlinarith
    refine ⟨la ++ List.replicate ld.length false, [], by simp, by simp, ?_, ?_⟩
    · rw [bitsVal_append_replicate, Nat.mod_eq_of_lt hlt]
    · rw [Nat.div_eq_of_lt hlt]
      rfl
  | succ j ih =>
    intro hj
    obtain ⟨rem, Q, hl, hs, hr, hq⟩ := ih (by omega)
    obtain ⟨c0, hc⟩ := drop_cons_of_lt (true :: la) j (by simp; omega)
    have hD : (List.replicate la.length false ++ ld).drop j =
        List.replicate (la.length - j) false ++ ld := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
    have hDt : (List.replicate (la.length - j) false ++ ld).tail =
        (List.replicate la.length false ++ ld).drop (j + 1) := by
      rw [← hD, List.tail_drop]
    set M := bitsVal ld * 2 ^ (la.length - j) with hM
    have hMpos : 0 < M := by positivity
    have h2M : bitsVal ld * 2 ^ (la.length + 1 - j) = 2 * M := by
      rw [hM, show la.length + 1 - j = (la.length - j) + 1 by omega, pow_succ]
      ring
    have hDv : bitsVal (List.replicate (la.length - j) false ++ ld) = M := by
      rw [bitsVal_replicate_append, hM, mul_comm]
    rw [h2M] at hr hq
    have hsub : la.length + 1 - (j + 1) = la.length - j := by omega
    rw [Function.iterate_succ_apply', hs, hD, hc]
    simp only [divStep, afterFrame_delimit, firstFrame_delimit, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, zr_delimit, cmp_eq, List.headD_cons, hDv,
      hr, hDt, hsub]
    generalize hR : bitsVal la % (2 * M) = R at hr ⊢
    by_cases hge : M ≤ R
    · have hgeb : (if M = R then true else decide (M < R)) = true := by
        by_cases he : M = R
        · simp only [he, ↓reduceIte]
        · simp only [he, ↓reduceIte, decide_eq_true_eq]
          omega
      rw [hgeb]
      simp only [↓reduceIte]
      refine ⟨_, _, by rw [length_subT, hl], rfl, ?_, ?_⟩
      · rw [bitsVal_subT_of_le _ _ (by rw [hDv, hr]; exact hge), hDv, hr, mod_two_mul _ _ hMpos,
          hR]
        simp only [hge, ↓reduceIte]
      · rw [List.singleton_append, bitsVal_cons, hq, div_two_mul _ _ hMpos, hR]
        simp only [hge, ↓reduceIte, Bool.toNat_true]
        ring
    · have hgeb : (if M = R then true else decide (M < R)) = false := by
        have h1 : ¬ M = R := by omega
        have h2 : ¬ M < R := by omega
        simp only [h1, h2, ↓reduceIte, decide_false]
      rw [hgeb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, hl, rfl, ?_, ?_⟩
      · rw [hr, mod_two_mul _ _ hMpos, hR]
        simp only [hge, ↓reduceIte]
      · rw [List.singleton_append, bitsVal_cons, hq, div_two_mul _ _ hMpos, hR]
        simp only [hge, ↓reduceIte, Bool.toNat_false]
        ring

-- The initial long-division state built from the raw pair `delimit la ++ ld`.
private def divInit (x : List Bool) : List Bool :=
  delimit (firstFrame x ++ zeros (afterFrame x)) ++
    (delimit (zeros (firstFrame x) ++ afterFrame x) ++ (delimit [] ++ ([true] ++ firstFrame x)))

private theorem polyDivInit : IsPolyTime divInit :=
  polyPack (polyAppend polyFirstFrame (polyAfterFrame.comp polyZeros))
    (polyPack (polyAppend (polyFirstFrame.comp polyZeros) polyAfterFrame)
      (polyPack (polyConst []) (polyAppend (polyConst [true]) polyFirstFrame)))

-- The final long-division state.
private def divFinal (x : List Bool) : List Bool :=
  divStep^[(bitEncode (divInit x)).length + 1] (divInit x)

private theorem polyDivFinal : IsPolyTime divFinal := by
  have hc : ∀ s, (bitEncode (divStep s)).length ≤ (bitEncode s).length + 12 := fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_divStep s
    omega
  exact polyDivInit.comp (IsPolyTime.iterate polyDivStep 12 hc)

private theorem divFinal_spec (a d : ℕ) (hd : 0 < d) :
    ∃ rem D Q : List Bool,
      divFinal (delimit (encodeNat a) ++ encodeNat d) =
        delimit rem ++ (delimit D ++ (delimit Q ++ [])) ∧
      bitsVal rem = a % d ∧ bitsVal Q = a / d := by
  set la := encodeNat a with hla
  set ld := encodeNat d with hld
  have hdv : 0 < bitsVal ld := by rw [bitsVal_encodeNat]; exact hd
  obtain ⟨rem, Q, -, hs, hr, hq⟩ := divStep_iter la ld hdv (la.length + 1) le_rfl
  have hC : (true :: la).drop (la.length + 1) = [] := List.drop_eq_nil_of_le (by simp)
  rw [hC] at hs
  simp only [Nat.sub_self, pow_zero, mul_one] at hr hq
  rw [hla, hld, bitsVal_encodeNat, bitsVal_encodeNat] at hr hq
  set D := (List.replicate la.length false ++ ld).drop (la.length + 1)
  have hfix : divStep (delimit rem ++ (delimit D ++ (delimit Q ++ []))) =
      delimit rem ++ (delimit D ++ (delimit Q ++ [])) := by
    simp only [divStep, afterFrame_delimit, List.isEmpty_nil, ↓reduceIte]
  have hinit : divInit (delimit la ++ ld) = delimit (la ++ List.replicate ld.length false) ++
      (delimit (List.replicate la.length false ++ ld) ++ (delimit [] ++ (true :: la))) := by
    simp [divInit, zeros_eq]
  refine ⟨rem, D, Q, ?_, hr, hq⟩
  unfold divFinal
  rw [hinit]
  set n := (bitEncode (delimit (la ++ List.replicate ld.length false) ++
      (delimit (List.replicate la.length false ++ ld) ++ (delimit [] ++ (true :: la))))).length + 1
    with hn
  have hn' : la.length + 1 ≤ n := by
    rw [hn, length_bitEncode_bits]
    simp
    omega
  rw [show n = (n - (la.length + 1)) + (la.length + 1) by omega, Function.iterate_add_apply, hs,
    Function.iterate_fixed hfix]

private theorem encodeNat_isEmpty (n : ℕ) : (encodeNat n).isEmpty = decide (n = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, encodeNat_eq_nil_iff, decide_eq_true_eq]

/-- **Zero test on raw strings.** There is a polynomial-time map on bit strings that sends the
canonical encoding of every natural number $n$ to the encoding of the truth value of $n = 0$.

Source: derived here. -/
theorem natEqZero_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ n : ℕ, F (bitEncode n) = bitEncode (decide (n = 0)) :=
  ⟨fun x => [x.isEmpty], polyIsEmpty.comp isPolyTime_singleton, fun n => by
    change [(encodeNat n).isEmpty] = [decide (n = 0)]
    rw [encodeNat_isEmpty]⟩

/-- **The zero test is polynomial-time.** The test $n \mapsto [n = 0]$ on natural numbers is
polynomial-time computable for the binary encoding.

Source: derived here. -/
theorem isPolyTime_natEqZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := of_raw natEqZero_raw

/-- **Binary division on raw strings.** There is a polynomial-time map on bit strings that sends
the canonical encoding of every pair $(a, d)$ of natural numbers to the canonical encoding of
$\lfloor a / d \rfloor$, which is $0$ when $d = 0$.

Source: derived here. -/
theorem natDiv_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (p.1 / p.2) := by
  refine ⟨fun x => if (afterFrame x).isEmpty then []
      else trimRaw (firstFrame (afterFrame (afterFrame (divFinal x)))),
    polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst [])
      (polyDivFinal.comp (((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame).comp
        polyTrimRaw)), fun ⟨a, d⟩ => ?_⟩
  simp only [bitEncode_natPair, afterFrame_delimit, encodeNat_isEmpty,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [MetaMathlibExt.TM2Recursive.encodeNat_zero]
  · obtain ⟨rem, D, Q, hs, -, hq⟩ := divFinal_spec a d hd
    simp only [hd.ne', decide_false, Bool.false_eq_true, ↓reduceIte, hs, afterFrame_delimit,
      firstFrame_delimit, trimRaw_eq, hq]

/-- **Binary division is polynomial-time.** The map $(a, d) \mapsto \lfloor a / d \rfloor$ on
pairs of natural numbers, with value $0$ when $d = 0$, is polynomial-time computable for the binary
encodings. Long division iterates a step that lengthens the state by at most a constant, as many
times as the encoded initial state is long plus one; only the first iterations, one per bit of
$a$ plus one, change the state, and the later ones leave it unchanged.

Source: derived here. -/
theorem isPolyTime_natDiv : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := of_raw natDiv_raw

/-- **Binary remainder on raw strings.** There is a polynomial-time map on bit strings that sends
the canonical encoding of every pair $(a, d)$ of natural numbers to the canonical encoding of
$a \bmod d$, which is $a$ when $d = 0$.

Source: derived here. -/
theorem natMod_raw : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (p.1 % p.2) := by
  refine ⟨fun x => if (afterFrame x).isEmpty then firstFrame x
      else trimRaw (firstFrame (divFinal x)),
    polyIte (polyAfterFrame.comp polyIsEmpty) polyFirstFrame
      (polyDivFinal.comp (polyFirstFrame.comp polyTrimRaw)), fun ⟨a, d⟩ => ?_⟩
  simp only [bitEncode_natPair, afterFrame_delimit, firstFrame_delimit, encodeNat_isEmpty,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨rem, D, Q, hs, hr, -⟩ := divFinal_spec a d hd
    simp only [hd.ne', decide_false, Bool.false_eq_true, ↓reduceIte, hs, firstFrame_delimit,
      trimRaw_eq, hr]

/-- **Binary remainder is polynomial-time.** The map $(a, d) \mapsto a \bmod d$ on pairs of
natural numbers, with value $a$ when $d = 0$, is polynomial-time computable for the binary
encodings.

Source: derived here. -/
theorem isPolyTime_natMod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := of_raw natMod_raw

end Cslib.Complexity.PolynomialEncoding.BinaryNatArith
