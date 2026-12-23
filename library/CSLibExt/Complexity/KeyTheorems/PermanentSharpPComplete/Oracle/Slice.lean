/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Scan
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Reverse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# Reading a window of bits of a binary number

`slice (m, a)` reads a mask `m` and the binary code `a` of a number, least significant bit first.
On the mask $1^{2X} \, 0 \, 1^W$ and the code of $a$ it is the number formed by bits
$2X, \dots, 2X + W - 1$ of $a$, that is $\lfloor a / 4^X \rfloor \bmod 2^W$ (`slice_mask`), and it
is polynomial-time (`isPolyTime_slice`). With `div_four_pow_mod`, it recovers $s$ from any $a$
congruent to $4^X s$ modulo $2^{2X + W}$ when $s < 2^W$.

The machine is a composition of finite-state scans: the mask becomes the bit pattern
$0^{2X} 1^W$ with a `false` after each bit, the code gets a `false` before each bit, the bitwise
exclusive or of the two interleaves them, a scan keeps the code bits paired with a mask bit
`true`, and the value of the result is read back with its trailing zeros dropped.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### The machine -/

-- **Transitions of the mask scan.** The state records whether the separator `false` has been read.
-- Before it each `true` writes `false, false`; after it each `true` writes `true, false`.
def maskStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [false, false])
  | false, false => (true, [])
  | true, true => (true, [true, false])
  | true, false => (true, [])

-- **Transitions of the spreading scan.** Each bit `b` writes `false, b`.
def spreadStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [false, b])

-- **Transitions of the selection scan.** Read bits in pairs `m, b` and write `b` when `m` is
-- `true`.
def selStep : Option Bool → Bool → Option Bool × List Bool
  | none, m => (some m, [])
  | some m, b => (none, if m then [b] else [])

-- **Selected bits.** For a mask $m$ and a bit list $v$: the mask scan writes `false, false` for
-- each `true` of $m$ before its first `false` and `true, false` for each `true` after it, the
-- spreading scan writes `false, b` for each bit `b` of $v$, the two are combined by bitwise
-- exclusive or up to the shorter length, and of the resulting pairs `μ, b` the bits `b` with
-- `μ = true` are kept, in order.
def sliceBits (p : List Bool × List Bool) : List Bool :=
  scan selStep (fun _ => []) none
    (List.zipWith xor (scan maskStep (fun _ => []) false p.1)
      (scan spreadStep (fun _ => []) () p.2))

/-- **Window of a binary number.** For bit lists $m$ and $v$, let $\mu$ be the bit list with
one entry for each true bit of $m$: false for those before the first false bit of $m$, true for
those after it. Let $c_0, c_1, \dots, c_{t-1}$ be the bits $v_i$ with $i < \min(|\mu|, |v|)$ and
$\mu_i$ true, in order. The window of $(m, v)$ is $\sum_{l < t} 2^l [c_l]$, where $[c]$ is $1$
for true and $0$ for false. -/
def slice (p : List Bool × List Bool) : ℕ := bitsVal (sliceBits p)

-- **Transitions of the leading-zero scan.** The state records whether a `true` has been read;
-- before that, `false` bits are dropped.
def dropStep : Bool → Bool → Bool × List Bool
  | false, b => (b, if b then [true] else [])
  | true, b => (true, [b])

private theorem drop_true (l : List Bool) : scan dropStep (fun _ => []) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, dropStep, ih]

private theorem drop_spec (l : List Bool) :
    scan dropStep (fun _ => []) false l = l.dropWhile (!·) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, dropStep, ih, drop_true]

/-- **Reading a binary number is polynomial-time.** The value of a bit list, least significant
bit first, is polynomial-time computable for the canonical encodings. -/
theorem isPolyTime_bitsVal : IsPolyTime (bitsVal : List Bool → ℕ) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hd : IsPolyTime (scan dropStep (fun _ => []) false) := polyScan _ _ _
  refine polyEncoded (((hu.comp isPolyTime_reverse).comp hd).comp isPolyTime_reverse) ?_
  intro r
  change (scan dropStep (fun _ => []) false (unframeBits (bitEncode r)).reverse).reverse =
    Computability.encodeNat (bitsVal r)
  rw [unframeBits_encode, drop_spec, Cslib.Complexity.Karp.EmitSS.encodeNat_bitsVal_rev]

theorem isPolyTime_sliceBits : IsPolyTime sliceBits := by
  have hm : IsPolyTime (scan maskStep (fun _ => []) false) := polyScan _ _ _
  have hs : IsPolyTime (scan spreadStep (fun _ => []) ()) := polyScan _ _ _
  have hc : IsPolyTime (scan selStep (fun _ => []) none) := polyScan _ _ _
  have h := (((((hm.map_fst.comp isPolyTime_swap).comp hs.map_fst).comp isPolyTime_swap).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor).comp hc)
  exact h

/-- **The window is polynomial-time.** The window map, sending a pair of bit lists to a natural
number, is polynomial-time computable for the canonical encodings of pairs of bit lists and of
natural numbers. -/
theorem isPolyTime_slice : IsPolyTime slice :=
  isPolyTime_sliceBits.comp isPolyTime_bitsVal

/-! ### What the machine computes -/

private theorem mask_spec (X W : ℕ) :
    scan maskStep (fun _ => []) false
        (List.replicate (2 * X) true ++ false :: List.replicate W true) =
      (List.replicate (2 * X) false ++ List.replicate W true).flatMap (fun b => [b, false]) := by
  have hA : ∀ n, scanRun maskStep false (List.replicate n true) =
      (false, (List.replicate n false).flatMap (fun b => [b, false])) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, scanRun, maskStep, ih]
  have hB : ∀ n, scanRun maskStep true (List.replicate n true) =
      (true, (List.replicate n true).flatMap (fun b => [b, false])) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, scanRun, maskStep, ih]
  rw [scan_eq, scanRun_append, hA, List.flatMap_append]
  simp [scanRun, maskStep, hB]

private theorem spread_spec (v : List Bool) :
    scan spreadStep (fun _ => []) () v = v.flatMap (fun b => [false, b]) := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [scan, spreadStep, ih]

private theorem zip_spec (A B : List Bool) :
    List.zipWith xor (A.flatMap (fun b => [b, false])) (B.flatMap (fun b => [false, b])) =
      (A.zip B).flatMap (fun ab => [ab.1, ab.2]) := by
  induction A generalizing B with
  | nil => rfl
  | cons a A ih =>
    cases B with
    | nil => simp
    | cons b B => simp [ih]

private theorem sel_spec (L : List (Bool × Bool)) :
    scan selStep (fun _ => []) none (L.flatMap (fun ab => [ab.1, ab.2])) =
      L.flatMap (fun ab => if ab.1 then [ab.2] else []) := by
  rw [scan_eq, scanRun_flatMap selStep none _ (fun ab => if ab.1 then [ab.2] else [])
    (fun ab => by obtain ⟨a, b⟩ := ab; cases a <;> rfl)]
  simp

private theorem pick_false (n : ℕ) (M v : List Bool) :
    ((List.replicate n false ++ M).zip v).flatMap (fun ab => if ab.1 then [ab.2] else []) =
      (M.zip (v.drop n)).flatMap (fun ab => if ab.1 then [ab.2] else []) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    cases v with
    | nil => simp
    | cons b v => simp [List.replicate_succ, ih]

private theorem pick_true (W : ℕ) (w : List Bool) :
    ((List.replicate W true).zip w).flatMap (fun ab => if ab.1 then [ab.2] else []) =
      w.take W := by
  induction W generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons b w => simp [List.replicate_succ, ih]

-- **Selected bits of a mask.** On the mask $1^{2X} \, 0 \, 1^W$ and a bit list $v$, the selected
-- bits are the $W$ bits of $v$ after its first $2X$ bits (fewer if $v$ is shorter).
theorem sliceBits_mask (X W : ℕ) (v : List Bool) :
    sliceBits (List.replicate (2 * X) true ++ false :: List.replicate W true, v) =
      (v.drop (2 * X)).take W := by
  simp only [sliceBits, mask_spec, spread_spec, zip_spec, sel_spec, pick_false, pick_true]

private theorem bitsVal_cons' (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = 2 * bitsVal l + cond b 1 0 := rfl

private theorem bitsVal_drop (k : ℕ) (l : List Bool) :
    bitsVal (l.drop k) = bitsVal l / 2 ^ k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [bitsVal]
    | cons b l =>
      rw [List.drop_succ_cons, ih, bitsVal_cons', pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1
      cases b
      · simp
      · simp only [Bool.cond_true]
        omega

private theorem two_mul_add_mod (m c k : ℕ) (hc : c ≤ 1) :
    (2 * m + c) % 2 ^ (k + 1) = 2 * (m % 2 ^ k) + c := by
  have h1 := Nat.div_add_mod m (2 ^ k)
  have h2 := Nat.mod_lt m (Nat.two_pow_pos k)
  have e : 2 * m + c = (2 * (m % 2 ^ k) + c) + 2 ^ (k + 1) * (m / 2 ^ k) := by
    conv_lhs => rw [← h1]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [pow_succ]
  omega

private theorem bitsVal_take (k : ℕ) (l : List Bool) :
    bitsVal (l.take k) = bitsVal l % 2 ^ k := by
  induction k generalizing l with
  | zero => rw [List.take_zero, pow_zero, Nat.mod_one]; rfl
  | succ k ih =>
    cases l with
    | nil => simp [bitsVal]
    | cons b l =>
      rw [List.take_succ_cons, bitsVal_cons', bitsVal_cons', ih,
        two_mul_add_mod _ _ _ (by cases b <;> simp)]

/-- **The window of a binary number.** For natural numbers $X$, $W$ and $a$, the window of the
mask $1^{2X} \, 0 \, 1^W$ and the binary code of $a$ (least significant bit first) is
$\lfloor a / 4^X \rfloor \bmod 2^W$. -/
theorem slice_mask (X W a : ℕ) :
    slice (List.replicate (2 * X) true ++ false :: List.replicate W true,
      Computability.encodeNat a) = (a / 4 ^ X) % 2 ^ W := by
  rw [slice, sliceBits_mask, bitsVal_take, bitsVal_drop, bitsVal_encodeNat, pow_mul]
  norm_num

/-- **Recovering a number from a scaled residue.** Let $X$, $W$, $a$ and $s$ be natural numbers
with $s < 2^W$ and $a \equiv 4^X s \pmod{2^{2X + W}}$. Then
$\lfloor a / 4^X \rfloor \bmod 2^W = s$. -/
theorem div_four_pow_mod (X W a s : ℕ)
    (ha : a % 2 ^ (2 * X + W) = (4 ^ X * s) % 2 ^ (2 * X + W)) (hs : s < 2 ^ W) :
    (a / 4 ^ X) % 2 ^ W = s := by
  have h4 : (2 : ℕ) ^ (2 * X + W) = 4 ^ X * 2 ^ W := by
    rw [pow_add, pow_mul]
    norm_num
  rw [h4] at ha
  have hpos : 0 < 4 ^ X := by positivity
  rw [← Nat.mod_mul_right_div_self, ha, Nat.mod_mul_right_div_self,
    Nat.mul_div_cancel_left _ hpos, Nat.mod_eq_of_lt hs]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
