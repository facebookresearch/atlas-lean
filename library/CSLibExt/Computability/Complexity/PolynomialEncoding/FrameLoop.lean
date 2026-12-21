/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Loops over the frames of raw bit strings

A raw bit string `delimit p₁ ++ ⋯ ++ delimit pₖ` lists the payloads `p₁, …, pₖ`, as the canonical
encoding of lists does. This module proves that some checks which walk such lists, or compare
two binary natural numbers, are polynomial-time without writing a Turing machine: each is the
bounded iteration (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) of a step built from
finite-state scans (`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`).

A predicate on several bit strings is read on a raw tuple: `P c x` on `delimit c ++ x`, and
`P c x y` on `delimit c ++ delimit x ++ y`. `firstFrame` and `afterFrame` split off the first
frame; unlike `Cslib.Complexity.PolynomialEncoding.StreamScan.field`, their behaviour on every
input is exposed, which bounds the length of each loop step.

* `polyAll2`: `all2 P c xs ys` checks that `xs` and `ys` list equally many payloads and that
  `P c` holds of the payloads at each position. `polyAllF` and `polyAnyF` check `P c` on every
  or some payload of one list.
* `polyFrameAt`, `polyFrameLt`, `polyFrameCountEq`: the payload at a binary index, whether a
  binary index is below the number of payloads, and whether that number equals a binary number.
  They count down a binary index (`Cslib.Complexity.Karp.CspVerify.decBits`), one payload a step.
* `polyNatLt`, `polyNatEq`: comparison of the values that `Computability.decodeNat` gives two
  binary payloads, which need not be canonical. The payloads are normalized
  (`Cslib.Complexity.FramedCNF.normalizeNat`) and read one bit a step.
* `allF_decode`, `anyF_decode`, `all2_decode`, `frameAt_decode`, `frameLt_decode` and
  `frameCountEq_decode` read the checks on decoded lists; `PolyDecodable` and its closure under
  products and lists say that decodability of `ℕ`, `Bool` and their products and lists is
  polynomial-time to test.
* `polyHead`, `polyTail`, `polyIsEmpty`, `polyNotB`, `polyIte`, `polyIteB` and `polyPack`: the
  polynomial-time maps on raw bit strings that the loop steps are built from.
  `decodeNat_eq_zero_iff`, `bool_eq_of_decode` and `decode_pair_fields` read decoded naturals,
  Booleans and pairs on their encodings.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The first frame of a raw bit string -/

-- One transition of the first-frame splitter. The state is `some false` before a marker bit,
-- `some true` before a payload bit, and `none` once the frame has ended; `left` keeps the payload
-- bits and `right` the bits after the frame. `firstFrame` and `afterFrame` spell out their
-- instances of it, because a public definition's exposed body cannot name a private one.
def cutStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

/-- **First frame of a bit string.** Write $uv$ for the concatenation of bit strings $u$ and $v$,
and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$,
$\mathrm{first}(s)$ is the payload of the first self-delimiting frame of $s$:
$\mathrm{first}(\delta(p) r) = p$ for all bit strings $p$ and $r$. A bit string $s$ with no complete
first frame has the form $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, and then $\mathrm{first}(s) = (q_1, \dots, q_k)$, the payload bits read before
$s$ ends. In particular, $\mathrm{first}$ of the empty bit string is empty.

Source: derived here. -/
def firstFrame : List Bool → List Bool :=
  scan (fun q b => match q with
    | none => (none, [])
    | some false => (if b then some true else none, [])
    | some true => (some false, [b])) (fun _ => []) (some false)

/-- **Bits after the first frame of a bit string.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$,
$\mathrm{after}(s)$ is the bit string that follows the first self-delimiting frame of $s$:
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$. A bit string $s$ with no complete
first frame, that is, one of the form $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, has $\mathrm{after}(s)$ empty.

Source: derived here. -/
def afterFrame : List Bool → List Bool :=
  scan (fun q b => match q with
    | none => (none, [b])
    | some false => (if b then some true else none, [])
    | some true => (some false, [])) (fun _ => []) (some false)

theorem firstFrame_eq :
    firstFrame = scan (cutStep true false) (fun _ => []) (some false) := by
  unfold firstFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

theorem afterFrame_eq :
    afterFrame = scan (cutStep false true) (fun _ => []) (some false) := by
  unfold afterFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

private theorem scan_cut_none (r : List Bool) :
    scan (cutStep false true) (fun _ => []) none r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [scan, cutStep, ih]

private theorem scan_cut_none' (r : List Bool) :
    scan (cutStep true false) (fun _ => []) none r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [scan, cutStep, ih]

private theorem scan_cut_delimit (left right : Bool) (p r : List Bool) :
    scan (cutStep left right) (fun _ => []) (some false) (delimit p ++ r) =
      (if left then p else []) ++ scan (cutStep left right) (fun _ => []) none r := by
  induction p with
  | nil => simp [delimit, scan, cutStep]
  | cons b p ih => cases left <;> simp_all [delimit, scan, cutStep]

@[simp] theorem firstFrame_delimit (p r : List Bool) : firstFrame (delimit p ++ r) = p := by
  simp [firstFrame_eq, scan_cut_delimit, scan_cut_none']

@[simp] theorem afterFrame_delimit (p r : List Bool) : afterFrame (delimit p ++ r) = r := by
  simp [afterFrame_eq, scan_cut_delimit, scan_cut_none]

@[simp] theorem firstFrame_nil : firstFrame [] = [] := rfl

@[simp] theorem afterFrame_nil : afterFrame [] = [] := rfl

private theorem length_scan_cut (q : Option Bool) (s : List Bool) :
    2 * (scan (cutStep true false) (fun _ => []) q s).length +
      (scan (cutStep false true) (fun _ => []) q s).length ≤
      s.length + (if q = some true then 1 else 0) := by
  induction s generalizing q with
  | nil => simp [scan]
  | cons b s ih =>
    cases q with
    | none => have := ih none; simp [scan, cutStep] at this ⊢; omega
    | some c =>
      cases c with
      | false =>
        cases b
        · have := ih none; simp [scan, cutStep] at this ⊢; omega
        · have := ih (some true); simp [scan, cutStep] at this ⊢; omega
      | true => have := ih (some false); simp [scan, cutStep] at this ⊢; omega

/-- **Length bound for the first frame and the bits after it.** Write $uv$ for the concatenation of
bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Then
$2 \lvert \mathrm{first}(s) \rvert + \lvert \mathrm{after}(s) \rvert \le \lvert s \rvert$ for every
bit string $s$, where $\lvert u \rvert$ is the length of a bit string $u$.

Source: derived here. -/
theorem length_frames (s : List Bool) :
    2 * (firstFrame s).length + (afterFrame s).length ≤ s.length := by
  have h := length_scan_cut (some false) s
  simpa [firstFrame_eq, afterFrame_eq] using h

theorem length_afterFrame_le (s : List Bool) : (afterFrame s).length ≤ s.length := by
  have := length_frames s
  omega

theorem polyFirstFrame : IsPolyTime firstFrame := polyScan _ _ _

theorem polyAfterFrame : IsPolyTime afterFrame := polyScan _ _ _

/-- **First field of a framed tuple.** `fld₀ q = firstFrame q`, so
`fld₀ (delimit t₀ ++ r) = t₀` for all bit strings `t₀` and `r`.

Source: derived here. -/
def fld₀ (q : List Bool) : List Bool := firstFrame q

/-- **Second field of a framed tuple.** `fld₁ q = firstFrame (afterFrame q)`, so
`fld₁ (delimit t₀ ++ delimit t₁ ++ r) = t₁` for all bit strings `t₀`, `t₁` and `r`.

Source: derived here. -/
def fld₁ (q : List Bool) : List Bool := firstFrame (afterFrame q)

/-- **Third field of a framed tuple.** `fld₂ q = firstFrame (afterFrame (afterFrame q))`, so
`fld₂ (delimit t₀ ++ delimit t₁ ++ delimit t₂ ++ r) = t₂` for all bit strings `t₀`, `t₁`, `t₂`
and `r`.

Source: derived here. -/
def fld₂ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame q))

theorem polyFld₀ : IsPolyTime fld₀ := polyFirstFrame

theorem polyFld₁ : IsPolyTime fld₁ := polyAfterFrame.comp polyFirstFrame

theorem polyFld₂ : IsPolyTime fld₂ :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

/-! ### Basic maps on raw bit strings -/

/-- **Taking the first bit is polynomial-time.** Let $f$ be a polynomial-time computable map from
bit strings to bit strings. Then the map that sends a bit string $x$ to the first bit of $f(x)$, and
to $\mathrm{false}$ when $f(x)$ is empty, is polynomial-time computable. Polynomial-time
computability refers to the canonical bitstring encodings of bit strings and Booleans.

Source: derived here. -/
theorem polyHead {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).headD false) :=
  hf.comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => b))

/-- **A polynomial-time test as a one-bit string.** If $g$ is a polynomial-time computable map from
bit strings to Booleans, then so is the map sending $x$ to the bit string of length one whose bit is
$g(x)$. -/
theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) : IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

/-- **Negating a polynomial-time test is polynomial-time.** If $g$ is a polynomial-time computable
map from bit strings to Booleans, then so is the map $x \mapsto \lnot g(x)$, where $\lnot$ is
Boolean negation. Polynomial-time computability refers to the canonical bitstring encodings of bit
strings and Booleans.

Source: derived here. -/
theorem polyNotB {g : List Bool → Bool} (hg : IsPolyTime g) : IsPolyTime (fun x => !g x) :=
  combine (fun a _ => !a) hg hg

theorem polyIsEmpty : IsPolyTime (List.isEmpty : List Bool → Bool) := by
  have he (x : List Bool) (q : Bool) :
      scan (fun (_ _ : Bool) => (false, ([] : List Bool))) (fun b => [b]) q x =
        [q && x.isEmpty] := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih => simp [scan, ih]
  have h := polyHead (polyScan (fun (_ _ : Bool) => (false, ([] : List Bool)))
    (fun b => [b]) true)
  simpa [he] using h

-- Dropping the first bit is polynomial-time.
theorem polyTail : IsPolyTime (List.tail : List Bool → List Bool) := by
  have he (x : List Bool) (q : Bool) :
      scan (fun (q b : Bool) => (true, if q then [b] else [])) (fun _ => []) q x =
        if q then x else x.tail := by
    induction x generalizing q with
    | nil => cases q <;> rfl
    | cons b x ih => cases q <;> simp [scan, ih]
  have h := polyScan (fun (q b : Bool) => (true, if q then [b] else [])) (fun _ => []) false
  have hf : scan (fun (q b : Bool) => (true, if q then [b] else [])) (fun _ => []) false =
      List.tail := funext fun x => by simpa using he x false
  rwa [hf] at h

private def maskStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some m, b => (some m, if m then [b] else [])

private theorem scan_mask (b : Bool) (y : List Bool) :
    scan maskStep (fun _ => []) none (b :: y) = if b then y else [] := by
  have keep (m : Bool) (y : List Bool) :
      scan maskStep (fun _ => []) (some m) y = if m then y else [] := by
    induction y with
    | nil => cases m <;> rfl
    | cons c y ih => cases m <;> simp_all [scan, maskStep]
  simp [scan, maskStep, keep]

-- A choice between two polynomial-time raw maps by a polynomial-time test is polynomial-time.
theorem polyIte {g : List Bool → Bool} {f h : List Bool → List Bool} (hg : IsPolyTime g)
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => if g x then f x else h x) := by
  have h₁ := (polyAppend (polyBit hg) hf).comp (polyScan maskStep (fun _ => []) none)
  have h₂ := (polyAppend (polyBit (polyNotB hg)) hh).comp (polyScan maskStep (fun _ => []) none)
  have h₃ := polyAppend h₁ h₂
  convert h₃ using 2 with x
  simp only [Function.comp_apply, List.singleton_append, scan_mask]
  cases g x <;> simp

/-- **Framing one polynomial-time map before another is polynomial-time.** Write $uv$ for the
concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. If $f$ and $g$ are polynomial-time
computable maps from bit strings to bit strings, then so is the map $x \mapsto \delta(f(x)) g(x)$.
Polynomial-time computability refers to the canonical bitstring encodings of bit strings and
Booleans.

Source: derived here. -/
theorem polyPack {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => delimit (f x) ++ g x) :=
  polyAppend (hf.comp polyDelimit) hg

theorem length_bitEncode_bits (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [Cslib.Complexity.DenseSAT.Converter.encSnd, List.flatMap_cons,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-! ### Lockstep checks over two lists of frames -/

/-- **Lockstep check over two lists of frames.** Write $uv$ for the concatenation of bit strings $u$
and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $P$ be a map from triples of bit
strings to Booleans, and let $c$, $x$ and $y$ be bit strings. Then $\mathrm{all2}_P(c, x, y)$ is
$\mathrm{true}$ exactly when there are $k \ge 0$ and bit strings $x_1, \dots, x_k, y_1, \dots, y_k$
with $x = \delta(x_1) \cdots \delta(x_k)$, $y = \delta(y_1) \cdots \delta(y_k)$ and
$P(c, x_i, y_i) = \mathrm{true}$ for $1 \le i \le k$; otherwise it is $\mathrm{false}$. In
particular, it is $\mathrm{false}$ when $x$ or $y$ is not a concatenation of self-delimiting forms
or when $x$ and $y$ consist of different numbers of frames, and $\mathrm{true}$ when $x$ and $y$ are
both empty.

Source: derived here. -/
def all2 (P : List Bool → List Bool → List Bool → Bool) (c xs ys : List Bool) : Bool :=
  match undelimitBlocks xs, undelimitBlocks ys with
  | some bs, some cs => decide (bs.length = cs.length) && (bs.zip cs).all fun p => P c p.1 p.2
  | _, _ => false

/-- **Check on every frame.** Write $uv$ for the concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $P$ be a map from pairs of bit
strings to Booleans, and let $c$ and $x$ be bit strings. Then $\mathrm{allF}_P(c, x)$ is
$\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit strings
$x_1, \dots, x_k$ with $P(c, x_i) = \mathrm{true}$ for $1 \le i \le k$; otherwise it is
$\mathrm{false}$. In particular, it is $\mathrm{true}$ when $x$ is empty and $\mathrm{false}$ when
$x$ is not a concatenation of self-delimiting forms.

Source: derived here. -/
def allF (P : List Bool → List Bool → Bool) (c xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => bs.all (P c)
  | none => false

/-- **Check on some frame.** Write $uv$ for the concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $P$ be a map from pairs of bit
strings to Booleans, and let $c$ and $x$ be bit strings. Then $\mathrm{anyF}_P(c, x)$ is
$\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit strings
$x_1, \dots, x_k$ with $P(c, x_i) = \mathrm{true}$ for some $i$ with $1 \le i \le k$; otherwise it
is $\mathrm{false}$. In particular, it is $\mathrm{false}$ when $x$ is empty or is not a
concatenation of self-delimiting forms.

Source: derived here. -/
def anyF (P : List Bool → List Bool → Bool) (c xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => bs.any (P c)
  | none => false

theorem all2_frames (P : List Bool → List Bool → List Bool → Bool) (c : List Bool)
    (bs cs : List (List Bool)) :
    all2 P c (bs.map delimit).flatten (cs.map delimit).flatten =
      (decide (bs.length = cs.length) && (bs.zip cs).all fun p => P c p.1 p.2) := by
  simp [all2, undelimitBlocks_flatten_delimit]

-- The loop state `delimit [v] ++ delimit c ++ delimit xs ++ ys`: the verdict so far, the context
-- and the two lists still to read.
private def st2 (v : Bool) (c xs ys : List Bool) : List Bool :=
  delimit [v] ++ (delimit c ++ (delimit xs ++ ys))

-- One step reads the first frame of each list.
private def step2 (P : List Bool → List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let c := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  let ys := afterFrame (afterFrame (afterFrame s))
  st2 (v && ((xs.isEmpty && ys.isEmpty) || ((undelimit xs).isSome && (undelimit ys).isSome &&
    P c (firstFrame xs) (firstFrame ys)))) c (afterFrame xs) (afterFrame ys)

private theorem step2_st (P : List Bool → List Bool → List Bool → Bool) (v : Bool)
    (c xs ys : List Bool) :
    step2 P (st2 v c xs ys) =
      st2 (v && ((xs.isEmpty && ys.isEmpty) || ((undelimit xs).isSome && (undelimit ys).isSome &&
        P c (firstFrame xs) (firstFrame ys)))) c (afterFrame xs) (afterFrame ys) := by
  simp [step2, st2]

private theorem frames_isEmpty (bs : List (List Bool)) :
    ((bs.map delimit).flatten).isEmpty = bs.isEmpty := by
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> simp [delimit]

/-- **A nonempty list of frames is a nonempty bit string.** Writing $\delta(b)$ for the
self-delimiting form of a bit string $b$, the concatenation $\delta(b)\,\delta(b_1) \cdots
\delta(b_k)$ is never empty. -/
theorem frames_cons_isEmpty (b : List Bool) (bs : List (List Bool)) :
    (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
  cases b <;> simp [delimit]

private theorem step2_iterate (P : List Bool → List Bool → List Bool → Bool) (c : List Bool) :
    ∀ (k : ℕ) (bs cs : List (List Bool)) (v : Bool), bs.length + cs.length ≤ k →
      (step2 P)^[k] (st2 v c (bs.map delimit).flatten (cs.map delimit).flatten) =
        st2 (v && (decide (bs.length = cs.length) && (bs.zip cs).all fun p => P c p.1 p.2))
          c [] [] := by
  intro k
  induction k with
  | zero =>
    intro bs cs v h
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hc : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb hc
    simp
  | succ k ih =>
    intro bs cs v h
    rw [Function.iterate_succ_apply]
    have hu : (undelimit ([] : List Bool)).isSome = false := rfl
    cases bs with
    | nil =>
      cases cs with
      | nil =>
        have hfix : step2 P (st2 v c [] []) = st2 v c [] [] := by simp [step2_st]
        have e := ih [] [] v (by simp)
        simp only [List.map_nil, List.flatten_nil] at e ⊢
        rw [hfix, e]
      | cons y cs =>
        rw [step2_st]
        have e := ih [] cs false (by simp at h ⊢; omega)
        simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
          afterFrame_nil, afterFrame_delimit, frames_cons_isEmpty, List.isEmpty_nil, hu,
          Bool.false_or, Bool.false_and, Bool.and_false] at e ⊢
        rw [e]
        simp
    | cons x bs =>
      cases cs with
      | nil =>
        rw [step2_st]
        have e := ih bs [] false (by simp at h ⊢; omega)
        simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
          afterFrame_nil, afterFrame_delimit, frames_cons_isEmpty, List.isEmpty_nil, hu,
          Bool.false_and, Bool.false_or, Bool.and_false] at e ⊢
        rw [e]
        simp
      | cons y cs =>
        rw [step2_st]
        have e := ih bs cs (v && P c x y) (by simp at h ⊢; omega)
        simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, firstFrame_delimit,
          undelimit_delimit, frames_cons_isEmpty, Bool.false_and, Bool.false_or,
          Option.isSome_some, Bool.true_and]
        rw [e]
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons]
        cases v <;> cases P c x y <;> simp

private theorem length_step2 (P : List Bool → List Bool → List Bool → Bool) (s : List Bool) :
    (step2 P s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_afterFrame_le (firstFrame (afterFrame (afterFrame s)))
  have h₅ := length_afterFrame_le (afterFrame (afterFrame (afterFrame s)))
  simp only [step2, st2, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private theorem polyStep2 {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :
    IsPolyTime (step2 P) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hxs : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) :=
    (hA.comp hA).comp hF
  have hys : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) :=
    (hA.comp hA).comp hA
  have hv : IsPolyTime fun s => (firstFrame s).headD false := polyHead hF
  have hP' : IsPolyTime fun s => P (firstFrame (afterFrame s))
      (firstFrame (firstFrame (afterFrame (afterFrame s))))
      (firstFrame (afterFrame (afterFrame (afterFrame s)))) := by
    have := (polyPack hc (polyPack (hxs.comp hF) (hys.comp hF))).comp hP
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
  have hok := combine Bool.and hv (combine Bool.or
    (combine Bool.and (hxs.comp polyIsEmpty) (hys.comp polyIsEmpty))
    (combine Bool.and (combine Bool.and (hxs.comp polyUndelimitIsSome)
      (hys.comp polyUndelimitIsSome)) hP'))
  exact polyPack (polyBit hok) (polyPack hc (polyPack (hxs.comp hA) (hys.comp hA)))

/-- **The lockstep check is polynomial-time** on the raw triple `delimit c ++ delimit xs ++ ys`,
when `P` is on the raw triple `delimit c ++ delimit x ++ y`. -/
private theorem polyAll2Raw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :
    IsPolyTime fun s => all2 P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  let init (s : List Bool) :=
    st2 true (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s))
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hinit : IsPolyTime init :=
    polyPack (polyConst [true]) (polyPack hF (polyPack (hA.comp hF) (hA.comp hA)))
  have hiter := IsPolyTime.iterate (polyStep2 hP) 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step2 P t
    omega)
  have hloop := (hinit.comp hiter).comp (polyHead hF)
  have hframed := combine Bool.and
    (combine Bool.and ((hA.comp hF).comp polyUndelimitBlocksIsSome)
      ((hA.comp hA).comp polyUndelimitBlocksIsSome)) hloop
  convert hframed using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (firstFrame (afterFrame s)) with
  | none => simp [all2, hx]
  | some bs =>
    cases hy : undelimitBlocks (afterFrame (afterFrame s)) with
    | none => simp [all2, hx, hy]
    | some cs =>
      have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
      have ey := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hy
      have hlen : bs.length + cs.length ≤ (bitEncode (init s)).length + 1 := by
        have hb := blocks_length_le hx
        have hc := blocks_length_le hy
        rw [length_bitEncode_bits]
        simp only [init, st2, List.length_append, length_delimit, List.length_cons,
          List.length_nil]
        omega
      have hi : init s = st2 true (firstFrame s) (bs.map delimit).flatten
          (cs.map delimit).flatten := by
        simp only [init]
        rw [← ex, ← ey]
      simp only [Option.isSome_some, Bool.true_and]
      rw [hi, step2_iterate P _ _ bs cs true (by rw [← hi]; exact hlen), ex, ey, all2_frames]
      simp [st2]

private theorem all_zip_self {X : Type} (f : X → Bool) (bs : List X) :
    ((bs.zip bs).all fun p => f p.1) = bs.all f := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem polyAllFRaw {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => allF P (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h₁ : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s)) := by
    have := (polyPack hF (hA.comp hF)).comp hP
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
  have h₂ := (polyPack hF (polyPack hA hA)).comp
    (polyAll2Raw (P := fun c x _ => P c x) h₁)
  convert h₂ using 2 with s
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  cases hx : undelimitBlocks (afterFrame s) with
  | none => simp [allF, all2, hx]
  | some bs =>
    simp only [allF, all2, hx, decide_true, Bool.true_and]
    exact (all_zip_self _ bs).symm

private theorem polyAnyFRaw {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => anyF P (firstFrame s) (afterFrame s) := by
  have h := combine Bool.and (polyAfterFrame.comp polyUndelimitBlocksIsSome)
    (polyNotB (polyAllFRaw (P := fun c x => !P c x) (polyNotB hP)))
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (afterFrame s) with
  | none => simp [anyF, hx]
  | some bs =>
    simp only [anyF, allF, hx, Option.isSome_some, Bool.true_and]
    exact List.any_eq_not_all_not

/-! ### Counting down a binary index over a list of frames -/

open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)

-- The predecessor `decBits` is a finite-state scan that holds back one bit.
private def decStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_decStep (l : List Bool) :
    scan decStep (fun _ => []) 0 l = decBits l := by
  have h₂ (l : List Bool) : scan decStep (fun _ => []) 2 l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, decStep, ih]
  have h₁ (l : List Bool) :
      scan decStep (fun _ => []) 1 l = if l = [] then [] else false :: l := by
    cases l with
    | nil => rfl
    | cons b l => simp [scan, decStep, h₂]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, decStep, decBits, ih, h₁]

private theorem polyDecBits : IsPolyTime decBits := by
  have h := polyScan decStep (fun _ => []) 0
  rwa [show scan decStep (fun _ => []) 0 = decBits from funext scan_decStep] at h

private theorem length_decBits_le (l : List Bool) : (decBits l).length ≤ l.length := by
  induction l with
  | nil => simp [decBits]
  | cons b l ih =>
    cases b
    · simp [decBits]; omega
    · by_cases h : l = [] <;> simp [decBits, h]

private theorem encodeNat_isEmpty (n : ℕ) : (encodeNat n).isEmpty = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : encodeNat n ≠ [] := by
      intro he
      have := decode_encodeNat n
      rw [he] at this
      exact h this.symm
    simp [h, hne]

-- The walk state `delimit d ++ xs`: the index still to count down and the frames still to skip.
private def stepW (s : List Bool) : List Bool :=
  let d := firstFrame s
  let xs := afterFrame s
  delimit (if xs.isEmpty then d else decBits d) ++ (if d.isEmpty then xs else afterFrame xs)

private theorem stepW_iterate : ∀ (k n : ℕ) (bs : List (List Bool)), bs.length ≤ k →
    stepW^[k] (delimit (encodeNat n) ++ (bs.map delimit).flatten) =
      delimit (encodeNat (n - bs.length)) ++ ((bs.drop n).map delimit).flatten := by
  intro k
  induction k with
  | zero =>
    intro n bs h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp
  | succ k ih =>
    intro n bs h
    cases bs with
    | nil =>
      have hfix : stepW (delimit (encodeNat n) ++ []) = delimit (encodeNat n) ++ [] := by
        simp only [stepW, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true,
          afterFrame_nil]
        split <;> rfl
      simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.sub_zero, List.drop_nil]
      exact Function.iterate_fixed hfix _
    | cons b bs =>
      cases n with
      | zero =>
        have hfix : stepW (delimit (encodeNat 0) ++ ((b :: bs).map delimit).flatten) =
            delimit (encodeNat 0) ++ ((b :: bs).map delimit).flatten := by
          simp only [stepW, firstFrame_delimit, afterFrame_delimit, List.map_cons,
            List.flatten_cons, frames_cons_isEmpty, encodeNat_isEmpty, decide_true, ite_true,
            Bool.false_eq_true, ite_false]
          rfl
        rw [Function.iterate_fixed hfix]
        simp
      | succ m =>
        rw [Function.iterate_succ_apply]
        have hs : stepW (delimit (encodeNat (m + 1)) ++ ((b :: bs).map delimit).flatten) =
            delimit (encodeNat m) ++ (bs.map delimit).flatten := by
          simp only [stepW, firstFrame_delimit, afterFrame_delimit, List.map_cons,
            List.flatten_cons, frames_cons_isEmpty, encodeNat_isEmpty, Bool.false_eq_true,
            ite_false, decBits_encodeNat, Nat.add_one_ne_zero, decide_false]
        rw [hs, ih m bs (by simp at h; omega)]
        simp

private theorem length_stepW (s : List Bool) : (stepW s).length ≤ s.length + 1 := by
  have h₁ := length_frames s
  have h₂ := length_decBits_le (firstFrame s)
  have h₃ := length_afterFrame_le (afterFrame s)
  simp only [stepW, List.length_append, length_delimit]
  split <;> split <;> omega

private theorem polyStepW : IsPolyTime stepW := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyPack (polyIte (hA.comp polyIsEmpty) hF (hF.comp polyDecBits))
    (polyIte (hF.comp polyIsEmpty) hA (hA.comp hA))

-- The walk on `delimit j ++ xs`: count `j` down while skipping frames of `xs`.
private def walk (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++ afterFrame s
  stepW^[(bitEncode t).length + 1] t

private theorem polyWalk : IsPolyTime walk := by
  have hinit := polyPack (polyFirstFrame.comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) polyAfterFrame
  have hiter := IsPolyTime.iterate polyStepW 3 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepW t
    omega)
  exact hinit.comp hiter

private theorem walk_frames (j : List Bool) (bs : List (List Bool)) :
    walk (delimit j ++ (bs.map delimit).flatten) =
      delimit (encodeNat (decodeNat j - bs.length)) ++
        ((bs.drop (decodeNat j)).map delimit).flatten := by
  simp only [walk, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  apply stepW_iterate
  have := blocks_length_le (fuel := ((bs.map delimit).flatten).length)
    (undelimitBlocks_flatten_delimit bs)
  rw [length_bitEncode_bits]
  simp only [List.length_append, length_delimit]
  omega

/-- **Frame at a binary index.** Write $uv$ for the concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For bit strings $j$ and $x$: if
$x = \delta(x_0) \cdots \delta(x_{k-1})$ for some $k \ge 0$ and bit strings $x_0, \dots, x_{k-1}$,
and $\mathrm{val}(j) < k$, then $\mathrm{frameAt}(j, x) = x_{\mathrm{val}(j)}$, the payload of the
frame at index $\mathrm{val}(j)$, counted from $0$. Otherwise, that is, when $x$ is not a
concatenation of self-delimiting forms or has at most $\mathrm{val}(j)$ frames,
$\mathrm{frameAt}(j, x)$ is the empty bit string.

Source: derived here. -/
def frameAt (j xs : List Bool) : List Bool :=
  match undelimitBlocks xs with
  | some bs => bs.getD (decodeNat j) []
  | none => []

/-- **A binary index below the number of frames.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For bit strings $j$ and $x$, $\mathrm{frameLt}(j, x)$
is $\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit
strings $x_1, \dots, x_k$ with $\mathrm{val}(j) < k$; otherwise it is $\mathrm{false}$.

Source: derived here. -/
def frameLt (j xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => decide (decodeNat j < bs.length)
  | none => false

/-- **Comparing the number of frames with a binary number.** Write $uv$ for the concatenation of bit
strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For bit strings $d$ and $x$,
$\mathrm{frameCountEq}(d, x)$ is $\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$
for some $k \ge 0$ and bit strings $x_1, \dots, x_k$ with $k = \mathrm{val}(d)$; otherwise it is
$\mathrm{false}$.

Source: derived here. -/
def frameCountEq (d xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => decide (bs.length = decodeNat d)
  | none => false

private theorem firstFrame_drop (bs : List (List Bool)) (n : ℕ) :
    firstFrame ((bs.drop n).map delimit).flatten = bs.getD n [] := by
  induction bs generalizing n with
  | nil => simp
  | cons b bs ih =>
    cases n with
    | zero => simp
    | succ n => simpa using ih n

private theorem walk_blocks {s : List Bool} {bs : List (List Bool)}
    (hx : undelimitBlocks (afterFrame s) = some bs) :
    walk s = delimit (encodeNat (decodeNat (firstFrame s) - bs.length)) ++
      ((bs.drop (decodeNat (firstFrame s))).map delimit).flatten := by
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
  have hw : walk s = walk (delimit (firstFrame s) ++ (bs.map delimit).flatten) := by
    simp only [walk, firstFrame_delimit, afterFrame_delimit, ← ex]
  rw [hw, walk_frames]

private theorem polyFrameAtRaw : IsPolyTime fun s => frameAt (firstFrame s) (afterFrame s) := by
  have h := polyIte (polyAfterFrame.comp polyUndelimitBlocksIsSome)
    (polyWalk.comp (polyAfterFrame.comp polyFirstFrame)) (polyConst [])
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (afterFrame s) with
  | none => simp [frameAt, hx]
  | some bs =>
    simp only [frameAt, hx, Option.isSome_some, ite_true]
    rw [walk_blocks hx]
    simp only [afterFrame_delimit, firstFrame_drop]

private theorem polyFrameLtRaw : IsPolyTime fun s => frameLt (firstFrame s) (afterFrame s) := by
  have h := combine Bool.and (polyAfterFrame.comp polyUndelimitBlocksIsSome)
    (polyNotB (polyWalk.comp (polyAfterFrame.comp polyIsEmpty)))
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (afterFrame s) with
  | none => simp [frameLt, hx]
  | some bs =>
    rw [walk_blocks hx]
    simp only [frameLt, hx, afterFrame_delimit, frames_isEmpty, Option.isSome_some,
      Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp [List.drop_eq_nil_iff]

private theorem polyFrameCountEqRaw :
    IsPolyTime fun s => frameCountEq (firstFrame s) (afterFrame s) := by
  have h := combine Bool.and (polyAfterFrame.comp polyUndelimitBlocksIsSome)
    (combine Bool.and (polyWalk.comp (polyFirstFrame.comp polyIsEmpty))
      (polyWalk.comp (polyAfterFrame.comp polyIsEmpty)))
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (afterFrame s) with
  | none => simp [frameCountEq, hx]
  | some bs =>
    rw [walk_blocks hx]
    simp only [frameCountEq, hx, Option.isSome_some, Bool.true_and, firstFrame_delimit,
      afterFrame_delimit, encodeNat_isEmpty, frames_isEmpty]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, List.isEmpty_iff, List.drop_eq_nil_iff]
    omega

/-! ### Comparing two binary naturals -/

open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The comparison state `delimit a ++ delimit b ++ [lt, eq]`: the bits of `a` and `b` still to
-- read, whether `a < b` so far, and whether `a = b` so far.
private def stepC (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let v := afterFrame (afterFrame s)
  delimit a.tail ++ (delimit b.tail ++
    [if a.headD false == b.headD false then v.headD false else b.headD false,
      v.tail.headD false && (a.headD false == b.headD false)])

/-- **Comparing binary numbers from their low bits.** Let $x, y$ be bits, read as $0$ or $1$, let
$A, B$ be natural numbers and let $\ell$ be a Boolean. Deciding whether $x + 2A < y + 2B$, with
answer $\ell$ when the two are equal, gives the same answer as deciding whether $A < B$ when
$A \ne B$, and, when $A = B$, answering $\ell$ if $x = y$ and $y$ otherwise. -/
theorem cmp_bit (x y : Bool) (A B : ℕ) (lt : Bool) :
    (if A = B then (if (x == y) = true then lt else y) else decide (A < B)) =
      (if x.toNat + 2 * A = y.toNat + 2 * B then lt
        else decide (x.toNat + 2 * A < y.toNat + 2 * B)) := by
  rcases lt_trichotomy A B with h | h | h
  · have h₁ : x.toNat + 2 * A ≠ y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    have h₂ : x.toNat + 2 * A < y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    simp [h.ne, h, h₁, h₂]
  · subst h
    cases x <;> cases y <;> simp
  · have h₁ : x.toNat + 2 * A ≠ y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    have h₂ : ¬ x.toNat + 2 * A < y.toNat + 2 * B := by cases x <;> cases y <;> simp <;> omega
    simp [h.ne', h₁, h₂, not_lt.mpr h.le]

private theorem cmp_bit_eq (x y : Bool) (A B : ℕ) (eq : Bool) :
    ((eq && (x == y)) && decide (A = B)) = (eq && decide (x.toNat + 2 * A = y.toNat + 2 * B)) := by
  cases x <;> cases y <;> cases eq <;> simp <;> omega

private theorem stepC_iterate : ∀ (k : ℕ) (a b : List Bool) (lt eq : Bool),
    a.length ≤ k → b.length ≤ k →
      stepC^[k] (delimit a ++ (delimit b ++ [lt, eq])) =
        delimit [] ++ (delimit [] ++
          [if bitsVal a = bitsVal b then lt else decide (bitsVal a < bitsVal b),
            eq && decide (bitsVal a = bitsVal b)]) := by
  intro k
  induction k with
  | zero =>
    intro a b lt eq ha hb
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
    simp [bitsVal]
  | succ k ih =>
    intro a b lt eq ha hb
    rw [Function.iterate_succ_apply]
    have hs : stepC (delimit a ++ (delimit b ++ [lt, eq])) =
        delimit a.tail ++ (delimit b.tail ++
          [if a.headD false == b.headD false then lt else b.headD false,
            eq && (a.headD false == b.headD false)]) := by
      simp [stepC]
    rw [hs, ih _ _ _ _ (by simp; omega) (by simp; omega), bitsVal_eq a, bitsVal_eq b, cmp_bit,
      cmp_bit_eq]

private theorem length_stepC (s : List Bool) : (stepC s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  simp only [stepC, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepC : IsPolyTime stepC := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyHead hF
  have hb := polyHead (hA.comp hF)
  have hv := polyHead (hA.comp hA)
  have hw := polyHead ((hA.comp hA).comp polyTail)
  have heq := combine (fun x y => x == y) ha hb
  have hlt : IsPolyTime fun s => if (firstFrame s).headD false ==
      (firstFrame (afterFrame s)).headD false then (afterFrame (afterFrame s)).headD false
      else (firstFrame (afterFrame s)).headD false := by
    have := combine Bool.or (combine Bool.and heq hv) (combine Bool.and (polyNotB heq) hb)
    convert this using 2 with s
    simp only [Function.comp_apply]
    cases (firstFrame s).headD false == (firstFrame (afterFrame s)).headD false <;> simp
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyAppend (polyBit hlt) (polyBit (combine Bool.and hw heq))))

-- The comparison of `normalizeNat a` and `normalizeNat b` on `delimit a ++ b`.
private def compare (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame s)) ++ [false, true])
  afterFrame (afterFrame (stepC^[(bitEncode t).length + 1] t))

private theorem polyCompare : IsPolyTime compare := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack (polyAfterFrame.comp hN) (polyConst [false, true]))
  have hiter := IsPolyTime.iterate polyStepC 12 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepC t
    omega)
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)

private theorem bitsVal_normalizeNat (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem compare_eq (s : List Bool) :
    compare s = [decide (decodeNat (firstFrame s) < decodeNat (afterFrame s)),
      decide (decodeNat (firstFrame s) = decodeNat (afterFrame s))] := by
  simp only [compare]
  rw [stepC_iterate]
  · simp only [afterFrame_delimit, bitsVal_normalizeNat]
    by_cases h : decodeNat (firstFrame s) = decodeNat (afterFrame s) <;> simp [h]
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

/-- **Comparing binary naturals** on the raw pair `delimit a ++ b`, by the values that
`Computability.decodeNat` gives the payloads `a` and `b`. -/
private theorem polyNatLtRaw :
    IsPolyTime fun s => decide (decodeNat (firstFrame s) < decodeNat (afterFrame s)) := by
  have h := polyHead polyCompare
  simpa [compare_eq] using h

/-- **Equality of binary naturals** on the raw pair `delimit a ++ b`, by the values that
`Computability.decodeNat` gives the payloads `a` and `b`. -/
private theorem polyNatEqRaw :
    IsPolyTime fun s => decide (decodeNat (firstFrame s) = decodeNat (afterFrame s)) := by
  have h := polyHead (polyCompare.comp polyTail)
  simpa [Function.comp_def, compare_eq] using h

/-- **Only the empty bit string decodes to zero.** Write $\mathrm{val}(p)$ for the natural number
that the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For every bit string $p$, $\mathrm{val}(p) = 0$ if
and only if $p$ is empty: every nonempty bit string, canonical or not, has a positive value.

Source: derived here. -/
theorem decodeNat_eq_zero_iff (p : List Bool) : decodeNat p = 0 ↔ p = [] := by
  constructor
  · intro h
    have he := Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode p
    rw [h] at he
    unfold Cslib.Complexity.FramedCNF.normalizeNat at he
    have h0 : encodeNat 0 = [] := rfl
    rw [h0] at he
    split at he
    · simp at he
    · exact he
  · rintro rfl
    rfl

/-- **Positivity test on a binary payload.** `posRaw c b` ignores the context argument `c` of the
frame checks and is `true` exactly when `b` is nonempty, that is, when `decodeNat b` is positive
(`notEmpty_eq`).

Source: derived here. -/
def posRaw (_c b : List Bool) : Bool := !b.isEmpty

theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp [this]

theorem size_decodeNat_le_length_add_one (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **Normalizing every frame.** On a concatenation of self-delimiting frames, `normFrames` replaces
each frame `delimit p` by `delimit (normalizeNat p)` (`normFrames_frames`).

Source: derived here. -/
def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b])
    (fun o => if o = some false then [true, true, false] else [false])

theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten =
      (bs.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  induction bs with
  | nil => simp [normFrames]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normFrames, blocks_frame, ← normFrames, ih, List.nil_append,
      Cslib.Complexity.FramedCNF.normalizeNat]
    congr 1
    split
    · simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.flatMap_append]
    · simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq]

theorem polyNormFrames : IsPolyTime normFrames := polyBlocks _ _ _

/-! ### The checks on polynomial-time arguments -/

/-- **Choosing between two polynomial-time tests is polynomial-time.** If $g$, $t$ and $u$ are
polynomial-time computable maps from bit strings to Booleans, then so is the map that sends a bit
string $s$ to $t(s)$ when $g(s) = \mathrm{true}$ and to $u(s)$ when $g(s) = \mathrm{false}$.
Polynomial-time computability refers to the canonical bitstring encodings of bit strings and
Booleans.

Source: derived here. -/
theorem polyIteB {g x y : List Bool → Bool} (hg : IsPolyTime g) (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => if g s then x s else y s := by
  have h := combine Bool.or (combine Bool.and hg hx) (combine Bool.and (polyNotB hg) hy)
  convert h using 2 with s
  cases g s <;> simp

/-- **The lockstep check is polynomial-time.** Write $uv$ for the concatenation of bit strings $u$
and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let $P$
be a map from triples of bit strings to Booleans, and let $\mathrm{all2}_P(c, x, y)$ be
$\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ and
$y = \delta(y_1) \cdots \delta(y_k)$ for some $k \ge 0$ and bit strings
$x_1, \dots, x_k, y_1, \dots, y_k$ with $P(c, x_i, y_i) = \mathrm{true}$ for $1 \le i \le k$, and
$\mathrm{false}$ otherwise. Suppose that the map that sends a bit string $s$ to
$P(\mathrm{first}(s), \mathrm{first}(s'), \mathrm{after}(s'))$, where $s' = \mathrm{after}(s)$, is
polynomial-time computable on all bit strings; on $s = \delta(c) \delta(x) y$ it takes the value
$P(c, x, y)$. If $C$, $X$ and $Y$ are polynomial-time computable maps from bit strings to bit
strings, then the map $s \mapsto \mathrm{all2}_P(C(s), X(s), Y(s))$ is polynomial-time computable.
Polynomial-time computability refers to the canonical bitstring encodings of bit strings and
Booleans.

Source: derived here. -/
theorem polyAll2 {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {c xs ys : List Bool → List Bool} (hc : IsPolyTime c) (hxs : IsPolyTime xs)
    (hys : IsPolyTime ys) : IsPolyTime fun s => all2 P (c s) (xs s) (ys s) := by
  have h := (polyPack hc (polyPack hxs hys)).comp (polyAll2Raw hP)
  simpa [Function.comp_def] using h

/-- **The check on every frame is polynomial-time.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let $P$
be a map from pairs of bit strings to Booleans, and let $\mathrm{allF}_P(c, x)$ be $\mathrm{true}$
exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit strings
$x_1, \dots, x_k$ with $P(c, x_i) = \mathrm{true}$ for $1 \le i \le k$, and $\mathrm{false}$
otherwise. Suppose that the map $s \mapsto P(\mathrm{first}(s), \mathrm{after}(s))$ is
polynomial-time computable on all bit strings $s$; on $s = \delta(c) x$ it takes the value
$P(c, x)$. If $C$ and $X$ are polynomial-time computable maps from bit strings to bit strings, then
the map $s \mapsto \mathrm{allF}_P(C(s), X(s))$ is polynomial-time computable. Polynomial-time
computability refers to the canonical bitstring encodings of bit strings and Booleans.

Source: derived here. -/
theorem polyAllF {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {c xs : List Bool → List Bool}
    (hc : IsPolyTime c) (hxs : IsPolyTime xs) : IsPolyTime fun s => allF P (c s) (xs s) := by
  have h := (polyPack hc hxs).comp (polyAllFRaw hP)
  simpa [Function.comp_def] using h

/-- **The check on some frame is polynomial-time.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let $P$
be a map from pairs of bit strings to Booleans, and let $\mathrm{anyF}_P(c, x)$ be $\mathrm{true}$
exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit strings
$x_1, \dots, x_k$ with $P(c, x_i) = \mathrm{true}$ for some $i$ with $1 \le i \le k$, and
$\mathrm{false}$ otherwise. Suppose that the map $s \mapsto P(\mathrm{first}(s), \mathrm{after}(s))$
is polynomial-time computable on all bit strings $s$; on $s = \delta(c) x$ it takes the value
$P(c, x)$. If $C$ and $X$ are polynomial-time computable maps from bit strings to bit strings, then
the map $s \mapsto \mathrm{anyF}_P(C(s), X(s))$ is polynomial-time computable. Polynomial-time
computability refers to the canonical bitstring encodings of bit strings and Booleans.

Source: derived here. -/
theorem polyAnyF {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {c xs : List Bool → List Bool}
    (hc : IsPolyTime c) (hxs : IsPolyTime xs) : IsPolyTime fun s => anyF P (c s) (xs s) := by
  have h := (polyPack hc hxs).comp (polyAnyFRaw hP)
  simpa [Function.comp_def] using h

theorem polyFrameAt {j xs : List Bool → List Bool} (hj : IsPolyTime j) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => frameAt (j s) (xs s) := by
  have h := (polyPack hj hxs).comp polyFrameAtRaw
  simpa [Function.comp_def] using h

theorem polyFrameLt {j xs : List Bool → List Bool} (hj : IsPolyTime j) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => frameLt (j s) (xs s) := by
  have h := (polyPack hj hxs).comp polyFrameLtRaw
  simpa [Function.comp_def] using h

theorem polyFrameCountEq {d xs : List Bool → List Bool} (hd : IsPolyTime d)
    (hxs : IsPolyTime xs) : IsPolyTime fun s => frameCountEq (d s) (xs s) := by
  have h := (polyPack hd hxs).comp polyFrameCountEqRaw
  simpa [Function.comp_def] using h

/-- **Comparing binary naturals is polynomial-time.** Write $\mathrm{val}(p)$ for the natural number
that the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. If $a$ and $b$ are polynomial-time computable maps
from bit strings to bit strings, then the test that sends a bit string $s$ to $\mathrm{true}$ when
$\mathrm{val}(a(s)) < \mathrm{val}(b(s))$ and to $\mathrm{false}$ otherwise is polynomial-time
computable. Polynomial-time computability refers to the canonical bitstring encodings of bit strings
and Booleans.

Source: derived here. -/
theorem polyNatLt {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) < decodeNat (b s)) := by
  have h := (polyPack ha hb).comp polyNatLtRaw
  simpa [Function.comp_def] using h

/-- **Equality of binary naturals is polynomial-time.** Write $\mathrm{val}(p)$ for the natural
number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or not:
reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. If $a$ and $b$ are polynomial-time computable maps
from bit strings to bit strings, then the test that sends a bit string $s$ to $\mathrm{true}$ when
$\mathrm{val}(a(s)) = \mathrm{val}(b(s))$ and to $\mathrm{false}$ otherwise is polynomial-time
computable. Polynomial-time computability refers to the canonical bitstring encodings of bit strings
and Booleans.

Source: derived here. -/
theorem polyNatEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) = decodeNat (b s)) := by
  have h := (polyPack ha hb).comp polyNatEqRaw
  simpa [Function.comp_def] using h

/-! ### The checks on decoded lists -/

theorem undelimitBlocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

theorem eq_flatten_delimit_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  obtain ⟨bs, hb, hf⟩ := undelimitBlocks_of_decode h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, hf⟩

theorem allF_decode {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Bool} {c x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, bitDecode (α := α) b = some a → P c b = Q a) : allF P c x = as.all Q := by
  obtain ⟨bs, hb, hf⟩ := undelimitBlocks_of_decode h
  simp only [allF, hb]
  clear h hb
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [hPQ _ _ hba, ih]

theorem anyF_decode {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Bool} {c x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, bitDecode (α := α) b = some a → P c b = Q a) : anyF P c x = as.any Q := by
  obtain ⟨bs, hb, hf⟩ := undelimitBlocks_of_decode h
  simp only [anyF, hb]
  clear h hb
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [hPQ _ _ hba, ih]

theorem all2_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → β → Bool} {c xs ys : List Bool}
    {as : List α} {bs : List β} (hx : bitDecode (α := List α) xs = some as)
    (hy : bitDecode (α := List β) ys = some bs)
    (hPQ : ∀ x y a b, bitDecode (α := α) x = some a → bitDecode (α := β) y = some b →
      P c x y = Q a b) :
    all2 P c xs ys = (decide (as.length = bs.length) && (as.zip bs).all fun p => Q p.1 p.2) := by
  obtain ⟨xb, hxb, hfx⟩ := undelimitBlocks_of_decode hx
  obtain ⟨yb, hyb, hfy⟩ := undelimitBlocks_of_decode hy
  simp only [all2, hxb, hyb]
  rw [hfx.length_eq, hfy.length_eq]
  congr 1
  clear hx hy hxb hyb
  induction hfx generalizing yb bs with
  | nil => cases hfy <;> rfl
  | cons ha _ ih =>
    cases hfy with
    | nil => rfl
    | cons hb hfy' => simp [hPQ _ _ _ _ ha hb, ih _ hfy']

theorem frameAt_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : decodeNat j < as.length) :
    bitDecode (α := α) (frameAt j x) = some as[decodeNat j] := by
  obtain ⟨bs, hb, hf⟩ := undelimitBlocks_of_decode h
  simp only [frameAt, hb]
  clear h hb
  generalize decodeNat j = n at hj ⊢
  induction hf generalizing n with
  | nil => simp at hj
  | cons hba _ ih =>
    cases n with
    | zero => simpa using hba
    | succ n => simpa using ih n (by simpa using hj)

theorem frameLt_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) (j : List Bool) :
    frameLt j x = decide (decodeNat j < as.length) := by
  obtain ⟨bs, hb, hf⟩ := undelimitBlocks_of_decode h
  simp [frameLt, hb, hf.length_eq]

theorem frameCountEq_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) (d : List Bool) :
    frameCountEq d x = decide (as.length = decodeNat d) := by
  obtain ⟨bs, hb, hf⟩ := undelimitBlocks_of_decode h
  simp [frameCountEq, hb, hf.length_eq]

private theorem mapM_isSome {X Y : Type} (f : X → Option Y) (bs : List X) :
    (bs.mapM f).isSome = bs.all fun b => (f b).isSome := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.mapM_cons, List.all_cons, ← ih]
    cases f b <;> cases bs.mapM f <;> rfl

-- A raw bit string decodes as a list exactly when it is a sequence of complete frames whose
-- payloads decode.
theorem decode_list_isSome {α : Type} [BitstringEncoding α] (x : List Bool) :
    (bitDecode (α := List α) x).isSome =
      allF (fun _ b => (bitDecode (α := α) b).isSome) [] x := by
  change ((undelimitBlocks x).bind (List.mapM bitDecode)).isSome = _
  cases hb : undelimitBlocks x with
  | none => simp [allF, hb]
  | some bs => simp [allF, hb, mapM_isSome]

-- A raw bit string decodes as a pair exactly when its first frame is complete and the payload of
-- that frame and the bits after it decode.
theorem decode_pair_isSome {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    (bitDecode (α := α × β) x).isSome = ((undelimit x).isSome &&
      (bitDecode (α := α) (firstFrame x)).isSome &&
        (bitDecode (α := β) (afterFrame x)).isSome) := by
  change (match undelimit x with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none).isSome = _
  cases hu : undelimit x with
  | none => rfl
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    dsimp only
    rw [hx, firstFrame_delimit, afterFrame_delimit]
    cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

theorem decode_bool_isSome (x : List Bool) :
    (bitDecode (α := Bool) x).isSome = decide (x.length = 1) := by
  match x with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp only [bitDecode, List.length_cons]; rfl

/-- **A bit string that decodes as a Boolean is that one bit.** The canonical bitstring encoding of
Booleans encodes a Boolean $b$ as the one-bit string $(b)$ and decodes exactly the one-bit strings.
If a bit string $p$ decodes as a Boolean $b$, then $p = (b)$.

Source: derived here. -/
theorem bool_eq_of_decode {p : List Bool} {b : Bool}
    (h : bitDecode (α := Bool) p = some b) :
    p = [b] := by
  match p, h with
  | [c], h => cases h; rfl

/-- **Fields of a decoded pair.** Write $uv$ for the concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let
$\alpha$ and $\beta$ be types with canonical bitstring encodings, both written $e$, and give
$\alpha \times \beta$ its canonical encoding, which encodes a pair $(a, b)$ as $\delta(e(a)) e(b)$.
If a bit string $x$ decodes as the pair $(a, b) \in \alpha \times \beta$, then $\mathrm{first}(x)$
decodes as $a$ and $\mathrm{after}(x)$ decodes as $b$.

Source: derived here. -/
theorem decode_pair_fields {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : List Bool} {a : α} {b : β} (h : bitDecode x = some (a, b)) :
    bitDecode (α := α) (firstFrame x) = some a ∧ bitDecode (α := β) (afterFrame x) = some b := by
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  simpa using ⟨hp, hr⟩

/-- **Sum bound over a decoded list.** Write $uv$ for the concatenation of bit strings $u$ and $v$,
and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $\alpha$ be a type with a
canonical bitstring encoding, and give lists over $\alpha$ their canonical encoding, which decodes a
bit string $x$ as the list $(a_1, \dots, a_k)$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for
bit strings $x_1, \dots, x_k$ that decode as $a_1, \dots, a_k$. Let $f : \alpha \to \mathbb{N}$
satisfy $f(a) \le \lvert q \rvert$ for every $a \in \alpha$ and every bit string $q$ that decodes as
$a$, where $\lvert q \rvert$ is the length of $q$. If a bit string $x$ decodes as the list
$(a_1, \dots, a_k)$, then $f(a_1) + \dots + f(a_k) \le \lvert x \rvert$.

Source: derived here. -/
theorem sum_le_of_decode {α : Type} [BitstringEncoding α] (f : α → ℕ)
    (hf : ∀ b a, bitDecode (α := α) b = some a → f a ≤ b.length) {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) : (as.map f).sum ≤ x.length := by
  obtain ⟨bs, hb, hfa⟩ := undelimitBlocks_of_decode h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear h hb
  induction hfa with
  | nil => simp
  | cons hba _ ih =>
    have := hf _ _ hba
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      length_delimit] at ih ⊢
    omega

/-! ### Decoding is polynomial-time to test -/

/-- **Decodability that is polynomial-time to test.** Let $\alpha$ be a type with a canonical
bitstring encoding. Then $\alpha$ is *polynomial-time decodable* when, for every polynomial-time
computable map $g$ from bit strings to bit strings, the test that sends a bit string $s$ to
$\mathrm{true}$ when $g(s)$ decodes as an element of $\alpha$, and to $\mathrm{false}$ when decoding
$g(s)$ fails, is polynomial-time computable. Polynomial-time computability refers to the canonical
bitstring encodings of bit strings and Booleans.

Source: derived here. -/
def PolyDecodable (α : Type) [BitstringEncoding α] : Prop :=
  ∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime fun s => (bitDecode (α := α) (g s)).isSome

theorem polyDecodable_nat : PolyDecodable ℕ := by
  intro g _
  have h := polyHead (polyConst [true])
  convert h using 2
  rfl

theorem polyDecodable_bool : PolyDecodable Bool := by
  intro g hg
  have h := combine Bool.and (polyNotB (hg.comp polyIsEmpty)) ((hg.comp polyTail).comp polyIsEmpty)
  convert h using 2 with s
  rw [decode_bool_isSome]
  simp only [Function.comp_apply]
  match g s with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp

theorem polyDecodable_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyDecodable α) (hβ : PolyDecodable β) : PolyDecodable (α × β) := by
  intro g hg
  have h := combine Bool.and
    (combine Bool.and (hg.comp polyUndelimitIsSome) (hα _ (hg.comp polyFirstFrame)))
    (hβ _ (hg.comp polyAfterFrame))
  simpa [Function.comp_def, decode_pair_isSome] using h

theorem polyDecodable_list {α : Type} [BitstringEncoding α] (hα : PolyDecodable α) :
    PolyDecodable (List α) := by
  intro g hg
  have h := polyAllF (P := fun _ b => (bitDecode (α := α) b).isSome) (hα _ polyAfterFrame)
    (polyConst []) hg
  simpa [decode_list_isSome] using h

end Cslib.Complexity.PolynomialEncoding.FrameLoop
