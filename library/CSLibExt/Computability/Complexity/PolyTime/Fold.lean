/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polynomial-time loops over encoded lists
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial-time loops over encoded lists

Typed list primitives (cons, head, tail, emptiness test, appending one element), the binary
predecessor and the zero test on natural numbers, and a left fold over an encoded list whose
step is polynomial-time and grows the encoded state by at most a constant plus a fixed multiple
of the encoded length of the list element it consumes. The fold is the bounded iteration of a
step that pops one element per call. From it follow unary `drop`, `take` and `length`.
-/

public section

namespace MetaMathlibExt.ComplexityTheory.PolyTime

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

variable {α β γ σ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding σ]

/-! ### Lengths of encodings -/

-- The length of the encoded empty list is zero.
theorem len_nil : (bitEncode ([] : List α)).length = 0 := rfl

-- The encoded empty list is empty.
theorem bitEncode_nil : bitEncode ([] : List α) = [] := rfl

-- The length of an encoded nonempty list.
theorem len_cons (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  rw [bitEncode_cons, List.length_append, length_delimit]

-- Encoding a concatenation concatenates the encodings.
theorem bitEncode_append (l l' : List α) :
    bitEncode (l ++ l') = bitEncode l ++ bitEncode l' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, bitEncode_cons, bitEncode_cons, ih, List.append_assoc]

-- The length of an encoded concatenation.
theorem len_append (l l' : List α) :
    (bitEncode (l ++ l')).length = (bitEncode l).length + (bitEncode l').length := by
  rw [bitEncode_append, List.length_append]

-- A list is no longer than its encoding.
theorem length_le_len (l : List α) : l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [len_cons, List.length_cons]; omega

/-! ### Typed primitives -/

/-- **Prepending is polynomial-time.** The map sending an element $a$ and a list $\ell$ to the
list with head $a$ and tail $\ell$ is polynomial-time computable.

Source: derived here. -/
theorem cons : IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  polyEncoded (polyId (α := List Bool)) (fun _ => rfl)

/-- **The tail is polynomial-time.** The map sending a list to its tail, and the empty list to
itself, is polynomial-time computable.

Source: derived here. -/
theorem tail : IsPolyTime (fun l : List α => l.tail) := by
  refine polyEncoded polyAfterFrame fun l => ?_
  cases l with
  | nil => rfl
  | cons a l => simp [bitEncode_cons]

/-- **The head with a default is polynomial-time.** For a fixed default value $d$, the map
sending a nonempty list to its first element and the empty list to $d$ is polynomial-time
computable.

Source: derived here. -/
theorem headD (d : α) : IsPolyTime (fun l : List α => l.headD d) := by
  have hf : IsPolyTime (fun x : List Bool =>
      if x.isEmpty then bitEncode d else firstFrame x) :=
    polyIte polyIsEmpty (polyConst _) polyFirstFrame
  refine polyEncoded hf fun l => ?_
  cases l with
  | nil => rfl
  | cons a l =>
    have hne : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
      cases h : bitEncode a <;> rfl
    simp only [bitEncode_cons, hne, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit,
      List.headD_cons]

/-- **The emptiness test is polynomial-time.** The test whether a list is empty is
polynomial-time computable.

Source: derived here. -/
theorem isEmpty : IsPolyTime (fun l : List α => l.isEmpty) := by
  refine polyEncoded (polyIsEmpty.comp isPolyTime_singleton) fun l => ?_
  cases l with
  | nil => rfl
  | cons a l =>
    change [(delimit (bitEncode a) ++ bitEncode l).isEmpty] = [false]
    cases h : bitEncode a <;> rfl

/-- **The zero test is polynomial-time.** The test whether a natural number, written in binary,
is zero is polynomial-time computable.

Source: derived here. -/
theorem isZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  refine polyEncoded (polyIsEmpty.comp isPolyTime_singleton) fun n => ?_
  change [(encodeNat n).isEmpty] = [decide (n = 0)]
  rcases n with _ | n
  · rfl
  · have h : encodeNat (n + 1) ≠ [] := by
      intro h
      have := (decodeNat_eq_zero_iff _).2 h
      rw [decode_encodeNat] at this
      omega
    simp [h]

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

/-- **The predecessor is polynomial-time.** The map $n \mapsto n - 1$ on natural numbers written
in binary, with $0 - 1 = 0$, is polynomial-time computable.

Source: derived here. -/
theorem pred : IsPolyTime (fun n : ℕ => n - 1) := by
  refine polyEncoded (of_eq (polyScan decStep (fun _ => []) 0) scan_decStep) fun n => ?_
  change decBits (encodeNat n) = encodeNat (n - 1)
  rcases n with _ | n
  · rfl
  · rw [decBits_encodeNat]
    rfl

/-- **Appending one element is polynomial-time.** The map sending a list $\ell$ and an element
$a$ to the list $\ell$ followed by $a$ is polynomial-time computable.

Source: derived here. -/
theorem snoc : IsPolyTime (fun p : List α × α => p.1 ++ [p.2]) := by
  refine polyEncoded (polyAppend polyFirstFrame (polyAfterFrame.comp polyDelimit))
    fun p => ?_
  change firstFrame (delimit (bitEncode p.1) ++ bitEncode p.2) ++
      delimit (afterFrame (delimit (bitEncode p.1) ++ bitEncode p.2)) = _
  rw [firstFrame_delimit, afterFrame_delimit, bitEncode_append, bitEncode_cons, bitEncode_nil,
    List.append_nil]

/-! ### The fold -/

section Fold

variable [Inhabited α] (g : α × σ → σ)

-- One step of the fold: pop the head of the list and feed it to `g`; the empty list is fixed.
private def popStep (p : List α × σ) : List α × σ :=
  if p.1.isEmpty then p else (p.1.tail, g (p.1.headD default, p.2))

omit [BitstringEncoding α] [BitstringEncoding σ] in
private theorem popStep_iter : ∀ (l : List α) (s : σ) (k : ℕ), l.length ≤ k →
    (popStep g)^[k] (l, s) = ([], l.foldl (fun s a => g (a, s)) s)
  | [], s, k, _ => Function.iterate_fixed (by simp [popStep]) k
  | a :: l, s, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have h1 : popStep g (a :: l, s) = (l, g (a, s)) := by simp [popStep]
    rw [h1, popStep_iter l _ k (by simp at hk; omega), List.foldl_cons]

/-- **Polynomial-time left fold.** Let $g : \alpha \times \sigma \to \sigma$ be polynomial-time
computable, and suppose that for some constant $c$ every $a$ and $s$ satisfy
$|g(a, s)| \le |s| + 4 |a| + c$, where $|x|$ is the length of the canonical bitstring encoding
of $x$. Then the map sending a list $(a_1, \dots, a_k)$ and an initial state $s$ to
$g(a_k, \dots g(a_2, g(a_1, s)) \dots)$ is polynomial-time computable.

Source: derived here. -/
theorem foldl (hg : IsPolyTime g) (c : ℕ)
    (hc : ∀ a s, (bitEncode (g (a, s))).length ≤
      (bitEncode s).length + 4 * (bitEncode a).length + c) :
    IsPolyTime (fun p : List α × σ => p.1.foldl (fun s a => g (a, s)) p.2) := by
  have hstep : IsPolyTime (popStep g) := by
    have h1 : IsPolyTime (fun p : List α × σ => p.1.isEmpty) := fst.comp isEmpty
    have h2 : IsPolyTime (fun p : List α × σ => (p.1.tail, g (p.1.headD default, p.2))) :=
      pair (fst.comp tail) (comp2 (fst.comp (headD default)) snd hg)
    exact ite h1 polyId h2
  have hb : ∀ p, (bitEncode (popStep g p)).length ≤ (bitEncode p).length + c := by
    rintro ⟨l, s⟩
    cases l with
    | nil => simp [popStep]
    | cons a l =>
      have h1 : popStep g (a :: l, s) = (l, g (a, s)) := by simp [popStep]
      rw [h1, len_pair, len_pair, len_cons]
      have := hc a s
      omega
  refine of_eq ((IsPolyTime.iterate hstep c hb).comp snd) fun p => ?_
  obtain ⟨l, s⟩ := p
  have hl : l.length ≤ (bitEncode (l, s)).length + 1 := by
    rw [len_pair]; have := length_le_len l; omega
  simp only [Function.comp_apply, popStep_iter g l s _ hl]

end Fold

omit [BitstringEncoding α] [BitstringEncoding σ] in
-- A fold whose step ignores the list element iterates the step once per element.
theorem foldl_iterate (f : σ → σ) : ∀ (l : List α) (s : σ),
    l.foldl (fun s _ => f s) s = f^[l.length] s
  | [], _ => rfl
  | _ :: l, s => by
    rw [List.foldl_cons, foldl_iterate f l, List.length_cons, Function.iterate_succ_apply]

/-! ### Unary drop, take and length -/

omit [BitstringEncoding α] in
private theorem foldl_tail : ∀ (l : List α) (s : List Bool),
    l.foldl (fun s _ => s.tail) s = s.drop l.length
  | [], _ => rfl
  | _ :: l, s => by
    rw [List.foldl_cons, foldl_tail l, List.length_cons, List.drop_tail]

/-- **Dropping a unary number of bits is polynomial-time.** The map sending a list $\ell$ and a
bit string $s$ to $s$ without its first $|\ell|$ bits is polynomial-time computable.

Source: derived here. -/
theorem dropU [Inhabited α] : IsPolyTime (fun p : List α × List Bool => p.2.drop p.1.length) := by
  have h := foldl (σ := List Bool) (fun q : α × List Bool => q.2.tail) (snd.comp polyTail)
    0 (fun a s => by
      simp only [len_bits, List.length_tail]
      omega)
  exact of_eq h fun p => foldl_tail p.1 p.2

-- One step of unary take: move the head of the source to the end of the accumulator.
private def takeStep (q : α × (List Bool × List Bool)) : List Bool × List Bool :=
  if q.2.1.isEmpty then q.2 else (q.2.1.tail, q.2.2 ++ [q.2.1.headD false])

omit [BitstringEncoding α] in
private theorem foldl_takeStep : ∀ (l : List α) (s acc : List Bool),
    l.foldl (fun q a => takeStep (a, q)) (s, acc) = (s.drop l.length, acc ++ s.take l.length)
  | [], s, acc => by simp
  | a :: l, [], acc => by
    rw [List.foldl_cons]
    have : takeStep (a, (([] : List Bool), acc)) = ([], acc) := by simp [takeStep]
    rw [this, foldl_takeStep l]
    simp
  | a :: l, b :: s, acc => by
    rw [List.foldl_cons]
    have : takeStep (a, (b :: s, acc)) = (s, acc ++ [b]) := by simp [takeStep]
    rw [this, foldl_takeStep l]
    simp

/-- **Taking a unary number of bits is polynomial-time.** The map sending a list $\ell$ and a
bit string $s$ to the first $|\ell|$ bits of $s$ (all of $s$ if it is shorter) is
polynomial-time computable.

Source: derived here. -/
theorem takeU [Inhabited α] :
    IsPolyTime (fun p : List α × List Bool => p.2.take p.1.length) := by
  have hstep : IsPolyTime (takeStep (α := α)) := by
    have h1 : IsPolyTime (fun q : α × (List Bool × List Bool) => q.2.1.isEmpty) :=
      (snd.comp fst).comp isEmpty
    have h2 : IsPolyTime (fun q : α × (List Bool × List Bool) =>
        (q.2.1.tail, q.2.2 ++ [q.2.1.headD false])) :=
      pair ((snd.comp fst).comp tail)
        (comp2 (snd.comp snd) ((snd.comp fst).comp (headD false)) snoc)
    exact ite h1 snd h2
  have h := foldl (σ := List Bool × List Bool) takeStep hstep 0 (fun a q => by
    obtain ⟨s, acc⟩ := q
    cases s with
    | nil => simp [takeStep]
    | cons b s =>
      have : takeStep (a, (b :: s, acc)) = (s, acc ++ [b]) := by simp [takeStep]
      rw [this, len_pair, len_pair, len_bits, len_bits, len_bits, len_bits]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
  have h' := (comp2 fst (comp2 snd (const ([] : List Bool)) polyId) h).comp snd
  refine of_eq h' fun p => ?_
  simp only [Function.comp_apply, foldl_takeStep, List.nil_append]

omit [BitstringEncoding α] in
private theorem foldl_count : ∀ (l : List α) (acc : List Bool),
    l.foldl (fun acc _ => true :: acc) acc = List.replicate l.length true ++ acc
  | [], _ => rfl
  | _ :: l, acc => by
    rw [List.foldl_cons, foldl_count l, List.length_cons, List.replicate_succ']
    simp

/-- **The length in unary is polynomial-time.** The map sending a list $\ell$ to the bit string
of $|\ell|$ ones is polynomial-time computable.

Source: derived here. -/
theorem lengthU [Inhabited α] :
    IsPolyTime (fun l : List α => List.replicate l.length true) := by
  have h := foldl (σ := List Bool) (fun q : α × List Bool => true :: q.2)
    (comp2 (const true) snd cons) 3 (fun a s => by
      simp only [len_bits, List.length_cons]
      omega)
  have h' := (comp2 polyId (const ([] : List Bool)) polyId).comp h
  refine of_eq h' fun l => ?_
  simp only [Function.comp_apply, foldl_count, List.append_nil]

end MetaMathlibExt.ComplexityTheory.PolyTime
