/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial-time concatenation over a range

`polyFlatMapRange` builds a string by concatenating a polynomial-time block for each index
below a polynomial-time unary count. The machine counts down, prepending the next block.
A reserve of padding pays for the accumulated output, so even a step that writes a long
block meets the bounded-growth condition of `IsPolyTime.iterate`.
-/

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polySize polyConst polyLengthLe polyDecode polyEncode)
open StreamScan FrameLoop

private abbrev Word := List Bool

/-- A natural number depending on a bit string is polynomial-time computable in unary when
writing that many false bits is polynomial-time computable, using the canonical bitstring
encoding for both input and output. -/
@[expose] public def PolyCount (n : List Bool → ℕ) : Prop :=
  IsPolyTime (fun x => List.replicate (n x) false)

public theorem PolyCount.const (n : ℕ) : PolyCount (fun _ => n) := polyConst _

public theorem PolyCount.length {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount (fun x => (f x).length) := by
  simpa [Function.comp_def, PolyCount] using hf.comp (polySize Polynomial.X)

public theorem PolyCount.add {n m : List Bool → ℕ} (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun x => n x + m x) := by
  unfold PolyCount at *
  simp only [List.replicate_add]
  exact polyAppend hn hm

public theorem PolyCount.le {n m : List Bool → ℕ} (hn : PolyCount n) (hm : PolyCount m) :
    IsPolyTime (fun x => decide (n x ≤ m x)) := by
  unfold PolyCount at *
  simpa [Function.comp_def] using (polyPair hm hn).comp polyLengthLe

open Karp TM2Program in
/-- Writing the canonical binary encoding of a bit string's length takes polynomial time.
The use of the unary counter in the reduction host is adapted from
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum` (`polyFramedLength`), here
with unframed output. -/
private theorem writeLength : IsPolyTime (fun x : Word => bitEncode x.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
    (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let input := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k)))
    .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, t, h, ho, _⟩ := UnaryNat.run_raw x.length [] false input
    (by simp [input, cnt]) (by simp [input]) (by simp [input]) (by simp [input]) (by simp [input])
  refine ⟨v, t, by simpa [UnaryNat.component, input] using h, ?_⟩
  change t .O = List.map id (Computability.encodeNat x.length)
  simpa using ho

public theorem PolyCount.binary {n : List Bool → ℕ} (hn : PolyCount n) :
    IsPolyTime (fun x => bitEncode (n x)) := by
  unfold PolyCount at hn
  simpa [Function.comp_def] using hn.comp writeLength

public theorem PolyCount.eq {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun w => decide (a w = b w) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using
    polyNatEq ha.binary hb.binary

private def tick (g : Word → Word) (s : Word) :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ g (afterFrame s)

private theorem ticks (g : Word → Word) (u a : Word) (t : ℕ) (ht : u.length ≤ t) :
    (tick g)^[t] (delimit u ++ a) = delimit [] ++ g^[u.length] a := by
  induction t generalizing u a with
  | zero => simp only [Nat.le_zero, List.length_eq_zero_iff] at ht; subst u; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | nil => simpa [tick] using ih [] a (by simp)
    | cons b u =>
      simp only [tick, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons, List.length_cons,
        Function.iterate_succ_apply]
      exact ih u (g a) (by simpa using ht)

/-- A polynomial-time operation on bit strings that never increases length can be iterated
as many times as a polynomial-time unary count specifies, starting at any polynomial-time
function of the same input. All strings use the canonical bitstring encoding. -/
public theorem polyCountIterate {g f : List Bool → List Bool} {n : List Bool → ℕ}
    (hg : IsPolyTime g) (hsmall : ∀ u, (g u).length ≤ u.length) (hn : PolyCount n)
    (hf : IsPolyTime f) : IsPolyTime (fun x => g^[n x] (f x)) := by
  have hid : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  have hstep : IsPolyTime (tick g) :=
    polyIte (polyFirstFrame.comp polyIsEmpty) hid
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp hg))
  have hit := hstep.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, tick]
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail]
      have := length_frames s
      have := hsmall (afterFrame s)
      omega)
  unfold PolyCount at hn
  convert ((polyPack hn hf).comp hit).comp polyAfterFrame using 2 with x
  simp only [Function.comp_apply]
  rw [ticks, afterFrame_delimit, List.length_replicate]
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private def state (u x pad acc : Word) := delimit u ++ (delimit x ++ (delimit pad ++ acc))

private def advance (f : Word → ℕ → Word) (s : Word) :=
  let u := firstFrame s
  let x := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let acc := afterFrame (afterFrame (afterFrame s))
  let block := f x u.tail.length
  if u.isEmpty then s else
    if decide (block.length ≤ pad.length) then
      state u.tail x (pad.drop block.length) (block ++ acc)
    else s

private theorem advance_length (f : Word → ℕ → Word) (s : Word) :
    (advance f s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [advance, decide_eq_true_eq]
  split_ifs with _ h
  · omega
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop] at h ⊢
    omega
  · omega

private theorem polyAdvance {f : Word → ℕ → Word}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (advance f) := by
  have hid : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  have hu := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hb := (polyPack hu hx).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hb
  have hd := polyCountIterate polyTail (by simp) (PolyCount.length hb) hp
  simp only [List.tail_iterate] at hd
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyIte ((polyPair hp hb).comp polyLengthLe)
      (polyPack hu (polyPack hx (polyPack hd (polyAppend hb ha)))) hid)

private theorem advance_run (f : Word → ℕ → Word) (x : Word) (b : ℕ) (u pad acc : Word)
    (hb : ∀ i < u.length, (f x i).length ≤ b) (hp : u.length * b ≤ pad.length)
    (t : ℕ) (ht : u.length ≤ t) :
    afterFrame (afterFrame (afterFrame ((advance f)^[t] (state u x pad acc)))) =
      (List.range u.length).flatMap (f x) ++ acc := by
  induction t generalizing u pad acc with
  | zero =>
    have : u = [] := by simpa using ht
    simp [this, state]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | nil =>
      have h : advance f (state [] x pad acc) = state [] x pad acc := by simp [advance, state]
      rw [h]
      exact ih [] pad acc hb hp (by simp)
    | cons a u =>
      rw [List.length_cons, Nat.succ_mul] at hp
      have h := hb u.length (by simp)
      have he : advance f (state (a :: u) x pad acc) =
          state u x (pad.drop (f x u.length).length) (f x u.length ++ acc) := by
        simp [advance, state, show (f x u.length).length ≤ pad.length by omega]
      rw [he, ih _ _ _ (fun i hi => hb i (by simp; omega))
        (by rw [List.length_drop]; omega) (by simpa using ht)]
      simp [List.range_succ, List.append_assoc]

/-- Concatenate the blocks `f x i` for `i = 0, …, n x - 1`, with the empty string for zero
blocks. This is polynomial-time if `n` is computable in unary in polynomial time and the block
map is polynomial-time on a string consisting of a self-delimiting unary index (only its length
matters) followed by `x`. The maps use the canonical encoding of bit strings. -/
public theorem polyFlatMapRange {n : List Bool → ℕ} {f : List Bool → ℕ → List Bool}
    (hn : PolyCount n)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let q := p.comp (Polynomial.C 3 * Polynomial.X + 1)
  have hid : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  unfold PolyCount at hn
  have hpad := (polyAppend hn hid).comp (polySize (Polynomial.X * q))
  have init := polyPack hn (polyPack hid (polyPack hpad (polyConst [])))
  have hit := (polyAdvance hf).iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := advance_length f s
    omega
  convert (init.comp hit).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame) using 2
    with x
  let u := List.replicate (n x) false
  let pad := List.replicate ((Polynomial.X * q).eval (u ++ x).length) false
  have hb (i : ℕ) (hi : i < u.length) : (f x i).length ≤ q.eval (u ++ x).length := by
    have h := hp (delimit (List.replicate i false) ++ x)
    simp only [afterFrame_delimit, firstFrame_delimit, List.length_replicate] at h
    refine h.trans ?_
    unfold q
    rw [Polynomial.eval_comp]
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, List.length_replicate, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    omega
  have hpad' : u.length * q.eval (u ++ x).length ≤ pad.length := by
    simp only [pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by simp)
  have h := advance_run f x _ u pad [] hb hpad' ((bitEncode (state u x pad [])).length + 1)
    (by simp only [length_bitEncode_bits, state, List.length_append, length_delimit]; omega)
  rw [List.append_nil, show u.length = n x by simp [u]] at h
  exact h.symm

public theorem PolyCount.mul {n m : List Bool → ℕ} (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun x => n x * m x) := by
  unfold PolyCount at hm ⊢
  have h := polyFlatMapRange (f := fun x _ => List.replicate (m x) false) hn
    (polyAfterFrame.comp hm)
  convert h using 2 with x
  change List.replicate (n x * m x) false = _
  induction n x with
  | zero => simp
  | succ i ih => simp [List.range_succ, Nat.succ_mul, List.replicate_add, ih]

end Cslib.Complexity.PolynomialEncoding
