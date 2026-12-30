/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial-time concatenation over a unary range and unary-length encoding

This module provides two reusable polynomial-time combinators on raw bit strings, moved with their
helpers from the private proofs of `CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness`:

* `polyRange`: given a polynomial-time map `f` taking a context bit string and a unary index, and
  polynomial-time maps `c` and `xs`, concatenating `f (c s) i` over `i = 0, ..., (xs s).length - 1`
  is polynomial-time. Each iteration prepends the next output by spending pre-allocated polynomial
  padding, keeping the state length non-increasing across bounded iterations.
* `polyLength`: converting a bit string's length to its canonical binary encoding via
  `Cslib.Complexity.PolynomialEncoding.UnaryNat.run_raw` (following the host setup of
  `CardinalitySubsetSum.polyFramedLength` in
  `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`).
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding StreamScan
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)

private abbrev Bits := List Bool

-- A state contains a framed input `w` (context followed by a unary countdown), framed
-- padding and the output so far. Each step spends padding to prepend the next output.
private noncomputable def padded (p : Polynomial ℕ) (w acc : Bits) : Bits :=
  delimit w ++ (delimit (List.replicate (w.length * p.eval w.length) false) ++ acc)

private noncomputable def advance (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  let w := firstFrame s
  let next := delimit (firstFrame w) ++ (afterFrame w).tail
  padded p next (f next ++ afterFrame (afterFrame s))

-- On arbitrary strings, not just correctly padded states, forbid any length increase.
private noncomputable def step (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  if (afterFrame (firstFrame s)).isEmpty then s
  else if decide ((advance p f s).length ≤ s.length) then advance p f s else s

private theorem polyStep (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (step p f) := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hn := polyPack (polyFirstFrame.comp polyFirstFrame)
    ((polyFirstFrame.comp polyAfterFrame).comp polyTail)
  have hpad := polySize (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hpad
  have ha : IsPolyTime (advance p f) := polyPack hn (polyPack (hn.comp hpad)
    (polyAppend (hn.comp hf) (polyAfterFrame.comp polyAfterFrame)))
  exact polyIte ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty) hid
    (polyIte ((polyPair hid ha).comp polyLengthLe) ha hid)

-- If `p` bounds the output length on a word of length `m`, the drop in padding from
-- `(m + 1) * p(m + 1)` to `m * p(m)` pays for that output. Thus the guard never blocks
-- a step of the countdown. The final state remains fixed during any extra iterations.
private theorem run_range (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (h : ∀ w : Bits, (f (firstFrame w) (afterFrame w).length).length ≤ p.eval w.length)
    (c xs acc : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    afterFrame (afterFrame ((step p (fun w => f (firstFrame w) (afterFrame w).length))^[k]
      (padded p (delimit c ++ xs) acc))) = (List.range xs.length).flatMap (f c) ++ acc := by
  induction k generalizing xs acc with
  | zero =>
    have : xs = [] := by simpa using hk
    simp [this, padded]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have hnil : ∀ g, step p g (padded p (delimit c ++ []) acc) =
          padded p (delimit c ++ []) acc := by
        intro g
        simp only [step, padded, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true]
      rw [hnil, ih [] acc (by simp)]
    | cons b xs =>
      let w := delimit c ++ xs
      have hlen : (padded p w (f c xs.length ++ acc)).length ≤
          (padded p (delimit c ++ b :: xs) acc).length := by
        have he : (delimit c ++ b :: xs).length = w.length + 1 := by simp [w, Nat.add_assoc]
        have hf : (f c xs.length).length ≤ p.eval w.length := by simpa [w] using h w
        have hp : p.eval w.length ≤ p.eval (w.length + 1) :=
          TM2Composition.eval_mono p (Nat.le_succ w.length)
        have hm := Nat.mul_le_mul_left w.length hp
        have len (a r : Bits) : (padded p a r).length =
            2 * a.length + 1 + (2 * (a.length * p.eval a.length) + 1 + r.length) := by
          simp [padded]
        have ha : (f c xs.length ++ acc).length = (f c xs.length).length + acc.length :=
          List.length_append
        rw [len, len, he, Nat.succ_mul w.length, ha]
        omega
      have hs : step p (fun s => f (firstFrame s) (afterFrame s).length)
          (padded p (delimit c ++ b :: xs) acc) = padded p w (f c xs.length ++ acc) := by
        simp only [step, advance, padded, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ite_false, List.tail_cons, w]
        exact ite_eq_left (decide_eq_true hlen)
      rw [hs, ih xs _ (by simpa using hk)]
      simp [List.range_succ, List.append_assoc]

/-- **Concatenating outputs over a unary range is polynomial-time.** Write $\mathrm{first}(s)$ and
$\mathrm{after}(s)$ for the payload of the first self-delimiting frame of a bit string $s$ and the
bits after that frame, and $\lvert w \rvert$ for the length of a bit string $w$. Let
$f : \{0, 1\}^* \times \mathbb{N} \to \{0, 1\}^*$ be a map such that
$s \mapsto f(\mathrm{first}(s), \lvert \mathrm{after}(s) \rvert)$ is polynomial-time computable,
and let $c, x : \{0, 1\}^* \to \{0, 1\}^*$ be polynomial-time computable maps. Then the map sending
a bit string $s$ to the concatenation $f(c(s), 0) f(c(s), 1) \cdots f(c(s), \lvert x(s) \rvert - 1)$
(empty when $x(s)$ is empty) is polynomial-time computable. Polynomial-time computability refers to
the canonical bitstring encoding of bit strings.

Source: moved from the private `polyRange` of
`CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness`, together with its helpers `padded`,
`advance`, `step`, `polyStep` and `run_range`. -/
public theorem polyRange {f : List Bool → ℕ → List Bool}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {c xs : List Bool → List Bool} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => (List.range (xs s).length).flatMap (f (c s)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hpad := polySize (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hpad
  have hw := polyPack hc hx
  have hi : IsPolyTime fun s => padded p (delimit (c s) ++ xs s) [] :=
    polyPack hw (polyPack (hw.comp hpad) (polyConst []))
  have hit := (polyStep p hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    · split
      · rename_i h
        rw [decide_eq_true_eq] at h
        omega
      · omega)
  convert (hi.comp hit).comp (polyAfterFrame.comp polyAfterFrame) using 2 with s
  simp only [Function.comp_apply]
  rw [run_range p f hp, List.append_nil]
  simp only [length_bitEncode_bits, padded, List.length_append, length_delimit]
  omega

/-- **Encoding the length of a bit string in binary is polynomial-time.** The map sending a bit
string $x$ to the canonical binary encoding of its length $\lvert x \rvert$ (least significant bit
first, empty for $0$) is polynomial-time computable under the canonical bitstring encoding of bit
strings.

Source: moved from the private `polyLength` of
`CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness` (stated there with `bitEncode x.length`),
whose host setup follows `CardinalitySubsetSum.polyFramedLength` in
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`. -/
public theorem polyLength : IsPolyTime (fun x : List Bool => encodeNat x.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, -⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

end Cslib.Complexity.PolynomialEncoding.FrameLoop
