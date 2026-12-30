/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
public import CSLibExt.Computability.Complexity.Karp.UnaryGraph
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Shared unary arithmetic helpers for CLIQUE reductions

Internal helpers shared by polynomial-time reductions from `Cslib.Complexity.Karp.cliqueDec`
through `Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest`:

- `Unary`: unary-encoded polynomial-time natural-number functions, with range concatenation via
  `Cslib.Complexity.PolynomialEncoding.FrameLoop.polyRange` (context in `firstFrame`, unary index
  in `afterFrame`), the lifting `Unary.lift` through `firstFrame`, and unary arithmetic (`pred`,
  `max`, `sub`, `chooseTwo`, `of_frameCount`). The helpers that
  `Cslib.Complexity.Karp.UnaryGraph` already provides with the same statement (`of_length`,
  `const`, `add`, `le`, `binary`, `ne`, `mul`) are proved from it; that module places the context
  in `afterFrame` instead, so its range and lifting lemmas are not interchangeable with
  `flatRange` and `lift` here.
- The edge list of a CLIQUE input is read with `Cslib.Complexity.Karp.UnaryGraph.sourceEdges` and
  `Cslib.Complexity.Karp.UnaryGraph.polySourceEdges`.
-/

@[expose] public section

namespace Cslib.Complexity.DensestKSubgraph.Internal.UnaryClique

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode)

/- A natural-number function is unary polynomial-time when its unary code is polynomial-time. -/
def Unary (f : List Bool → ℕ) : Prop := IsPolyTime fun x => List.replicate (f x) true

/- Concatenate a polynomial-time body over `0, ..., m x - 1`, placing the context in `firstFrame`
and the unary index in `afterFrame`. -/
theorem Unary.flatRange {m : List Bool → ℕ} (hm : Unary m) {f : List Bool → ℕ → List Bool}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun x => (List.range (m x)).flatMap (f x) := by
  have h := polyRange hf (polyDecode polyEncode) hm
  simpa only [List.length_replicate] using h

/- The length of any polynomial-time bit string is unary polynomial-time
(`Cslib.Complexity.Karp.UnaryGraph.Unary.length`). -/
theorem Unary.of_length {f : List Bool → List Bool} (hf : IsPolyTime f) :
    Unary fun x => (f x).length :=
  Cslib.Complexity.Karp.UnaryGraph.Unary.length (f := f) hf

/- The length of a polynomial-time encoded edge list is unary polynomial-time. -/
theorem Unary.of_frameCount {es : List Bool → List (ℕ × ℕ)}
    (he : IsPolyTime fun x => bitEncode (es x)) : Unary fun x => (es x).length := by
  have hmarks (l : List (ℕ × ℕ)) : scan marksStep (fun _ => []) false (bitEncode l) =
      List.replicate l.length true := by
    change frameMarks ((l.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  unfold Unary
  simpa only [Function.comp_def, hmarks] using he.comp (polyScan marksStep (fun _ => []) false)

/- Constant natural numbers are unary polynomial-time (`UnaryGraph.Unary.const`). -/
theorem Unary.const (c : ℕ) : Unary fun _ => c := Cslib.Complexity.Karp.UnaryGraph.Unary.const c

/- Pull a unary function back through the outer context frame `firstFrame`. -/
theorem Unary.lift {a : List Bool → ℕ} (ha : Unary a) : Unary fun x => a (firstFrame x) :=
  polyFirstFrame.comp ha

/- Addition preserves unary polynomial-time computability (`UnaryGraph.Unary.add`). -/
theorem Unary.add {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x + b x :=
  Cslib.Complexity.Karp.UnaryGraph.Unary.add (a := a) (b := b) ha hb

/- Predecessor preserves unary polynomial-time computability. -/
theorem Unary.pred {a : List Bool → ℕ} (ha : Unary a) : Unary fun x => a x - 1 := by
  have ht (m : ℕ) : (List.replicate m true).tail = List.replicate (m - 1) true := by
    cases m <;> rfl
  unfold Unary
  simpa only [Function.comp_def, ht] using ha.comp polyTail

/- Order comparison of unary polynomial-time functions is polynomial-time
(`UnaryGraph.Unary.le`). -/
theorem Unary.le {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => decide (a x ≤ b x) :=
  Cslib.Complexity.Karp.UnaryGraph.Unary.le (a := a) (b := b) ha hb

/- Canonical binary encoding of a unary polynomial-time function is polynomial-time
(`UnaryGraph.Unary.binary`). -/
theorem Unary.binary {a : List Bool → ℕ} (ha : Unary a) :
    IsPolyTime fun x => bitEncode (a x) :=
  Cslib.Complexity.Karp.UnaryGraph.Unary.binary (a := a) ha

/- Disequality of unary polynomial-time functions is polynomial-time (`UnaryGraph.Unary.ne`). -/
theorem Unary.ne {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => decide (a x ≠ b x) :=
  Cslib.Complexity.Karp.UnaryGraph.Unary.ne (a := a) (b := b) ha hb

/- Maximum of unary polynomial-time functions is unary polynomial-time. -/
theorem Unary.max {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => max (a x) (b x) := by
  unfold Unary
  have h := polyIte (ha.le hb) hb ha
  convert h using 2 with x
  by_cases hle : a x ≤ b x
  · simp [hle]
  · simp [hle, Nat.le_of_not_le hle]

/- Multiplication of unary polynomial-time functions is unary polynomial-time
(`UnaryGraph.Unary.mul`). -/
theorem Unary.mul {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x * b x :=
  Cslib.Complexity.Karp.UnaryGraph.Unary.mul (a := a) (b := b) ha hb

/- Truncated subtraction of unary polynomial-time functions is unary polynomial-time. -/
theorem Unary.sub {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x - b x := by
  have hflat (p q : ℕ) :
      ((List.range p).flatMap fun i => if q ≤ i then [true] else []) =
        List.replicate (p - q) true := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases h : q ≤ p
      · rw [ite_eq_left h, show p + 1 - q = (p - q) + 1 by omega, List.replicate_succ']
      · rw [ite_eq_right h, show p + 1 - q = 0 by omega, show p - q = 0 by omega]; rfl
  unfold Unary
  have hi := Unary.of_length polyAfterFrame
  have hbody : IsPolyTime fun y => if decide (b (firstFrame y) ≤ (afterFrame y).length)
      then [true] else [] :=
    polyIte (hb.lift.le hi) (polyConst [true]) (polyConst [])
  convert Unary.flatRange ha (f := fun x i => if decide (b x ≤ i) then [true] else []) hbody
    using 2 with x
  simpa using (hflat (a x) (b x)).symm

/- Choosing two from a unary polynomial-time count is unary polynomial-time. -/
theorem Unary.chooseTwo {a : List Bool → ℕ} (ha : Unary a) :
    Unary fun x => (a x).choose 2 := by
  have hflat (p : ℕ) :
      ((List.range p).flatMap fun i => List.replicate i true) =
        List.replicate (p.choose 2) true := by
    induction p with
    | zero => simp
    | succ p ih =>
      have hsucc : (p + 1).choose 2 = p.choose 2 + p := by
        simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ p 1
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, hsucc,
        List.replicate_add]
  unfold Unary
  have hi := Unary.of_length polyAfterFrame
  convert Unary.flatRange ha (f := fun _ i => List.replicate i true) hi using 2 with x
  exact (hflat (a x)).symm

/- Compose `Karp.reduceClique` with any polynomial-time map preserving acceptance on well-formed
CLIQUE encodings. -/
theorem polyManyOneRed_of_convertGraph {L : DecisionProblem} (f : List Bool → List Bool)
    (hf : IsPolyTime f)
    (hcorr : ∀ k n bits, bits.length = (pairs n).length →
      cliqueDec (encodeKG k n bits) = L (f (encodeKG k n bits))) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec L := by
  refine ⟨f ∘ reduceClique, isPolyTime_reduceClique.comp hf, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact hcorr 1 0 [] rfl
  | some φ => exact hcorr φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end Cslib.Complexity.DensestKSubgraph.Internal.UnaryClique
