/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraph.Correct
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.ConstructiveSeparation
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to dominating set on circle graphs

The SAT-to-three-colouring map always produces a loop-free graph in unary, including on
malformed inputs. We tabulate its vertex blocks and edge links in two passes. Intermediate
coordinates are unary, so multiplication can be implemented by repeated concatenation.
The final pass at each coordinate converts it to the canonical binary representation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

open BitstringEncoding ComplexityTheory Computability Reduction
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open Cslib.Complexity.Refuters renaming unary → ones

private def input (a : ℕ × List (ℕ × ℕ)) := encodeE a.1 a.2

-- A total polynomial-time map with a specification on the given input family.
private def Reads {α : Type} (e f : α → Bits) :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ a, g (e a) = f a

private def Unary {α : Type} (e : α → Bits) (f : α → ℕ) := Reads e (fun a => ones (f a))
private def indexed {α : Type} (e : α → Bits) (p : α × ℕ) := delimit (ones p.2) ++ e p.1

variable {α : Type} {e : α → Bits} {u v : α → ℕ} {f g : α → Bits}

private theorem Reads.append (hf : Reads e f) (hg : Reads e g) :
    Reads e (fun a => f a ++ g a) := by
  obtain ⟨F, hF, ef⟩ := hf
  obtain ⟨G, hG, eg⟩ := hg
  exact ⟨_, polyAppend hF hG, fun a => by rw [ef, eg]⟩

private theorem Reads.frame (hf : Reads e f) : Reads e (fun a => delimit (f a)) := by
  obtain ⟨F, hF, ef⟩ := hf
  exact ⟨_, hF.comp polyDelimit, fun a => by simp only [Function.comp_apply, ef]⟩

private theorem Reads.tab (hu : Unary e u) {b : α → ℕ → Bits}
    (hb : Reads (indexed e) (fun p => b p.1 p.2)) :
    Reads e (fun a => (List.range (u a)).flatMap (b a)) := by
  obtain ⟨U, hU, eu⟩ := hu
  obtain ⟨B, hB, eb⟩ := hb
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  -- Tabulation supplies a zero per index unit; the graph encoding uses ones.
  have unary : IsPolyTime (fun x : Bits => ones x.length) := by
    convert polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) () using 2 with x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [ones, List.replicate_succ, scan] using ih
  refine ⟨_, polyTabulate hU hid (f := fun i x => B (delimit (ones i.length) ++ x))
    ((polyPack (polyFirstFrame.comp unary) polyAfterFrame).comp hB), fun a => ?_⟩
  simp only [eu, ones, List.length_replicate]
  exact congrArg (fun t => (List.range (u a)).flatMap t) (funext fun i => eb (a, i))

private theorem Unary.const (n : ℕ) : Unary e (fun _ => n) :=
  ⟨_, polyConst (ones n), fun _ => rfl⟩

private theorem Unary.index : Unary (indexed e) Prod.snd :=
  ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩

private theorem Unary.lift (hu : Unary e u) : Unary (indexed e) (fun p => u p.1) := by
  obtain ⟨U, hU, eu⟩ := hu
  exact ⟨_, polyAfterFrame.comp hU, fun p => by simp only [Function.comp_apply, indexed,
    afterFrame_delimit, eu]⟩

private theorem Unary.add (hu : Unary e u) (hv : Unary e v) : Unary e (fun a => u a + v a) := by
  simpa only [Unary, ones, List.replicate_add] using Reads.append hu hv

private theorem Unary.mul (hu : Unary e u) (hv : Unary e v) : Unary e (fun a => u a * v a) := by
  have eq (n k : ℕ) : (List.range n).flatMap (fun _ => ones k) = ones (n * k) := by
    induction n with
    | zero => simp [ones]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simp [ones]
  simpa only [Unary, eq] using Reads.tab hu (b := fun a _ => ones (v a)) hv.lift

private theorem Unary.bin (hu : Unary e u) : Reads e (fun a => encodeNat (u a)) := by
  obtain ⟨U, hU, eu⟩ := hu
  refine ⟨_, (hU.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame, fun a => ?_⟩
  simp only [Function.comp_apply, eu, ones, List.length_replicate]
  exact (List.append_nil (delimit (encodeNat (u a)))) ▸ firstFrame_delimit _ []

private theorem Unary.sort (hu : Unary e u) (hv : Unary e v) :
    Unary e (fun a => min (u a) (v a)) ∧ Unary e (fun a => max (u a) (v a)) := by
  obtain ⟨A, hA, ea⟩ := hu.bin
  obtain ⟨B, hB, eb⟩ := hv.bin
  obtain ⟨U, hU, eu⟩ := hu
  obtain ⟨V, hV, ev⟩ := hv
  refine ⟨⟨_, polyIte (polyNatLt hA hB) hU hV, fun a => ?_⟩,
    ⟨_, polyIte (polyNatLt hA hB) hV hU, fun a => ?_⟩⟩ <;>
    simp only [ea, eb, decode_encodeNat, decide_eq_true_eq, eu, ev] <;>
    split <;> congr 1 <;> omega

private theorem Unary.point {m i : α → ℕ} (hm : Unary e m) (hu : Unary e u) (hi : Unary e i) :
    Unary e (fun a => pt (m a) (u a) (i a)) :=
  (((hm.add (.const 1)).mul hu).add hi)

private theorem pair_code (hu : Unary e u) (hv : Unary e v) :
    Reads e (fun a => bitEncode (u a, v a)) := hu.bin.frame.append hv.bin

private theorem fixed_list {β : Type} (l : List β) (b : α → β → ℕ × ℕ)
    (hb : ∀ j, Reads e (fun a => bitEncode (b a j))) :
    Reads e (fun a => bitEncode (l.map (b a))) := by
  induction l with
  | nil => exact ⟨_, polyConst [], fun _ => rfl⟩
  | cons j l ih => exact (hb j).frame.append ih

private theorem table {b : α → ℕ → List (ℕ × ℕ)} (hu : Unary e u)
    (hb : Reads (indexed e) (fun p => bitEncode (b p.1 p.2))) :
    Reads e (fun a => bitEncode ((List.range (u a)).flatMap (b a))) := by
  have h := Reads.tab hu (b := fun a i => bitEncode (b a i)) hb
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc] at h ⊢
  exact h

/-! ### Extracting the three-colouring input -/

private def numbers (es : List (ℕ × ℕ)) := es.flatMap fun e => [ones e.1, ones e.2]

private def frameBit (_ : Unit) (b : Bool) : Unit × Bits :=
  ((), if b then [true, true] else [false])

private theorem fields (n : ℕ) (es : List (ℕ × ℕ)) :
    scan frameBit (fun _ => []) () (encodeE n es) =
      delimit (ones n) ++ ((numbers es).map delimit).flatten := by
  let T := scan frameBit (fun _ => []) ()
  have h (i : ℕ) (r : Bits) : T (ones i ++ false :: r) = delimit (ones i) ++ T r := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [ones, List.replicate_succ, T, scan, frameBit, delimit] using ih
  change T (ones n ++ false :: es.flatMap (fun e => ones e.1 ++ false :: (ones e.2 ++ [false]))) = _
  rw [h]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      numbers, List.map_cons, List.flatten_cons] at ih ⊢
    rw [h, h, ih]

private theorem vertices : Unary input Prod.fst :=
  ⟨_, (polyScan frameBit (fun _ => []) ()).comp polyFirstFrame,
    fun a => by simp only [Function.comp_apply, input, fields, firstFrame_delimit]⟩

private def countBit (q b : Bool) : Bool × Bits :=
  if b then (q, []) else (!q, if q then [true] else [])

private theorem edges : Unary input (fun a => a.2.length) := by
  let T := scan countBit (fun _ => [])
  have h (i : ℕ) (q : Bool) (r : Bits) : T q (ones i ++ false :: r) =
      (if q then [true] else []) ++ T (!q) r := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [ones, List.replicate_succ, T, scan, countBit] using ih
  refine ⟨_, polyScan countBit (fun _ => []) false, ?_⟩
  rintro ⟨n, es⟩
  let raw (l : List (ℕ × ℕ)) := l.flatMap fun e => ones e.1 ++ false :: (ones e.2 ++ [false])
  change T false (ones n ++ false :: raw es) = ones es.length
  rw [h]
  change T true (raw es) = ones es.length
  unfold raw
  induction es with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [h, h]
    simpa [ones, List.replicate_succ] using ih

private theorem endpoints (es : List (ℕ × ℕ)) (i : ℕ) :
    (numbers es).getD (2 * i) [] = ones (es.getD i (0, 0)).1 ∧
    (numbers es).getD (2 * i + 1) [] = ones (es.getD i (0, 0)).2 := by
  induction es generalizing i with
  | nil => simp [numbers, ones]
  | cons e es ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => rw [Nat.mul_succ]; exact ih i

private theorem number {j : (ℕ × List (ℕ × ℕ)) × ℕ → ℕ} (hj : Unary (indexed input) j) :
    Reads (indexed input) (fun p => (numbers p.1.2).getD (j p) []) := by
  obtain ⟨J, hJ, ej⟩ := hj.bin
  have h := polyAfterFrame.comp ((polyScan frameBit (fun _ => []) ()).comp polyAfterFrame)
  refine ⟨_, polyFrameAt hJ h, fun p => ?_⟩
  rw [ej]
  simp only [Function.comp_apply, indexed, afterFrame_delimit, input, fields,
    frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem sorted_edges :
    Unary (indexed input) (fun p => let a := p.1.2.getD p.2 (0, 0); min a.1 a.2) ∧
    Unary (indexed input) (fun p => let a := p.1.2.getD p.2 (0, 0); max a.1 a.2) := by
  have h := (Unary.const (e := indexed input) 2).mul Unary.index
  apply Unary.sort
  · simpa only [Unary, fun es i => (endpoints es i).1] using number h
  · simpa only [Unary, fun es i => (endpoints es i).2] using number (h.add (.const 1))

private theorem emitBlocks : Reads input (fun a => bitEncode
    ((List.range (a.1 + 1)).flatMap (block a.2.length))) := by
  apply table (b := fun a i => block a.2.length i) (vertices.add (.const 1))
  unfold block
  refine table (e := indexed input) (b := fun p r => (List.range 3).map fun j =>
    pick p.1.2.length (3 * p.2 + r) j) (.const 2) ?_
  refine fixed_list (e := indexed (indexed input)) (List.range 3) (fun p j =>
    pick p.1.1.2.length (3 * p.1.2 + p.2) j) ?_
  intro j
  have h := (Unary.const (e := indexed (indexed input)) 7).mul
    (((Unary.const 3).mul (Unary.index (e := input)).lift).add Unary.index)
  exact pair_code (.point edges.lift.lift
    (h.add (.const (if j = 0 then 0 else if j = 1 then 3 else 4))) (.const 0))
    (.point edges.lift.lift
      (h.add (.const (if j = 0 then 5 else if j = 1 then 6 else 9))) (.const 0))

private theorem emitLinks : Reads input (fun a => bitEncode
    ((List.range a.2.length).flatMap (links a.2))) := by
  apply table (b := fun a i => links a.2 i) edges
  unfold links
  refine fixed_list (e := indexed input) (List.range 3) (fun p k =>
    let a := p.1.2.getD p.2 (0, 0)
    link p.1.2.length (min a.1 a.2) (max a.1 a.2) p.2 k) ?_
  intro k
  have h {t : (ℕ × List (ℕ × ℕ)) × ℕ → ℕ} (ht : Unary (indexed input) t) :=
    Unary.point edges.lift (((Unary.const 7).mul (((Unary.const 3).mul ht).add
      (.const k))).add (.const 1)) (Unary.index.add (.const 1))
  exact pair_code (h sorted_edges.1) (h sorted_edges.2)

private theorem emitTarget : Reads input (fun a => bitEncode (target a.1 a.2)) := by
  have h : Reads input (fun a => bitEncode (target a.1 a.2).1) := by
    simpa only [target, bitEncode_eq_flatMap, List.flatMap_append] using
      emitBlocks.append emitLinks
  exact h.frame.append (((vertices.add (.const 1)).mul (.const 2)).bin)

/-- **SAT reduces to DOMINATING SET on circle graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Keil (1993). -/
public theorem satDec_polyManyOneRed_dominatingSetCircleGraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetCircleGraphDec := by
  obtain ⟨g, hg, he⟩ := emitTarget
  refine ⟨g ∘ reduceCol, isPolyTime_reduceCol.comp hg, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, h]
  have eq : g (encodeE n es) = bitEncode (target n es) := he (n, es)
  rw [eq, target_correct hb]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
