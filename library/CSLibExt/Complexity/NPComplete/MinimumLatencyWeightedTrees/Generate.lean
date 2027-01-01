/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Tree
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Unary
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time generation of the tree
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Cslib.Complexity.PolynomialEncoding ComplexityTheory BitstringEncoding ThreePartition
open Fast Wire
open Cslib.Complexity.Refuters (unary)

variable {α β γ : Type} [Wire α] [Wire β] [Wire γ]

private theorem liftLeft {f : α → β} (h : Fast f) : Fast fun p : α × γ => f p.1 :=
  left.comp h

section Generation

variable {m i u b s x W P C K : α → ℕ} {us : α → List ℕ} {jobs : α → List Job}

private theorem arm_fast (hm : Fast m) (hi : Fast i) (hu : Fast u) :
    Fast fun a => arm (m a) (i a) (u a) := by
  unfold arm
  let c := ((Fast.const 2).mul hm).add (Fast.const 1)
  refine Fast.map c.range ?_
  exact (liftLeft hu).pair (((Fast.const 2).mul right).pair
    (right.ifEq (Fast.const 0) (Fast.const 0) (liftLeft ((hi.mul c).add (Fast.const 1)))))

private theorem term_fast (hm : Fast m) (hs : Fast s) :
    Fast fun a => terminalScale (m a) (s a) :=
  (Fast.const 1).add (((Fast.const 8).mul hm).mul (hs.add (Fast.const 1)).sq)

private theorem guard_fast (hm : Fast m) (hs : Fast s) :
    Fast fun a => guardWeight (m a) (s a) :=
  (Fast.const 1).add ((term_fast hm hs).mul (((hm.add (Fast.const 1)).mul hs).add (Fast.const 1)))

private theorem marks_fast (hm : Fast m) (hs : Fast s) (hb : Fast b) (hi : Fast i) :
    Fast fun a => marks (m a) (s a) (b a) (i a) := by
  have hx := (hi.add (Fast.const 1)).mul hb
  have he := guard_fast hm hs
  have ht := (Fast.const 4).mul hi
  have hL := (Fast.const 2).mul ((Fast.const 1).add hx)
  have hR := (Fast.const 2).mul ((Fast.const 1).add (hs.sub hx))
  exact (hL.pair ((ht.add (Fast.const 1)).pair (Fast.const 0))).cons
    ((he.pair ((ht.add (Fast.const 2)).pair (Fast.const 0))).cons
    ((hR.pair ((ht.add (Fast.const 3)).pair (Fast.const 0))).cons
    ((he.pair ((ht.add (Fast.const 4)).pair (Fast.const 0))).cons (Fast.const []))))

private theorem regular_fast (hm : Fast m) (hb : Fast b) (hu : Fast us) :
    Fast fun a => regular (m a) (b a) (us a) := by
  unfold regular
  refine Fast.append (Fast.flatMap hu.zipIdx ?_) (Fast.flatMap hm.range ?_)
  · exact arm_fast (liftLeft hm) right.snd right.fst
  · exact marks_fast (liftLeft hm) (liftLeft hu.sum) (liftLeft hb) right

private theorem total_fast (hj : Fast jobs) : Fast fun a => total (jobs a) := by
  unfold total
  exact (Fast.map (k := fun _ j => j.1) hj right.fst).sum

private theorem scale_fast (hm : Fast m) (hs : Fast s) (hw : Fast W) :
    Fast fun a => unitScale (m a) (s a) (W a) :=
  (((Fast.const 1).add hw).mul ((Fast.const 1).add ((hm.add (Fast.const 1)).mul hs))).add
    (Fast.const 1)

private theorem roster_fast (hm : Fast m) (hb : Fast b) (hu : Fast us) :
    Fast fun a => roster (m a) (b a) (us a) := by
  have hj := regular_fast hm hb hu
  have hp := scale_fast hm hu.sum (total_fast hj)
  exact hj.append (((hp.mul (term_fast hm hu.sum)).pair
    ((((Fast.const 4).mul hm).add (Fast.const 2)).pair (Fast.const 0))).cons (Fast.const []))

private theorem minimum_fast (hj : Fast jobs) : Fast fun a => minimumCost (jobs a) := by
  unfold minimumCost
  refine Fast.sum (Fast.map hj (Fast.sum (Fast.map (liftLeft hj) ?_)))
  exact (left.snd.fst.mul right.fst).mul (left.snd.snd.fst.minimum right.snd.fst)

private theorem allowance_fast (hs : Fast s) (hx : Fast x) :
    Fast fun a => allowance (s a) (x a) :=
  (hs.sq.add ((Fast.const 2).mul hs)).add (((Fast.const 2).mul hx).mul (hs.sub hx))

private theorem excess_fast (hm : Fast m) (hs : Fast s) (hb : Fast b) :
    Fast fun a => excess (m a) (s a) (b a) := by
  unfold excess
  refine Fast.sum (Fast.map hm.range ?_)
  exact allowance_fast (liftLeft hs) ((right.add (Fast.const 1)).mul (liftLeft hb))

private theorem limit_fast (hm : Fast m) (hb : Fast b) (hu : Fast us) (hp : Fast P)
    (hc : Fast C) (hj : Fast jobs) :
    Fast fun a => limit (m a) (b a) (us a) (P a) (C a) (jobs a) := by
  have hcredit := hm.mul (Fast.map (k := fun _ i => i ^ 2) hu right.sq).sum
  have hcost := (((hm.add (Fast.const 1)).mul hu.sum).mul (term_fast hm hu.sum)).add
    (excess_fast hm hu.sum hb)
  have hfull := ((minimum_fast hj).add ((Fast.const 2).mul hcost)).add (Fast.const 2)
  exact (((hc.mul hp).mul hfull).sub (((hc.mul hp).mul (Fast.const 2)).mul hcredit)).sub
    (Fast.const 1)

private theorem parents_fast (hj : Fast jobs) : Fast fun a => cloneParents (jobs a) := by
  unfold cloneParents
  refine Fast.flatMap hj.zipIdx ?_
  exact (right.fst.fst.sub (Fast.const 1)).replicate (right.snd.add (Fast.const 1))

private theorem tree_fast (hj : Fast jobs) (hp : Fast P) (hc : Fast C) (hk : Fast K) :
    Fast fun a => tree (jobs a) (P a) (C a) (K a) := by
  have hpar := parents_fast hj
  unfold tree
  refine Fast.pair ((hj.len.add hpar.len).add (Fast.const 1))
    (Fast.pair (Fast.append (Fast.map hj.zipIdx ?_) (Fast.map hpar.zipIdx ?_))
      ((Fast.const 0).pair hk))
  · exact right.fst.snd.snd.pair ((right.snd.add (Fast.const 1)).pair
      ((liftLeft hc).mul (right.fst.snd.fst.ifEq (Fast.const 0) right.fst.fst
        (((liftLeft hp).mul right.fst.snd.fst).mul right.fst.fst))))
  · exact right.fst.pair ((((liftLeft hj.len).add right.snd).add (Fast.const 1)).pair
      (Fast.const 1))

private theorem instance_fast (hm : Fast m) (hb : Fast b) (hu : Fast us) :
    Fast fun a => instanceOf (m a) (b a) (us a) := by
  have hj := roster_fast hm hb hu
  have hp := scale_fast hm hu.sum (total_fast (regular_fast hm hb hu))
  have hc := (Fast.const 1).add ((Fast.const 2).mul (total_fast hj).sq)
  exact tree_fast hj hp hc (limit_fast hm hb hu hp hc hj)

private theorem run_fast : Fast fun p : ThreePartitionInstance => run p.1 p.2 := by
  have hl : Fast fun p : ThreePartitionInstance => p.1 := left
  have hm := hl.len.div (Fast.const 3)
  have hd := hl.len.add (Fast.const 4)
  have hb : Fast fun p : ThreePartitionInstance => quota p.1 p.2 :=
    (Fast.const 3).add (hd.mul right)
  have hu : Fast fun p : ThreePartitionInstance => weights p.1 := by
    unfold weights
    refine Fast.map hl ?_
    exact (Fast.const 1).add ((liftLeft hd).mul right)
  have hno : Fast (fun _ : ThreePartitionInstance =>
      ((0, [], 0, 0) : MinimumLatencyWeightedTreesInstance)) :=
    Fast.const _
  unfold run
  simp only [ite_and]
  exact hl.len.ifEq ((Fast.const 3).mul hm)
    (hu.sum.ifEq (hm.mul hb) (instance_fast hm hb hu) hno) hno

end Generation

private abbrev DataOut :=
  List Bool × List (List Bool × List Bool × List Bool) × List Bool × List Bool

private def output (d : DataOut) : MinimumLatencyWeightedTreesInstance :=
  (d.1.length, d.2.1.map (fun p => (p.1.length, p.2.1.length, p.2.2.length)),
   d.2.2.1.length, d.2.2.2.length)

private theorem output_poly : PolyRaw output := by
  unfold output
  refine PolyRaw.pair (PolyRaw.fst.comp PolyRaw.length) (PolyRaw.pair
    (PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.fst) ?_) (PolyRaw.pair
      (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.length)))
      (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.length)))))
  exact PolyRaw.snd.comp (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.length) (PolyRaw.pair
    (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.length))
    (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.length))))

private theorem output_eq (j : MinimumLatencyWeightedTreesInstance) : output (pack j) = j := by
  rcases j with ⟨n, es, r, k⟩
  change output (unary n, es.map (fun e => (unary e.1, unary e.2.1, unary e.2.2)),
    unary r, unary k) = _
  simp [output, unary, Function.comp_def]

private def readInput (y : List Bool) : ThreePartitionInstance :=
  (bitDecode y).getD ([0], 0)

private theorem read_poly : IsPolyTime readInput := by
  open FrameLoop in
  have h := PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
    polyCanonical_nat) (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    PolyRaw.id ([0], 0)
  convert h using 1
  funext y
  unfold readInput
  cases bitDecode (α := ThreePartitionInstance) y <;> rfl

private def input (p : ThreePartitionInstance × List Bool) : List (List Bool) × List Bool :=
  (p.1.1.map (fun a => clip a p.2), clip p.1.2 p.2)

private theorem input_poly : PolyRaw input := by
  unfold input
  refine PolyRaw.pair (PolyRaw.listMap (PolyRaw.fst.comp PolyRaw.fst) ?_)
    (polyClip (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)
  exact polyClip PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)

private theorem input_eq (i : ThreePartitionInstance) (b : ℕ) :
    input (i, unary b) = pack (i.1.map (fun a => min b a), min b i.2) := by
  change input _ = ((i.1.map (fun a => min b a)).map unary, unary (min b i.2))
  simp [input, clip_eq, unary, Function.comp_def]

/-- The map `run` applied after capping every number of the 3-PARTITION instance at `b`. -/
@[expose] public def cappedRun (b : ℕ) (i : ThreePartitionInstance) :=
  run (i.1.map fun a => min b a) (min b i.2)

/-- The reduction on bit strings: decode, apply `cappedRun b`, and encode the result. -/
@[expose] public def gadget (y : List Bool) (b : ℕ) : List Bool :=
  bitEncode ((bitDecode y).elim (0, [], 0, 0) (cappedRun b))

/-- The gadget is polynomial-time after a polynomial-time map, with a polynomial cap. -/
public theorem gadget_polyTime (f : List Bool → List Bool) (hf : IsPolyTime f)
    (p : Polynomial ℕ) : IsPolyTime fun x => gadget (f x) (p.eval x.length) := by
  obtain ⟨F, hF, eF⟩ := run_fast
  have hi := (PolyRaw.of_bits (hf.comp read_poly)).pair (PolyRaw.of_bits (polyReplicate p))
  have ho := (((hi.comp input_poly).comp hF).comp output_poly).isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  convert ho using 1
  funext x
  let b := p.eval x.length
  change gadget (f x) b = bitEncode (output (F (input (readInput (f x), unary b))))
  rw [input_eq, eF, output_eq]
  unfold readInput gadget
  cases bitDecode (α := ThreePartitionInstance) (f x) with
  | none => simp [run]
  | some i => rfl

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
