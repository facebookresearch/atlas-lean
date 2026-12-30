/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Prices
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic

/-!
# From the unary graph string to the encoded folding instance
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

abbrev Tallies := Bits × List (Bits × Bits)

def unpackGraph (g : Tallies) : GraphData := (g.1, g.2.map fun p => (p.1.length, p.2.length))

def tick (s : Fin 3) (b : Bool) : Fin 3 × Bits :=
  if b then
    let one := [true,true,true,true,true,false]
    (s, if s = 1 then one.flatMap fun x => [true,x] else one)
  else if s = 1 then (2,[true,false]) else (1,[false])

def stream := scan tick (fun _ => [])

theorem stream_graph (n : ℕ) (es : Edges) :
    stream 0 (encodeE n es) = bitEncode (ones n, es.map fun e => (ones e.1, ones e.2)) := by
  let block (e : ℕ × ℕ) := ones e.1 ++ false :: (ones e.2 ++ [false])
  have next (j : ℕ) (r : Bits) : stream 2 (ones j ++ false :: r) =
      delimit (bitEncode (ones j)) ++ stream 1 r := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change [true,true,true,true,true,false] ++ stream 2 (ones j ++ false :: r) = _
      rw [ih]; rfl
  have edge (u v : ℕ) (r : Bits) : stream 1 (block (u,v) ++ r) =
      delimit (bitEncode (ones u, ones v)) ++ stream 1 r := by
    induction u with
    | zero =>
      simp only [block, List.append_assoc, List.cons_append, List.nil_append]
      change [true,false] ++ stream 2 (ones v ++ false :: r) = _
      rw [next]; rfl
    | succ u ih =>
      change (tick 1 true).2 ++ stream 1 (block (u,v) ++ r) = _
      rw [ih]; rfl
  have list (xs : Edges) : stream 1 (xs.flatMap block) =
      bitEncode (xs.map fun e => (ones e.1, ones e.2)) := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [List.flatMap_cons, edge e.1 e.2, ih, List.map_cons, PolyRaw.encode_cons]
  change stream 0 (ones n ++ false :: es.flatMap block) = _
  induction n with
  | zero =>
    change [false] ++ stream 1 (es.flatMap block) = _
    rw [list]; rfl
  | succ n ih =>
    change (tick 0 true).2 ++ stream 0 (ones n ++ false :: es.flatMap block) = _
    rw [ih]; rfl

theorem encode_poly : IsPolyTime (fun s : List Bool => bitEncode (input s).problem) := by
  have u : PolyRaw unpackGraph := PolyRaw.fst.pair (PolyRaw.snd.listMap
    (f := fun (_ : Tallies) (a : Bits × Bits) => (a.1.length, a.2.length))
    ((PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)))
  obtain ⟨F, hF, eq⟩ := u.comp preparedGraph.problem
  have h (n : ℕ) (es : Edges) :
      F (stream 0 (encodeE n es)) = bitEncode (ofGraph n es).problem := by
    rw [stream_graph, eq]
    simp only [unpackGraph, List.map_map, Function.comp_def, ones, List.length_replicate,
      Prod.mk.eta]
    rw [List.map_id']
  have scanPoly : IsPolyTime (stream 0) := polyScan _ _ _
  have he : (fun s => bitEncode (input s).problem) = fun s => F (stream 0 (reduceCol s)) := by
    funext s
    unfold input reduceCol
    split <;> simp only [toCol, noCol, decodeE_encodeE, Option.getD_some, h]
  rw [he]
  exact (isPolyTime_reduceCol.comp scanPoly).comp hF

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
