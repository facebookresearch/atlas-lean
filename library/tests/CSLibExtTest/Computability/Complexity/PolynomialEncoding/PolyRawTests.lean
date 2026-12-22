/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-! Regression tests for raw polynomial-time maps: concrete maps on lists of naturals and on
pairs built from the combinators, the frame loop on a small list, and decoding with a default. -/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- Successor on every element of a list of naturals.
example : PolyRaw (fun l : List ℕ => l.map (· + 1)) :=
  PolyRaw.listMap (h := fun l => l) (f := fun _ n => n + 1) PolyRaw.id
    (PolyRaw.comp PolyRaw.snd PolyRaw.succ)

example : IsPolyTime (fun l : List ℕ => l.map (· + 1)) :=
  (PolyRaw.listMap (h := fun l => l) (f := fun _ n => n + 1) PolyRaw.id
    (PolyRaw.comp PolyRaw.snd PolyRaw.succ)).isPolyTime

-- Pair each element with the whole list's length (a shared context).
example : PolyRaw (fun l : List ℕ => l.map fun n => (n, l.length)) :=
  PolyRaw.listMap (h := fun l => l) (f := fun l n => (n, l.length)) PolyRaw.id
    (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.length))

-- Swap the components of a pair of naturals.
example : PolyRaw (fun p : ℕ × ℕ => (p.2, p.1)) := PolyRaw.pair PolyRaw.snd PolyRaw.fst

-- Keep the elements below a bound.
example : PolyRaw (fun p : ℕ × List ℕ => p.2.flatMap fun n => if n < p.1 then [n] else []) :=
  PolyRaw.listFlatMap (h := fun p => p.2) (f := fun p n => if n < p.1 then [n] else [])
    PolyRaw.snd
    ((PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.fst))
      PolyRaw.natLt) (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil).congr fun _ => by simp)

-- Disjunction of a list of booleans, as a fold whose accumulator is one bit.
example : PolyRaw (fun p : Bool × List Bool => p.2.foldl (fun c b => c || b) p.1) :=
  PolyRaw.foldl (PolyRaw.boolOp (· || ·) PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun _ _ => by simp [PolyRaw.encode_bool])

example : PolyRaw (fun l : List ℕ => l.zipIdx) := PolyRaw.zipIdx

example : PolyRaw (fun p : List ℕ × List Bool => p.1.zip p.2) := PolyRaw.zip

example : PolyRaw (fun L : List (List ℕ) => L.flatten) := PolyRaw.flatten

example : PolyRaw (fun l : List Bool => List.range l.length) := PolyRaw.rangeLength

example : PolyRaw (fun l : List ℕ => l ++ [0] ++ l) :=
  PolyRaw.append (PolyRaw.append PolyRaw.id (PolyRaw.singleton (PolyRaw.const 0))) PolyRaw.id

-- The range below the first component, bounded by the input length.
example : PolyRaw (fun p : ℕ × List Bool => List.range (min p.1 p.2.length)) := by
  refine PolyRaw.range (g := fun p : ℕ × List Bool => min p.1 p.2.length)
    ((PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.fst
      (PolyRaw.comp PolyRaw.snd PolyRaw.length)) PolyRaw.natLt) PolyRaw.fst
      (PolyRaw.comp PolyRaw.snd PolyRaw.length)).congr fun p => ?_) Polynomial.X fun p => ?_
  · by_cases h : p.1 < p.2.length <;> simp [h] <;> omega
  · have := PolyRaw.length_le_encode_list p.2
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append]
    omega

-- The frame loop that appends every payload as a frame reproduces the list.
example : frameLoop (fun s => afterFrame (afterFrame (afterFrame s)) ++
    delimit (firstFrame (afterFrame s)))
    (loopState [] ([[true], [false, true]].map delimit).flatten [] []) =
      ([[true], [false, true]].map delimit).flatten := by
  rw [frameLoop_frames]
  decide

-- Decoding a pair of naturals and adding one to the first, with default `0`.
example : IsPolyTime (fun x : List Bool =>
    (bitDecode (α := ℕ × ℕ) x).elim 0 fun p => p.1 + 1) :=
  PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    (PolyRaw.comp PolyRaw.fst PolyRaw.succ) 0

example : PolyCanonical (List (ℕ × Bool)) :=
  polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool)

example : IsPolyTime fun x : List Bool => List.replicate (x.length ^ 2 + 3) true := by
  convert polyReplicate (Polynomial.X ^ 2 + Polynomial.C 3) using 3 with x
  simp
