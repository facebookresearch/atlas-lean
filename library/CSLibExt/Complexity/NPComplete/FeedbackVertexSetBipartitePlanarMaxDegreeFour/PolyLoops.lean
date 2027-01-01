/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Emitter
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.PolyArithmetic

/-!
# Polynomial-time enumeration of the links

Both dimensions are lengths of actual lists. The only other loop ranges over a fixed list,
so neither the disk offsets nor the sixteen internal link types need input encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Cslib.Complexity.PolynomialEncoding

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private theorem fixed {I : Type} (l : List I) (f : A → I → List B)
    (h : ∀ i, PolyRaw (fun a => f a i)) : PolyRaw (fun a => l.flatMap (f a)) := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons i l ih => exact (h i).append ih

/-- A grid loop is raw polynomial-time if the two lists giving its dimensions and the
output for a single indexed cell with the original input are raw polynomial-time. -/
public theorem poly_rectangle {x y : A → List Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (f : A → ℕ → ℕ → List B)
    (h : PolyRaw (fun p : (A × ℕ) × ℕ => f p.1.1 p.1.2 p.2)) :
    PolyRaw (fun a => rectangle (x a).length (y a).length (f a)) := by
  apply PolyRaw.listFlatMap (f := fun a i => (List.range (y a).length).flatMap (f a i))
    (hx.comp PolyRaw.rangeLength)
  exact PolyRaw.listFlatMap (f := fun p j => f p.1 p.2 j)
    (PolyRaw.fst.comp (hy.comp PolyRaw.rangeLength)) h

private theorem poly_each {x y : A → List Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (f : A → ℕ → ℕ → Offset → List B)
    (h : ∀ o, PolyRaw (fun p : (A × ℕ) × ℕ => f p.1.1 p.1.2 p.2 o)) :
    PolyRaw (fun a => each (x a).length (y a).length (f a)) := by
  apply poly_rectangle hx hy (fun a i j => offsets.flatMap (f a i j))
  exact fixed offsets (fun p : (A × ℕ) × ℕ => f p.1.1 p.1.2 p.2) h

private theorem poly_local {n i j : A → ℕ} (hn : PolyRaw n) (hi : PolyRaw i) (hj : PolyRaw j)
    (o : Offset) : PolyRaw (fun x => localPairs (n x) (i x) (j x) o) := by
  unfold localPairs
  simp_rw [List.map_eq_flatMap]
  apply fixed
  intro k
  exact PolyRaw.singleton ((poly_label hn hi hj o (Fan.internal k).1).pair
    (poly_label hn hi hj o (Fan.internal k).2))

private theorem poly_cross {m n i j k l : A → ℕ} {bits : A → List Bool}
    (hm : PolyRaw m) (hn : PolyRaw n) (hb : PolyRaw bits) (hi : PolyRaw i) (hj : PolyRaw j)
    (o : Offset) (hk : PolyRaw k) (hl : PolyRaw l) (o' : Offset) :
    PolyRaw (fun x => crossPairs (m x) (n x) (bits x) (i x) (j x) o (k x) (l x) o') := by
  have h := (poly_label hn hi hj o (Fan.port (Board.ports o o').1)).pair
    (poly_label hn hk hl o' (Fan.port (Board.ports o o').2))
  exact PolyRaw.ite (poly_test hm hn hb hi hj o hk hl o')
    (PolyRaw.cons h (PolyRaw.singleton h)) PolyRaw.nil

/-- The numbered link list of a matrix is raw polynomial-time when the two unary dimensions
and the matrix payload are raw polynomial-time. -/
public theorem poly_pairs {x y bits : A → List Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (hb : PolyRaw bits) :
    PolyRaw (fun a => pairs (matrix (x a).length (y a).length (bits a))) := by
  simp_rw [pairs_eq]
  apply PolyRaw.append
  · apply poly_each hx hy (fun a => localPairs (y a).length)
    intro o
    exact poly_local ((PolyRaw.fst.comp PolyRaw.fst).comp (hy.comp PolyRaw.length))
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd o
  · apply poly_each hx hy (fun a i j o => each (x a).length (y a).length
      (crossPairs (x a).length (y a).length (bits a) i j o))
    intro o
    have orig : PolyRaw (fun p : (A × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
    apply poly_each (orig.comp hx) (orig.comp hy) (fun p =>
      crossPairs (x p.1.1).length (y p.1.1).length (bits p.1.1) p.1.2 p.2 o)
    intro o'
    have prev : PolyRaw (fun p : (((A × ℕ) × ℕ) × ℕ) × ℕ => p.1.1) :=
      PolyRaw.fst.comp PolyRaw.fst
    have a := prev.comp orig
    exact poly_cross (a.comp (hx.comp PolyRaw.length)) (a.comp (hy.comp PolyRaw.length))
      (a.comp hb) (prev.comp (PolyRaw.fst.comp PolyRaw.snd)) (prev.comp PolyRaw.snd) o
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd o'

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
