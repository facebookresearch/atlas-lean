/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Stars
public import MathlibExt.GroupTheory.NielsenLengths.Alignments

/-!
# Lengths in increasing rank

Use ranks `n + 10`, keeping the first five generators available for all
nonempty overlaps. For two disjoint triples shift the second copy by
three. Only convergence on words of length at most four is required.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths

/-- One oriented move in a word on five generators. -/
abbrev Step := (Fin 5 × Bool) × (Fin 5 × Bool)

/-- The positive move from label 0 to label 1. -/
def initial : Step := ((0,true),(1,true))

/-- The four signed moves in order from `i` to `j`. -/
def fourSigns (i j : Fin 5) : Odd.Word :=
  [((i,true),(j,true)), ((i,true),(j,false)), ((i,false),(j,true)), ((i,false),(j,false))]

/-- The sum of twice the cost of the initial move minus the cost from the initial move to
each of the eight moves on the edge joining `i` and 2. -/
def starValue (D : Cost) (i : Fin 5) : ℝ :=
  ((fourSigns i 2 ++ fourSigns 2 i).map fun t =>
    2 * cost D [initial] - cost D (Alignments.backwards [initial] ++ [t])).sum

/-- A sequence of normalized displacements in ranks `n + 10`, on finite
Euclidean coordinate spaces that may vary with `n`. -/
structure Sequence where
  /-- Coordinate sets for the real representations. -/
  Ω : ℕ → Type
  /-- Each coordinate set is finite. -/
  finite : ∀ n, Fintype (Ω n)
  /-- The affine displacement at each rank. -/
  d : ∀ n, letI := finite n
    Displacement (MulAut (FreeGroup (Fin (n + 10)))) (EuclideanSpace ℝ (Ω n))
  /-- Vanishing on signed permutations, unit length for moves between distinct indices,
  and zero total displacement over ordered pairs of signed letters. -/
  norm : ∀ n, letI := finite n; Normalized (d n)

namespace Sequence

/-- Include the five labels as the initial segment in rank `n + 10`. -/
def first (n : ℕ) : Fin 5 ↪ Fin (n + 10) := Fin.castLEEmb (by omega)

/-- Include the five labels shifted by three, so the initial three now
occupy slots 3, 4 and 5. -/
def second (n : ℕ) : Fin 5 ↪ Fin (n + 10) :=
  ⟨fun i => ⟨i.val + 3, by omega⟩, by intro i j h; apply Fin.ext; simpa using congrArg Fin.val h⟩

/-- Displacement of an embedded word at rank `n + 10`. -/
def vec (s : Sequence) (n : ℕ) (e : Fin 5 ↪ Fin (n + 10)) (w : Odd.Word) :
    EuclideanSpace ℝ (s.Ω n) :=
  letI := s.finite n
  (s.d n).vec (extend e (evaluate w))

/-- Along a nontrivial filter tending to infinity the squared displacements
on the first five labels converge to `cost D` for all words of length at most four. -/
structure Limits (s : Sequence) (l : Filter ℕ) (D : Cost) : Prop where
  /-- The filter is nontrivial. -/
  ne : l.NeBot
  /-- Ranks tend to infinity. -/
  top : l ≤ Filter.atTop
  /-- Convergence on words of length at most four. -/
  tend : ∀ w : Odd.Word, w.length ≤ 4 →
    Filter.Tendsto (fun n => letI := s.finite n; ‖s.vec n (first n) w‖ ^ 2) l (nhds (cost D w))

/-- Displacements of any two coded base words on the two disjoint triples
have inner product tending to zero along `l`. -/
def Apart (s : Sequence) (l : Filter ℕ) : Prop :=
  ∀ x y : ℕ, Filter.Tendsto (fun n => letI := s.finite n
    inner ℝ (s.vec n (first n) (Odd.baseWord x)) (s.vec n (second n) (Odd.baseWord y)))
    l (nhds 0)

/-- The star equations at 0 and 1 and the three-move identity when the last
two moves use four distinct indices. -/
def Equations (D : Cost) : Prop :=
  (∀ i : Fin 5, i = 0 ∨ i = 1 → starValue D i = 0) ∧
  ∀ w a b : Step, Four a.1.1 a.2.1 b.1.1 b.2.1 →
    cost D [w,a,b] - cost D [w,a] - cost D [w,b] + cost D [w] = 0

end Sequence

end MathlibExt.NielsenLengths
