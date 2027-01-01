/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Ordinal
public import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-!
# Reading a Karp graph word

On the family of encoded triples, a two-state scan counts the first run of ones.
Dropping those bits and the next bit exposes the next field. The computation is total
also on malformed words; the outer reduction checks validity separately.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

/-- Header fields and adjacency data, with no restriction on their sizes. -/
abbrev Input := ℕ × ℕ × Word

/-- The word containing the two unary header fields followed by all pair bits. -/
def source (x : Input) := encodeKG x.1 x.2.1 x.2.2

private def run (q b : Bool) : Bool × Word :=
  if q && b then (true,[false]) else (false,[])

private theorem prefixLength (n : ℕ) (w : Word) :
    scan run (fun _ => []) true (List.replicate n true ++ false :: w) = List.replicate n false := by
  have empty (l : Word) : scan run (fun _ => []) false l = [] := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [scan,run,ih]
  induction n with
  | zero => simp [scan,run,empty]
  | succ n ih => simp [List.replicate_succ,scan,run,ih]

private theorem splitField {X : Type} {c f : X → Word} {n : X → ℕ}
    (h : Writes c (fun x => List.replicate (n x) true ++ false :: f x)) :
    Counts c n ∧ Writes c f := by
  have k : Counts c n := (h.map (polyScan run (fun _ => []) true)).length.congr
    fun _ => by rw [prefixLength,List.length_replicate]
  refine ⟨k,(h.drop (k.add (num c 1))).congr ?_⟩
  intro x
  have d := List.drop_left (l₁ := List.replicate (n x) true) (l₂ := false :: f x)
  rw [List.length_replicate] at d
  rw [← List.drop_drop,d]
  rfl

/-- Read the requested cover size, the graph size and the pair bits from an encoded triple. -/
theorem header : Counts source Prod.fst ∧ Counts source (fun x => x.2.1) ∧
    Writes source (fun x => x.2.2) := by
  have h := splitField (n := Prod.fst) (f := fun x : Input =>
    List.replicate x.2.1 true ++ false :: x.2.2) (input source)
  exact ⟨h.1,splitField h.2⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
