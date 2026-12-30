/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Ribbon
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Unary
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Computing the other end of a track

Read the unary header, then recover a signed key from the padded mask. Test cyclic
succession by searching for a smaller rank. This gives a polynomial test for the graph
of the partner function even though its definition uses choice.
-/

@[expose] public section

open MetaMathlibExt ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine

open DominatingSetPartialGrid.PadDense Cslib.Complexity.DenseSAT

/-- Length of the initial run of true bits, stopping at the first false bit or end. -/
def runLength (w : List Bool) : ℕ :=
  (scan (fun q b => (q && b, if q && b then [false] else [])) (fun _ => []) true w).length

/-- Bits after the first false bit, or empty when it is absent. -/
def rest (w : List Bool) := w.drop (runLength w + 1)

private theorem header (n : ℕ) (w : List Bool) :
    runLength (List.replicate n true ++ false :: w) = n ∧
    rest (List.replicate n true ++ false :: w) = w := by
  have stop (u : List Bool) :
      scan (fun q b => (q && b, if q && b then [false] else [])) (fun _ => []) false u = [] := by
    induction u <;> simp_all [scan]
  have len : runLength (List.replicate n true ++ false :: w) = n := by
    induction n with
    | zero =>
      change (scan _ _ false w).length = 0
      rw [stop]
      rfl
    | succ n ih => simpa [runLength, List.replicate_succ, scan] using ih
  refine ⟨len, ?_⟩
  rw [rest, len, ← List.drop_drop]
  have hd := @List.drop_left Bool (List.replicate n true) (false :: w)
  rw [List.length_replicate] at hd
  rw [hd]
  rfl

/-- Interpret two unary fields as width in variables and number of clauses. An
unterminated field consumes all remaining bits, and missing fields have length zero. -/
def parse (w : List Bool) : Triples :=
  Chain.table (runLength (rest w)) (runLength w) (rest (rest w))

/-- The table always includes its tautological row, even on arbitrary input. -/
theorem positive (w : List Bool) : 0 < (parse w).count := Nat.succ_pos _

/-- Reading the output of the dense padding machine preserves dense satisfiability
on all strings, including those that decode to the empty formula. -/
theorem accepts_pad (w : List Bool) : (∃ a, (parse (padDense w)).accepts a) ↔ SAT w := by
  rw [padDense]
  dsimp only
  split
  next h =>
    rw [List.isEmpty_iff] at h
    exact iff_of_true Chain.empty ⟨[], by simp [h, cnfSat]⟩
  next h =>
    rw [parse, (header _ _).1, (header _ _).2, (header _ _).1, (header _ _).2]
    exact Chain.padded_iff (decodeCNF_nonempty_length (Bool.eq_false_iff.mpr h)).2
      (decodeCNF_clause_length_le w)

variable {f : List Bool → List Bool} {i j c d : List Bool → ℕ}

private theorem lengthTime (hf : IsPolyTime f) : PolyCount fun w => runLength (f w) :=
  PolyCount.length (hf.comp (polyScan (fun q b => (q && b, if q && b then [false] else []))
    (fun _ => []) true))

private theorem restTime (hf : IsPolyTime f) : IsPolyTime fun w => rest (f w) :=
  dropBits hf ((lengthTime hf).add (.const 1))

/-- The size of the triple table for a polynomial-time string is computable in unary. -/
theorem countTime (hf : IsPolyTime f) : PolyCount fun w => (parse (f w)).count :=
  ((lengthTime (restTime hf)).mul ((PolyCount.const 2).mul (lengthTime hf))).add (.const 1)

private theorem bitTime (hf : IsPolyTime f) (hi : PolyCount i) :
    Test fun w => (f w).getD (i w) false = true := by
  simpa [Test, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD] using
    polyHead (dropBits hf hi)

private def Token (g : List Bool → ℕ × Bool) :=
  (PolyCount fun w => (g w).1) ∧ Test fun w => (g w).2 = true

private theorem tokenIf {p : List Bool → Prop} [DecidablePred p] (hp : Test p)
    {x y : List Bool → ℕ × Bool} (hx : Token x) (hy : Token y) :
    Token fun w => if p w then x w else y w := by
  constructor
  · simpa only [apply_ite Prod.fst] using hp.count hx.1 hy.1
  apply ((hp.both hx.2).either (hp.neg.both hy.2)).congr
  intro w
  by_cases h : p w <;> simp [h]

private theorem cutTime (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount fun w => Chain.cut (i w) (j w) :=
  (testBy ((remainder hj ((PolyCount.const 2).mul hi)).eq (.const 0))).count (.const 0)
    (((PolyCount.const 1).add hi).add hj)

private theorem entryTime (hf : IsPolyTime f) (hi : PolyCount i) :
    Token fun w => (parse (f w)).entry (i w) := by
  have hn := lengthTime hf
  have hs := quotient hi (.const 3)
  have hk := remainder hi (.const 3)
  have hw := (PolyCount.const 2).mul hn
  have hj := remainder hs hw
  have no : Test fun _ => false = true :=
    (testBy (PolyCount.eq (.const 0) (.const 1))).congr fun _ => by simp
  refine tokenIf (less hs ((lengthTime (restTime hf)).mul hw)) ?_
    ⟨.const 0, (testBy (hk.eq (.const 2))).congr fun _ => by simp⟩
  refine tokenIf (testBy (hk.eq (.const 0))) ⟨cutTime hn hs, no⟩ ?_
  refine tokenIf (testBy (hk.eq (.const 1))) ?_ ⟨cutTime hn (hs.add (.const 1)), ?_⟩
  · refine tokenIf (bitTime (restTime (restTime hf)) hs)
      ⟨(PolyCount.const 1).add (quotient hj (.const 2)), ?_⟩ ⟨.const 0, no⟩
    exact (testBy ((remainder hj (.const 2)).eq (.const 0))).neg.congr fun _ => by simp
  exact (testBy ((remainder (hs.add (.const 1)) hw).eq (.const 0))).neg.congr fun _ => by simp

private theorem portTime (hf : IsPolyTime f) (hi : PolyCount i) (b : Bool) :
    PolyCount fun w => (parse (f w)).port (i w) b := by
  have flip : Test fun w => (b ^^ ((parse (f w)).entry (i w)).2) = true := by
    cases b
    · simpa using (entryTime hf hi).2
    simpa using (entryTime hf hi).2.neg
  have hk := remainder hi (.const 3)
  exact ((PolyCount.const 6).mul (quotient hi (.const 3))).add
    ((testBy (hk.eq (.const 0))).count (flip.count (.const 2) (.const 0))
      ((testBy (hk.eq (.const 1))).count (flip.count (.const 1) (.const 3))
        (flip.count (.const 5) (.const 4))))

private theorem rankTime (hf : IsPolyTime f) (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount fun w => Triples.rank (3 * (parse (f w)).count) (i w) (j w) :=
  (less hi hj).count hj (((PolyCount.const 3).mul (countTime hf)).add hj)

private theorem nextTime (hf : IsPolyTime f) (hi : PolyCount i) (hj : PolyCount j) :
    Test fun w => (parse (f w)).Next (i w) (j w) := by
  have h := polyAfterFrame.comp hf
  have hk := PolyCount.length polyFirstFrame
  have bad := bounded (r := fun w k =>
      ((parse (f w)).entry (i w)).1 = ((parse (f w)).entry k).1 ∧
        Triples.rank (3 * (parse (f w)).count) (i w) k <
          Triples.rank (3 * (parse (f w)).count) (i w) (j w))
    ((PolyCount.const 3).mul (countTime hf))
    ((testBy ((entryTime h (shift hi)).1.eq (entryTime h hk).1)).both
      (less (rankTime h (shift hi) hk) (rankTime h (shift hi) (shift hj))))
  apply ((testBy ((entryTime hf hi).1.eq (entryTime hf hj).1)).both bad.neg).congr
  intro w
  simp [Triples.Next]

private theorem linkTime (hf : IsPolyTime f) (hc : PolyCount c) (hd : PolyCount d) :
    Test fun w => (parse (f w)).Link (c w) (d w) := by
  have hn := (PolyCount.const 3).mul (countTime hf)
  have h := polyAfterFrame.comp (polyAfterFrame.comp hf)
  have hj := PolyCount.length polyFirstFrame
  have hi := shift hj
  unfold Triples.Link
  apply bounded hn
  apply bounded (shift hn)
  exact (nextTime h hi hj).both ((testBy ((portTime h hi true).eq (shift (shift hc)))).both
    (testBy ((portTime h hj false).eq (shift (shift hd)))))

/-- Given a polynomial-time string and a polynomial-time unary column, its partner
is computable in unary in polynomial time. Out-of-range columns are fixed. -/
theorem mateTime (hf : IsPolyTime f) (hc : PolyCount c) :
    PolyCount fun w => (parse (f w)).mate (c w) := by
  have hn := (PolyCount.const 6).mul (countTime hf)
  apply select ((hn.add hc).add (.const 1))
  · intro w
    by_cases e : c w < 6 * (parse (f w)).count
    · have := (Triples.mate_spec e).1
      omega
    rw [Triples.mate, dite_eq_right e]
    omega
  have h := polyAfterFrame.comp hf
  have hi := shift hc
  have hj := PolyCount.length polyFirstFrame
  have inside := less hi (shift hn)
  apply ((inside.both ((linkTime h hi hj).either (linkTime h hj hi))).either
    (inside.neg.both (testBy (hi.eq hj)))).congr
  intro w
  by_cases e : c (afterFrame w) < 6 * (parse (f (afterFrame w))).count
  · simp [e, Triples.mate_iff e, Triples.Pair]
  simp [e, Triples.mate]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine
