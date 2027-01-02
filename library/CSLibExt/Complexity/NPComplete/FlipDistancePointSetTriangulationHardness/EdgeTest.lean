/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.LocalTest

/-!
# Polynomial-time tests for the edges of a filling

The input supplies the bits of the final paths. For the initial drawing use the same
construction with a constant false test. Each local witness consists of at most one
pair index, a row selector and two positions, or a cap index and two positions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n : X → ℕ} {a b : ∀ x, Vertex (n x)}
  {f : ∀ x, Slot (n x) → Bool}

/-- A polynomial test for the bit at the current pair index. -/
def Bits (c : X → Word) (f : ∀ x, Slot (n x) → Bool) :=
  Checks (push c (pairsCount ∘ n)) (fun u => f u.1 u.2 = true)

/-- Preserve access to the bits under one more frame by repacking the index. -/
theorem Bits.up (h : Bits c f) (m : X → ℕ) :
    Bits (n := n ∘ Sigma.fst) (push c m) (fun u => f u.1) := by
  let s (u : Σ x, Fin (m x)) := pairsCount (n u.1)
  have e := (index (push c m) s).unary.pack ((outer c m).up s)
  exact Checks.pull h (u := fun v : Σ u, Fin (s u) => ⟨v.1.1,v.2⟩) e

private theorem fan {m : X → ℕ} {i j : ∀ x, Fin (m x)} (q : ℕ)
    (hi : Counts c (fun x => (i x).val)) (hj : Counts c (fun x => (j x).val)) :
    Checks c (fun x => Spoke 0 q (i x) (j x)) := by
  have s := (hi.eq (num _ 0)).both ((num _ q).le hj)
  have t := (hi.eq (num _ 1)).both (hj.le (num _ q))
  exact ((num _ 0).le hi).both ((hi.lt hj).both
    ((hj.eq (hi.add (num _ 1))).either (s.either t)))

private theorem capPiece (hn : Counts c n) (ha : Indexed c a) (hb : Indexed c b) :
    Checks c (fun x => ∃ u i j, Spoke 0 2 i j ∧ a x = tip u i ∧ b x = tip u j) := by
  let s (u : Σ x, Fin (n x)) := depth (n u.1) + 2
  let z (u : Σ y, Fin (s y)) := s u.1
  have d := (hn.up n).depth.add (num _ 2)
  apply anyFin hn
  apply anyFin d
  apply anyFin (d.up s)
  have h := ((hn.up n).up s).up z
  have u := ((index c n).up s).up z
  have i := (index (push c n) s).up z
  have j := index (push (push c n) s) z
  have l := capIndex (u := fun w => w.1.1.2) (i := fun w => w.1.2) h u i
  have r := capIndex (u := fun w => w.1.1.2) (i := fun w => w.2) h u j
  exact (fan (m := fun w => z w.1) (i := fun w => w.1.2) (j := fun w => w.2) 2 i j).both
    ((((ha.up n).up s).up z).eq l |>.both ((((hb.up n).up s).up z).eq r))

private theorem crescent (hn : Counts c n) (ha : Indexed c a) (hb : Indexed c b) :
    Checks c (fun x => ∃ e r i j, Spoke 0 1 i j ∧ a x = rowPt e r i ∧ b x = rowPt e r j) := by
  let m := pairsCount ∘ n
  let s (u : Σ x, Fin (m x)) := span (n u.1) + 1
  let z (u : Σ y, Fin (s y)) := s u.1
  have d := (hn.up m).span.add (num _ 1)
  apply anyFin hn.pairs
  apply anyBool
  intro r
  apply anyFin d
  apply anyFin (d.up s)
  have h := ((hn.up m).up s).up z
  have e := ((index c m).up s).up z
  have i := (index (push c m) s).up z
  have j := index (push (push c m) s) z
  have p := rowIndex (e := fun w => w.1.1.2) (i := fun w => w.1.2) h e r i
  have q := rowIndex (e := fun w => w.1.1.2) (i := fun w => w.2) h e r j
  exact (fan (m := fun w => z w.1) (i := fun w => w.1.2) (j := fun w => w.2) 1 i j).both
    ((((ha.up m).up s).up z).eq p |>.both ((((hb.up m).up s).up z).eq q))

private theorem bridge (hn : Counts c n) (ha : Indexed c a) (hb : Indexed c b) (hf : Bits c f) :
    Checks c (fun x => ∃ e i j, PathPair (f x e) i j ∧
      a x = rowPt e true i ∧ b x = rowPt e false j) := by
  let m := pairsCount ∘ n
  let s (u : Σ x, Fin (m x)) := span (n u.1) + 1
  let z (u : Σ y, Fin (s y)) := s u.1
  have d := (hn.up m).span.add (num _ 1)
  apply anyFin hn.pairs
  apply anyFin d
  apply anyFin (d.up s)
  have h := ((hn.up m).up s).up z
  have e := ((index c m).up s).up z
  have i := (index (push c m) s).up z
  have j := index (push (push c m) s) z
  have p := rowIndex (e := fun w => w.1.1.2) (i := fun w => w.1.2) h e true i
  have q := rowIndex (e := fun w => w.1.1.2) (i := fun w => w.2) h e false j
  have hit := (Checks.up hf s).up z
  have miss := hit.neg.congr (q := fun w => (!f w.1.1.1 w.1.1.2) = true) fun _ => by simp
  apply Checks.both _ ((((ha.up m).up s).up z).eq p |>.both ((((hb.up m).up s).up z).eq q))
  exact ((i.eq (endIndex h miss)).either (j.eq (endIndex h hit))).congr
    fun _ => or_congr Fin.ext_iff.symm Fin.ext_iff.symm

/-- Test all three alternatives in the directed local edge definition. -/
theorem localEdge (hn : Counts c n) (ha : Indexed c a) (hb : Indexed c b) (hf : Bits c f) :
    Checks c (fun x => LocalEdge (f x) (a x) (b x)) :=
  (capPiece hn ha hb).either ((crescent hn ha hb).either (bridge hn ha hb hf))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
