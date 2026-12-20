/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DistanceBlockDeterminant
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import all Mathlib.LinearAlgebra.Matrix.Array
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open SimpleGraph SimpleGraph.DistanceBlocks Matrix

private abbrev Wing := Unit ⊕ Fin 2
private abbrev Wings := Unit ⊕ (Fin 2 ⊕ Fin 2)
private def tag : Wings → Option Bool := Sum.elim (fun _ => none)
  (Sum.elim (fun _ => some false) (fun _ => some true))
private def bow : SimpleGraph Wings :=
  fromRel (fun x y => tag x = none ∨ tag y = none ∨ tag x = tag y)
private lemma cut (i j : Fin 2) : ¬bow.Adj (.inr (.inl i)) (.inr (.inr j)) := by
  simp [bow, fromRel_adj, tag]
private lemma con : bow.Connected := by
  refine bow.connected_iff_exists_forall_reachable.mpr ⟨.inl (), ?_⟩
  rintro (⟨⟩ | (i | j))
  · exact Reachable.refl _
  · apply Adj.reachable; simp [bow, tag, fromRel_adj]
  · apply Adj.reachable; simp [bow, tag, fromRel_adj]
private abbrev L := bow.comap (Sum.map id Sum.inl : Wing → Wings)
private abbrev R := bow.comap (Sum.map id Sum.inr : Wing → Wings)
private lemma wings : L = ⊤ ∧ R = ⊤ := by
  constructor <;> apply SimpleGraph.ext <;> funext x y <;> apply propext <;>
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [L, R, bow, tag, fromRel_adj, comap_adj]
private def triTable : Matrix (Fin 3) (Fin 3) ℤ := of fun i j => if i = j then 0 else 1
private lemma tri : signature (⊤ : SimpleGraph Wing) = ⟨3, 2⟩ := by
  let e : Fin 3 ≃ Wing :=
    ((finSuccEquiv 2).trans (Equiv.optionEquivSumPUnit _)).trans (Equiv.sumComm ..)
  rw [table_certificate (⊤ : SimpleGraph Wing) e triTable (by
    intro i j; by_cases eq : i = j
    · simp [triTable, eq]
    · simp [triTable, eq, dist_top_of_ne (e.injective.ne eq)])]
  apply TrivSqZeroExt.ext <;> decide +kernel

-- The two distances are computed in the restricted graphs.
example : signature bow = ⟨9, 12⟩ := by
  have halves : Decomposes bow [signature L, signature R] :=
    .cut bow con cut (.atom L (wings.1 ▸ connected_top)) (.atom R (wings.2 ▸ connected_top))
  rw [signature_product halves, wings.1, wings.2, tri]; apply TrivSqZeroExt.ext <;> decide +kernel

-- The complete split graph K_3 joined to four independent vertices has a singular distance
-- matrix with *nonzero* cofactor sum. Its (3,4)-block sizes are not the cut decomposition.
private def splitGraph : SimpleGraph (Fin 7) := fromRel (fun i j => i.val < 3 ∨ j.val < 3)
private def splitTable : Matrix (Fin 7) (Fin 7) ℤ := of fun i j =>
  if i = j then 0 else if i.val < 3 ∨ j.val < 3 then 1 else 2
private lemma edge0 {i : Fin 7} (h : i ≠ 0) : splitGraph.Adj 0 i := by
  simp [splitGraph, fromRel_adj, h.symm]
private lemma splitConn : splitGraph.Connected := by
  refine splitGraph.connected_iff_exists_forall_reachable.mpr ⟨0, fun i => ?_⟩
  by_cases hi : i = 0
  · subst i; exact Reachable.refl _
  · exact (edge0 hi).reachable
private lemma split_entries (i j : Fin 7) : splitTable i j = (splitGraph.dist i j : ℤ) := by
  by_cases eq : i = j
  · simp [splitTable, eq]
  by_cases adj : i.val < 3 ∨ j.val < 3
  · have e : splitGraph.Adj i j := (fromRel_adj ..).mpr ⟨eq, Or.inl adj⟩
    simp [splitTable, eq, adj, splitGraph.dist_eq_one_iff_adj.mpr e]
  · have hi : i ≠ 0 := fun e => adj (Or.inl (by simp [e]))
    have hj : j ≠ 0 := fun e => adj (Or.inr (by simp [e]))
    have tri := splitConn.dist_triangle (u := i) (v := 0) (w := j)
    rw [splitGraph.dist_eq_one_iff_adj.mpr (edge0 hi).symm,
      splitGraph.dist_eq_one_iff_adj.mpr (edge0 hj)] at tri
    have nz := (splitConn.dist_eq_zero_iff (u := i) (v := j)).not.mpr eq
    have notOne : splitGraph.dist i j ≠ 1 := by
      intro h; have e := splitGraph.dist_eq_one_iff_adj.mp h
      rcases (fromRel_adj ..).mp e with ⟨_, p | p⟩; exact adj p; exact adj p.symm
    have two : splitGraph.dist i j = 2 := by omega
    simp [splitTable, eq, adj, two]
private lemma singularPiece : signature splitGraph = ⟨-16, 0⟩ := by
  rw [table_certificate splitGraph (Equiv.refl _) splitTable split_entries]
  apply TrivSqZeroExt.ext <;> decide +kernel

-- The algebraic theorem also works for directed tables and over a ring with zero divisors.
private def m : Matrix (Fin 2) (Fin 2) (ZMod 6) := !![0, 2;3, 0]
example : evaluate m = ⟨1, 0⟩ := by apply TrivSqZeroExt.ext <;> decide +kernel

-- The additive pullback identity still holds if both root diagonals are nonzero.
-- In this case the pullback sum need not restrict to the original table on either side.
example (A B : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (ZMod 6)) :
    cof (paste A B) = cof A * cof B ∧ (paste A B).det = A.det * cof B + cof A * B.det :=
  additive_pair A B

private abbrev X := Unit ⊕ (Fin 6 ⊕ Fin 2)
private def inWing : X → X → Prop
  | .inl _, _ | _, .inl _ => True
  | .inr (.inl i), .inr (.inl j) => i.val < 2 ∨ j.val < 2
  | .inr (.inr _), .inr (.inr _) => True
  | _, _ => False
private def joined := SimpleGraph.fromRel inWing
private abbrev JL := joined.comap (Sum.map id Sum.inl : Unit ⊕ Fin 6 → X)
private abbrev JR := joined.comap (Sum.map id Sum.inr : Wing → X)
private lemma jc : joined.Connected := by
  refine joined.connected_iff_exists_forall_reachable.mpr ⟨.inl (), ?_⟩
  rintro (⟨⟩ | v)
  · exact Reachable.refl _
  · apply Adj.reachable; simp [joined, fromRel_adj, inWing]
private lemma noCross (i j) : ¬joined.Adj (.inr (.inl i)) (.inr (.inr j)) := by
  simp [joined, fromRel_adj, inWing]
private def label : Fin 7 ≃ Unit ⊕ Fin 6 where
  toFun := Fin.cases (.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv := Fin.cases rfl fun _ => rfl
  right_inv := by rintro (⟨⟩ | i) <;> rfl
private def splitIso : splitGraph ≃g JL where
  toEquiv := label
  map_rel_iff' := by
    intro x y; refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y <;>
      simp [JL, joined, fromRel_adj, inWing, splitGraph, comap_adj, label, Fin.val_succ,
        Ne.symm (Fin.succ_ne_zero _)]
    omega
private lemma otherWing : JR = ⊤ := by
  ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
    simp [JR, joined, inWing, fromRel_adj, comap_adj]

-- This is an actual singular summand with a nonsingular union (not an assumption about pieces).
example : signature joined = ⟨-48, -32⟩ := by
  have h : Decomposes joined [signature splitGraph, signature JR] :=
    .cut joined jc noCross (.relabel splitIso (.atom splitGraph splitConn))
      (.atom JR (otherWing ▸ connected_top))
  rw [signature_product h, singularPiece, otherWing, tri]
  apply TrivSqZeroExt.ext <;> decide +kernel
