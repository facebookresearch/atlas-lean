/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Stage

/-!
# Unrolling the table

A stream consists of internal stock and finitely many free rows. One step consumes
the stock from a shorter stream, adjoins independent terminal cells and saves new
stock. Only the initial internal stock is counted in addition to the free rows.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset MatrixMultiplicationTensor

noncomputable section

/-- A reading packages three face maps, two retained sets and a proof that they satisfy the
stage's reading condition. -/
structure Reading (W : Stage) (t a b c : ℕ) where
  x : Face t a b → W.X
  y : Face t b c → W.Y
  z : Face t c a → W.Z
  u : Set (Face t b c)
  v : Set (Face t c a)
  certificate : W.Reads x y z u v

variable {t a b c A B C : ℕ}

/-- Retain the batch index and the inner matrix indices of a face. -/
def residual (x : Face t (A * a) (B * b)) : Face t a b :=
  (x.1, MatrixMultiplicationTensor.inner x.2)

private theorem triangle_residual (x : Face t (A * a) (B * b)) (y : Face t (B * b) (C * c))
    (z : Face t (C * c) (A * a)) : Triangle x y z ↔
      ((outer x.2).2 = (outer y.2).1 ∧ (outer y.2).2 = (outer z.2).1 ∧
        (outer z.2).2 = (outer x.2).1) ∧ Triangle (residual x) (residual y) (residual z) := by
  have split {m n : ℕ} (i j : Fin (m * n)) : i = j ↔
      (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 :=
    finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [Triangle, residual, outer, MatrixMultiplicationTensor.inner, split]
  tauto

private def pointEquiv (t a b c A B C : ℕ) :
    ((Fin A × Fin B × Fin C) × Point t a b c) ≃ Point t (A * a) (B * b) (C * c) where
  toFun x := (x.2.1, finProdFinEquiv (x.1.1, x.2.2.1),
    finProdFinEquiv (x.1.2.1, x.2.2.2.1), finProdFinEquiv (x.1.2.2, x.2.2.2.2))
  invFun p := (((finProdFinEquiv.symm p.2.1).1, (finProdFinEquiv.symm p.2.2.1).1,
    (finProdFinEquiv.symm p.2.2.2).1), p.1, (finProdFinEquiv.symm p.2.1).2,
    (finProdFinEquiv.symm p.2.2.1).2, (finProdFinEquiv.symm p.2.2.2).2)
  left_inv x := by simp
  right_inv x := Prod.ext rfl (Prod.ext (finProdFinEquiv.apply_symm_apply x.2.1)
    (Prod.ext (finProdFinEquiv.apply_symm_apply x.2.2.1)
      (finProdFinEquiv.apply_symm_apply x.2.2.2)))

/-- Pulling the two retained sets back by the residual projections multiplies the gap count by
`A * B * C`. -/
theorem residual_gaps (A B C : ℕ) (U : Set (Face t b c)) (V : Set (Face t c a)) :
    gaps (residual ⁻¹' U : Set (Face t (B * b) (C * c)))
      (residual ⁻¹' V : Set (Face t (C * c) (A * a))) = A * B * C * gaps U V := by
  classical
  unfold gaps
  simp_rw [card_eq_sum_ones (filter _ _), sum_filter]
  rw [← (pointEquiv t a b c A B C).sum_comp, Fintype.sum_prod_type]
  simp [residual, pointEquiv, MatrixMultiplicationTensor.inner, mul_assoc]

namespace Network

variable (D : Network) (n d : ℕ)

/-- A stream contains stock on one face and `d` fresh grids. -/
abbrev Stream (s : Axis) := D.Stock n s × (Fin d → D.Fresh n)

/-- This stage requires the three stocks to meet and the fresh grids to meet at each step. -/
def stepStage : Stage where
  X := D.Stream n d .x
  Y := D.Stream n d .y
  Z := D.Stream n d .z
  rel x y z := stockMeet x.1 y.1 z.1 ∧ ∀ j, freshMeet (x.2 j) (y.2 j) (z.2 j)

variable {D n d}

/-- A network batch is a reading of its stream stage at the indicated sizes. -/
abbrev Batch (D : Network) (n d t a b c : ℕ) := Reading (D.stepStage n d) t a b c

/-- For each network and repetition count there is a zero-step reading with all sizes one and no
gaps. -/
theorem initial_reading (D : Network) (n : ℕ) :
    ∃ R : D.Batch n 0 1 1 1 1, gaps R.u R.v = 0 := by
  obtain ⟨x, y, z, h⟩ := D.stock_seed n
  have ok : (D.stepStage n 0).Reads (fun _ : Face 1 1 1 => (x, Fin.elim0))
      (fun _ : Face 1 1 1 => (y, Fin.elim0)) (fun _ : Face 1 1 1 => (z, Fin.elim0))
      Set.univ Set.univ := by
    intro a b c _ _
    simp [stepStage, h, Triangle, Subsingleton.elim a.1 b.1, Subsingleton.elim b.1 c.1,
      Subsingleton.elim a.2.2 b.2.1, Subsingleton.elim b.2.2 c.2.1,
      Subsingleton.elim c.2.2 a.2.1]
  exact ⟨⟨_, _, _, _, _, ok⟩, by simp [gaps]⟩

/-- Gather the residual x stock and the leaf packets selected by the outer x coordinates. -/
def feedX (R : D.Batch n d t a b c) (x : Face t (D.A n * a) (D.B n * b)) : D.Supply n .x :=
  gather (R.x (residual x)).1 (D.forX (outer x.2))

/-- Gather the residual y stock and the leaf packets selected by the outer y coordinates. -/
def feedY (R : D.Batch n d t a b c) (y : Face t (D.B n * b) (D.C n * c)) : D.Supply n .y :=
  gather (R.y (residual y)).1 (D.forY (outer y.2))

/-- Gather the residual z stock and the leaf packets selected by the outer z coordinates. -/
def feedZ (R : D.Batch n d t a b c) (z : Face t (D.C n * c) (D.A n * a)) : D.Supply n .z :=
  gather (R.z (residual z)).1 (D.forZ (outer z.2))

/-- Refresh the stock from a wired supply and prepend the painted root grid to the stream tail. -/
def advance {s : Axis} (i : D.Deck n) (p : D.Supply n s) (tail : Fin d → D.Fresh n) :
    D.Stream n (d + 1) s :=
  (save i (wire p), Fin.cons (paint i (wire p) none) tail)

/-- Advance the x stream using the chosen deck, the x supply and the residual x tail. -/
abbrev stageX (R : D.Batch n d t a b c) (i : D.Deck n) (x : Face t (D.A n * a) (D.B n * b)) :=
  advance i (feedX R x) (R.x (residual x)).2

/-- Advance the y stream using the chosen deck, the y supply and the residual y tail. -/
abbrev stageY (R : D.Batch n d t a b c) (i : D.Deck n) (y : Face t (D.B n * b) (D.C n * c)) :=
  advance i (feedY R y) (R.y (residual y)).2

/-- Advance the z stream using the chosen deck, the z supply and the residual z tail. -/
abbrev stageZ (R : D.Batch n d t a b c) (i : D.Deck n) (z : Face t (D.C n * c) (D.A n * a)) :=
  advance i (feedZ R z) (R.z (residual z)).2

/-- For a batch and three decks, the advanced streams are related exactly when the wired inputs
match and all corresponding residual fresh grids meet. -/
theorem stage_relation (R : D.Batch n d t a b c) (i j k : D.Deck n)
    (x : Face t (D.A n * a) (D.B n * b)) (y : Face t (D.B n * b) (D.C n * c))
    (z : Face t (D.C n * c) (D.A n * a)) :
    (D.stepStage n (d + 1)).rel (stageX R i x) (stageY R j y) (stageZ R k z) ↔
      matched i j k (wire (feedX R x)) (wire (feedY R y)) (wire (feedZ R z)) ∧
      ∀ l, freshMeet ((R.x (residual x)).2 l) ((R.y (residual y)).2 l)
        ((R.z (residual z)).2 l) := by
  rw [matched_iff]
  simp only [stepStage, stageX, stageY, stageZ, advance, Fin.forall_fin_succ]
  tauto

/-- A common deck advances a batch by one step with retained sets pulled back along the residual
projections. -/
theorem one_step (R : D.Batch n d t a b c) (i : D.Deck n) :
    (D.stepStage n (d + 1)).Reads (stageX R i) (stageY R i) (stageZ R i)
      (residual ⁻¹' R.u) (residual ⁻¹' R.v) := by
  intro x y z hy hz
  rw [stage_relation, matched_self, feedX, feedY, feedZ, gather_meet, coordinate_eq,
    triangle_residual, ← R.certificate _ _ _ hy hz]
  simp only [stepStage]
  tauto

end Network
end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
