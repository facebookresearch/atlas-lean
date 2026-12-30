/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Bridge
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Contours

/-!
# From a drawing of signed crossings to the emitted instance

Construct the reference permutation using the white corner partition.
Only the actual coordinates and ink on the mounted switches and the
one-step routing tests are needed on the cell side. On the logical side,
colorings are checked one signed crossing at a time, before subdivision.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv

namespace Net

variable {A B : Type} [DecidableEq A] [DecidableEq B] {i : OrientalHouseInstance}

/-- A partition of the grid into corners and paired switch cells, with
an ordered forest of white blocks and an edge to cut. -/
structure Embedding (N : Net A) (B : Type) [DecidableEq B] (i : OrientalHouseInstance) where
  seams : Seams B
  forest : seams.Forest
  mark : A × Track → B × Fin 4
  rooted : seams.Rooted mark
  labels : Orbit.OrderLabels seams.contour mark N.circles
  cells : (B × Fin 4 ⊕ A × Track ⊕ A × Track) ≃ Cell i
  cut : B × Fin 4
  free (j) : cut ≠ mark j
  first : coords (cells (.inl (seams.contour cut))) = i.1
  last : coords (cells (.inl cut)) = i.2.1
  mount (j) : ∃ M : N.Mounted i (labels.reference cells)
    (fun a => cells (.inr (.inl a))) (fun a => cells (.inr (.inr a))), j ∈ Set.range M.slot

variable {N : Net A}

/-- Insert every two-cell pair, use each mounted hub for its slots,
and cut the designated unused side of a white block. -/
def Embedding.ports (D : N.Embedding B i) : N.Ports i B where
  seams := D.seams
  forest := D.forest
  mark := D.mark
  rooted := D.rooted
  labels := D.labels
  base := D.labels.reference D.cells
  edges := D.labels.detours D.cells
  charts := by
    intro j
    obtain ⟨M, hj⟩ := D.mount j
    exact ⟨M.chart (by intro x y e; simpa using e) (by intro x y e; simpa using e), hj⟩
  start := D.cells (.inl (D.seams.contour D.cut))
  finish := D.cells (.inl D.cut)
  first := D.first
  last := D.last
  close := (D.labels.detours D.cells).along _ D.free
  outside := by
    intro j
    simp [Orbit.OrderLabels.detours]

end Net

namespace Sheet

variable {D B : Type} [Finite D] [DecidableEq D] [Finite B] [DecidableEq B]
  {m n : ℕ} {G : Signed D} (S : Sheet)

/-- For a nonempty array, a correct embedding of the expanded circuit and
the local signed crossing relations give the desired answer on the actual
encoded board. -/
theorem correct (hm : 0 < m) (hn : 0 < n) (bits : List Bool) (P : G.Patches m n)
    (layout : G.expand.net.Embedding B (S.matrix.stencil.board m n bits))
    (steps : layout.ports.Routing)
    (localRule : ∀ i j, i < m → j < n → ∀ w a e b,
      P.Allows i j w a e b ↔ (j = 0 → w = false) ∧ (j + 1 = n → e = true) ∧
        Crossing.Stack (Crossing.layers (Logic.maskAt n bits i j)) [w, a] [b, e]) :
    (WellFormed (S.matrix.stencil.board m n bits) ∧
      OrientalHouseFeasible (S.matrix.stencil.board m n bits)) ↔ Logic.ArraySat m n bits := by
  have wf := S.valid.wellFormed bits hm hn
  have rules := steps.wires wf (S.valid.striped bits hm n)
  rw [and_iff_right wf, rules.feasible_iff]
  apply P.array hn bits
  intro i j hi hj w a e b
  rw [localRule _ _ hi hj, Crossing.stack_run]
  rfl

end Sheet

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
