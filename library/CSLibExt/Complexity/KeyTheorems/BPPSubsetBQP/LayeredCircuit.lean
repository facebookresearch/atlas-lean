/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.StraightLine

/-!
# Circuits for repeated local updates

For a fixed NAND formula whose pins read constants or valid fields of the preceding row, the
unrolled program computes the rows specified by the local update, provided that the initial-input
and constant wires hold their specified values and all their addresses lie strictly below the
first output address. Its instruction count is the number of time steps times the row width times
the formula size.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Nand
namespace Nand

/-- A family of fixed-size blocks in topological order. -/
def blocks (ps : ℕ → List (ℕ × ℕ)) (k : ℕ) := (List.range k).flatMap ps

/-- Adding one block appends it after all preceding blocks. -/
theorem blocks_succ (ps : ℕ → List (ℕ × ℕ)) (k : ℕ) : blocks ps (k + 1) = blocks ps k ++ ps k := by
  simp [blocks, List.range_succ]

/-- Concatenating `k` blocks of constant length `d` produces `k * d` instructions. -/
theorem blocks_length (ps : ℕ → List (ℕ × ℕ)) (d : ℕ) (hl : ∀ i, (ps i).length = d) (k : ℕ) :
    (blocks ps k).length = k * d := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => rw [blocks_succ, List.length_append, ih, hl, Nat.succ_mul]

/-- Locally well-formed fixed-length blocks form a well-formed program at successive offsets. -/
theorem blocks_valid (ps : ℕ → List (ℕ × ℕ)) (B d k : ℕ) (hl : ∀ i, (ps i).length = d)
    (hv : ∀ i < k, Valid (B + i * d) (ps i)) : Valid B (blocks ps k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [blocks_succ, valid_append, blocks_length _ _ hl]; exact ⟨ih (fun i h => hv _ (by omega)),
        hv _ (by omega)⟩

/-- The last wire of each compiled cell holds its formula value. Later cells preserve that wire.
-/
theorem batch_sem {ι : Type} (f : Formula ι) (ports : ℕ → ι → ℕ) (B k : ℕ)
    (hp : ∀ j < k, ∀ i, ports j i < B) (v : ℕ → Bool) (j : ℕ) (hj : j < k) :
    let ps := fun i => f.program (ports i) (B + i * f.size)
    evalTape B (blocks ps k) v (B + (j + 1) * f.size - 1) = f.eval (v ∘ ports j) := by
  let ps := fun i => f.program (ports i) (B + i * f.size)
  change evalTape B (blocks ps k) v _ = _
  have hl (i) : (ps i).length = f.size := Formula.length_program ..
  have hsize := f.size_pos
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blocks_succ, eval_append, blocks_length _ _ hl]
    by_cases he : j = k
    · subst j
      have H := (f.correct (ports k) (B + k * f.size) (fun i =>
          (hp k (by omega) i).trans_le (by omega)) (evalTape B (blocks ps k) v)).2
      have hold : (evalTape B (blocks ps k) v) ∘ ports k = v ∘ ports k := funext fun i =>
          eval_keeps _ _ _ _ (Or.inl (hp k (by omega) i))
      rw [hold] at H
      simpa only [Nat.succ_mul, Nat.add_assoc] using H
    · have hlt : (j + 1) * f.size ≤ k * f.size := Nat.mul_le_mul_right _ (by omega)
      have hpos : 0 < (j + 1) * f.size := Nat.mul_pos (by omega) hsize
      rw [eval_keeps _ _ _ _ (Or.inl (by omega))]
      exact ih (fun i hi => hp _ (by omega)) (by omega)

/-- A template pin reads a constant or a bit in the preceding row. -/
inductive Source where
  | literal : Bool → Source
  | prev : ℕ → Source

/-- One bounded row of repeated copies of a fixed formula, together with its wiring. -/
structure Grid (ι : Type) where
  /-- The fixed formula used at each output. -/
  form : Formula ι
  /-- Number of outputs in a row. -/
  width : ℕ
  /-- Wire source for each output and formula pin. -/
  src : ℕ → ι → Source
  /-- Every previous-row source is in range. -/
  fit : ∀ j < width, ∀ i v, src j i = .prev v → v < width

namespace Grid
variable {ι : Type} (G : Grid ι)

/-- Number of fresh wires consumed by one complete row. -/
def span := G.width * G.form.size
/-- First fresh wire of a time layer. -/
def base (B t : ℕ) := B + t * G.span

/-- Read an initial input wire or the stored result of a later cell. -/
def address (init : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → ℕ
  | 0, j => init j
  | t + 1, j => G.base B t + (j + 1) * G.form.size - 1

/-- Translate the named pins of one output cell into physical addresses. -/
def ports (init : ℕ → ℕ) (b : Bool → ℕ) (B t j : ℕ) (i : ι) :=
  match G.src j i with
  | .literal c => b c
  | .prev z => G.address init B t z

/-- NAND instructions for one row of the tableau. -/
def rowCode (init : ℕ → ℕ) (b : Bool → ℕ) (B t : ℕ) :=
  blocks (fun j => G.form.program (G.ports init b B t j) (G.base B t + j * G.form.size)) G.width

/-- NAND instructions for the indicated number of time steps. -/
def code (init : ℕ → ℕ) (b : Bool → ℕ) (B T : ℕ) := blocks (G.rowCode init b B) T

/-- The length of a generated row is its fixed span in the wire layout. -/
theorem rowLen (init b B t) : (G.rowCode init b B t).length = G.span :=
  blocks_length _ _ (fun _ => Formula.length_program ..) _

/-- Generating all `T` time layers consumes exactly `T` row spans. -/
theorem codeLen (init b B T) : (G.code init b B T).length = T * G.span :=
  blocks_length _ _ (G.rowLen init b B) _

/-- A stored field of a preceding row is strictly below the current row's starting address. -/
theorem addr_lt {init B} (hi : ∀ j < G.width, init j < B) (t j : ℕ) (hj : j < G.width) :
    G.address init B t j < G.base B t := by
  cases t with
  | zero => simpa [address, base] using hi _ hj
  | succ t =>
    have h := Nat.mul_le_mul_right G.form.size (show j + 1 ≤ G.width by omega)
    have hpos := Nat.mul_pos (Nat.succ_pos j) G.form.size_pos
    simp only [address, base, span, Nat.succ_mul] at h hpos ⊢; omega

/-- Every pin selected by a cell reads a wire below the start of that row. -/
theorem ports_lt {init b B} (hi : ∀ j < G.width, init j < B) (hb : ∀ c, b c < B)
    (t j : ℕ) (hj : j < G.width) (i : ι) : G.ports init b B t j i < G.base B t := by
  unfold ports
  split
  · exact (hb _).trans_le (Nat.le_add_right ..)
  · next z he => exact G.addr_lt hi _ _ (G.fit j hj i z he)

/-- The full time-unrolled program reads only inputs or earlier computed wires. -/
theorem codeValid {init b B} (hi : ∀ j < G.width, init j < B) (hb : ∀ c, b c < B) (T : ℕ) :
    Valid B (G.code init b B T) := by
  apply blocks_valid _ B G.span _ (G.rowLen init b B)
  intro t _
  apply blocks_valid _ _ G.form.size _ (fun _ => Formula.length_program ..)
  intro j hj
  exact (G.form.correct _ _ (fun i => (G.ports_lt hi hb t j hj i).trans_le (Nat.le_add_right ..))
      (fun _ => false)).1

/-- The local Boolean update described by the grid wiring. -/
def next (r : ℕ → Bool) (j : ℕ) : Bool := G.form.eval fun i =>
  match G.src j i with | .literal c => c | .prev z => r z

/-- If the initial wires and local update realize a sequence of rows, the final wires realize its
last row. -/
theorem codeSpec {init b B} (hi : ∀ j < G.width, init j < B) (hb : ∀ c, b c < B)
    (v : ℕ → Bool) (hc : ∀ c, v (b c) = c) (r : ℕ → ℕ → Bool)
    (h₀ : ∀ j < G.width, v (init j) = r 0 j)
    (hr : ∀ t j, j < G.width → G.next (r t) j = r (t + 1) j) (T : ℕ) :
    ∀ j < G.width, evalTape B (G.code init b B T) v (G.address init B T j) = r T j := by
  induction T with
  | zero => exact h₀
  | succ t ih =>
    intro j hj
    change evalTape B (blocks _ (t + 1)) v _ = _
    rw [blocks_succ, eval_append, blocks_length _ _ (G.rowLen init b B)]
    let w := evalTape B (G.code init b B t) v
    change evalTape (G.base B t) (G.rowCode init b B t) w _ = _
    rw [rowCode, address, batch_sem G.form _ _ _ (G.ports_lt hi hb t) w _ hj, ← hr t j hj]
    unfold next
    congr 1; funext i
    change w (G.ports init b B t j i) = _
    unfold ports
    split
    · next c _ => exact (eval_keeps _ _ _ _ (Or.inl (hb c))).trans (hc c)
    · next z he => exact ih z (G.fit j hj i z he)

end Grid
end Nand

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
