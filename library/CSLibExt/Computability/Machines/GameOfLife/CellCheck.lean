/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.Symbolic
public import Mathlib.Data.Fintype.Pi

/-!
# Finite truth-table certificates for symbolic Life cells

The external simulator supplies a candidate expression and its finite variable support.
A certificate checks every assignment on that support. The soundness theorem extends
this finite check to arbitrary infinite input streams, using expression support.

## References

* [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*,
  `eval_gol_eval` and `gol_cell_decide_step`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife.Symbolic

/-- Extend a finite assignment by false outside its declared support. -/
def finiteEnvironment (vars : Finset Variable) (a : vars → Bool) : Environment := fun v =>
  if h : v ∈ vars then a ⟨v, h⟩ else false

/-- A local B3/S23 certificate: `vars` contains the syntactic support of all nine inputs
and of the output, and rule equality holds for every Boolean assignment on `vars`, extended
by false outside it. The nine inputs follow `mooreOffsets`, with the central cell first. -/
structure CellCertificate (vars : Finset Variable) (inputs : Fin 9 → Expr)
    (output : Expr) : Prop where
  input_support : ∀ i, (inputs i).support ⊆ vars
  output_support : output.support ⊆ vars
  truth_table : ∀ a : vars → Bool,
    output.eval (finiteEnvironment vars a) =
      localRule (fun i => (inputs i).eval (finiteEnvironment vars a))

/-- The union of the syntactic supports of the nine input expressions and the output. -/
def cellVariables (inputs : Fin 9 → Expr) (output : Expr) : Finset Variable :=
  output.support ∪ Finset.univ.biUnion (fun i => (inputs i).support)

/-- Test B3/S23 rule equality on every Boolean assignment to the union of all ten
syntactic supports (nine inputs and the output), extending each assignment by false outside
that union. -/
def checkCell (inputs : Fin 9 → Expr) (output : Expr) : Bool :=
  decide (∀ a : cellVariables inputs output → Bool,
    output.eval (finiteEnvironment (cellVariables inputs output) a) =
      localRule (fun i => (inputs i).eval (finiteEnvironment (cellVariables inputs output) a)))

/-- Successful finite enumeration produces a local transition certificate. -/
theorem certificate_of_checkCell {inputs : Fin 9 → Expr} {output : Expr}
    (h : checkCell inputs output = true) :
    CellCertificate (cellVariables inputs output) inputs output := by
  refine ⟨?_, ?_, of_decide_eq_true h⟩
  · intro i v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
  · exact Finset.subset_union_left

/-- Restricting an arbitrary environment preserves every expression supported by `vars`. -/
theorem eval_finiteEnvironment (e : Expr) {vars : Finset Variable}
    (h : e.support ⊆ vars) (env : Environment) :
    e.eval (finiteEnvironment vars (fun v => env v)) = e.eval env := by
  apply e.eval_congr
  intro v hv
  simp only [finiteEnvironment, dite_eq_left (h hv)]

/-- Check equality of two expressions on every assignment to their combined support. -/
def checkEqual (left right : Expr) : Bool :=
  decide (∀ a : (left.support ∪ right.support : Finset Variable) → Bool,
    left.eval (finiteEnvironment (left.support ∪ right.support) a) =
      right.eval (finiteEnvironment (left.support ∪ right.support) a))

/-- Finite equality checks extend to arbitrary infinite stream assignments. -/
theorem eval_eq_of_checkEqual {left right : Expr} (h : checkEqual left right = true)
    (env : Environment) : left.eval env = right.eval env := by
  have ht := of_decide_eq_true h (fun v => env v)
  rw [eval_finiteEnvironment left Finset.subset_union_left env,
    eval_finiteEnvironment right Finset.subset_union_right env] at ht
  exact ht

/-- For every Boolean assignment `env`, the certificate gives `localRule` applied to the
nine evaluated inputs equal to the output evaluated under the same `env`. -/
theorem CellCertificate.sound {vars : Finset Variable} {inputs : Fin 9 → Expr}
    {output : Expr} (h : CellCertificate vars inputs output) (env : Environment) :
    output.eval env = localRule (fun i => (inputs i).eval env) := by
  have ht := h.truth_table (fun v => env v)
  rw [eval_finiteEnvironment output h.output_support env] at ht
  have hi : (fun i => (inputs i).eval (finiteEnvironment vars (fun v => env v))) =
      (fun i => (inputs i).eval env) := by
    funext i
    exact eval_finiteEnvironment (inputs i) (h.input_support i) env
  rw [hi] at ht
  exact ht

/-- If `checkCell inputs output = true`, renaming all nine input expressions and the
output by any variable map `f` preserves the successful check, including non-injective maps. -/
theorem checkCell_rename {inputs : Fin 9 → Expr} {output : Expr}
    (h : checkCell inputs output = true) (f : Variable → Variable) :
    checkCell (fun i => (inputs i).rename f) (output.rename f) = true := by
  apply decide_eq_true
  intro a
  let env := finiteEnvironment (cellVariables (fun i => (inputs i).rename f) (output.rename f)) a
  have hc := (certificate_of_checkCell h).sound (env ∘ f)
  rw [Expr.eval_rename]
  have hi : (fun i => ((inputs i).rename f).eval env) =
      (fun i => (inputs i).eval (env ∘ f)) := by
    funext i
    exact (inputs i).eval_rename f env
  rw [hi]
  exact hc

/-- A symbolic configuration on the whole integer plane. Finite grids use false outside
their declared support. -/
abbrev Field := Point → Expr

/-- Interpret every symbolic site as a Boolean cell in an arbitrary environment. -/
def Field.state (field : Field) (env : Environment) : State :=
  alive (fun p => (field p).eval env)

-- Outside a finite grid, the certificate premises must still cover the default dead cells.
/-- If every site has the stated local certificate, then for every Boolean assignment
`env`, one B3/S23 step of `source.state env` equals `target.state env` on the whole plane. -/
theorem step_of_cellCertificates (source target : Field) (vars : Point → Finset Variable)
    (h : ∀ p, CellCertificate (vars p) (fun i => source (p + mooreOffsets i)) (target p))
    (env : Environment) : step (source.state env) = target.state env := by
  rw [Field.state, ← alive_globalTrans]
  ext p
  change localRule (fun i => (source (p + mooreOffsets i)).eval env) = true ↔
    (target p).eval env = true
  rw [(h p).sound env]

end Cslib.Computability.GameOfLife.Symbolic
