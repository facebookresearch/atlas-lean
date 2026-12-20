/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Algebraic computation trees

On an input in `ℝⁿ`, a finite rooted binary tree either computes one new real value and
continues, tests the sign of an available value and takes one of two branches, or returns YES
or NO at a leaf. The available values are the input coordinates and the computations at strict
ancestors. A binary operation is `+`, `-`, `*` or `/`, with either two available operands or a
real constant on the left and an available operand on the right. Square root takes one
available operand. Tests are `> 0`, `≥ 0` and `= 0`.

Division requires a nonzero divisor and square root requires a nonnegative radicand, but only
along the path reached by the input. A tree must reach a leaf on every input. It solves membership
in `W` if that leaf is YES exactly on `W`. Cost counts all visited vertices, including the root
and leaf; tree complexity is the maximum over actual inputs, and membership complexity is the
least complexity of a solving tree, or `⊤` if there is none. For `n = 0` there is one input,
the empty tuple.

## References

* Michael Ben-Or, *Lower Bounds For Algebraic Computation Trees (Preliminary Report)*,
  Proceedings of the 15th Annual ACM Symposium on Theory of Computing (1983), pp. 80–86,
  §2, p. 81 (the model, `cost(x, T)`, `C(T)` and `C(W)`).
  <https://doi.org/10.1145/800061.808735>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

namespace AlgebraicComputationTree

/-- **Binary arithmetic operations.** The four choices are addition, subtraction,
multiplication and division. -/
inductive BinaryOp where
  | add | sub | mul | div

/-- **Binary arithmetic evaluation.** `Evaluates op a b z` means that applying `op` to `a` on
the left and `b` on the right returns `z`. Division has no result when `b = 0`. -/
inductive BinaryOp.Evaluates : BinaryOp → ℝ → ℝ → ℝ → Prop
  | add (a b : ℝ) : Evaluates .add a b (a + b)
  | sub (a b : ℝ) : Evaluates .sub a b (a - b)
  | mul (a b : ℝ) : Evaluates .mul a b (a * b)
  | div (a b : ℝ) (hb : b ≠ 0) : Evaluates .div a b (a / b)

/-- **Arithmetic instructions.** With `n` input coordinates and `m` preceding computations,
an operand is an input index (`Sum.inl`) or an ancestor result index (`Sum.inr`). The instruction
applies a binary operation to two operands, applies one with a real constant on the left and an
operand on the right, or takes the square root of one operand. -/
inductive Instruction (n m : ℕ) where
  | binary (op : BinaryOp) (left right : Fin n ⊕ Fin m)
  | constant (op : BinaryOp) (left : ℝ) (right : Fin n ⊕ Fin m)
  | sqrt (arg : Fin n ⊕ Fin m)

variable {n m : ℕ}

/-- **Arithmetic instruction evaluation.** Read an operand from the input `x` or the preceding
values `r`, then perform the specified operation. Division requires a nonzero right operand;
square root requires a nonnegative operand and returns its nonnegative real square root. -/
inductive Instruction.Evaluates (x : Fin n → ℝ) (r : Fin m → ℝ) : Instruction n m → ℝ → Prop
  | binary {op : BinaryOp} {a b : Fin n ⊕ Fin m} {z : ℝ}
      (h : op.Evaluates (Sum.elim x r a) (Sum.elim x r b) z) : Evaluates x r (.binary op a b) z
  | constant {op : BinaryOp} {a z : ℝ} {b : Fin n ⊕ Fin m}
      (h : op.Evaluates a (Sum.elim x r b) z) : Evaluates x r (.constant op a b) z
  | sqrt {a : Fin n ⊕ Fin m} (h : 0 ≤ Sum.elim x r a) :
      Evaluates x r (.sqrt a) (Real.sqrt (Sum.elim x r a))

/-- **Sign tests.** A branching vertex can test strict positivity, nonnegativity or equality
with zero. -/
inductive SignTest where
  | positive | nonneg | zero

/-- **Passing a sign test.** The tested value satisfies `0 < a`, `0 ≤ a` or `a = 0`, according
to which test was chosen. -/
inductive SignTest.Holds : SignTest → ℝ → Prop
  | positive {a : ℝ} (h : 0 < a) : Holds .positive a
  | nonneg {a : ℝ} (h : 0 ≤ a) : Holds .nonneg a
  | zero {a : ℝ} (h : a = 0) : Holds .zero a

/-- **Scoped computation tree syntax.** A program with `n` input coordinates and `m` preceding
arithmetic results is a YES (`true`) or NO (`false`) leaf, an arithmetic node whose sole child
sees one additional result, or a sign-test node with two children in the same scope (first for
true, second for false). At each node, ancestor results are indexed newest first. This is syntax:
the condition that all reached arithmetic is defined is imposed at the root of a tree. -/
inductive Program (n : ℕ) : ℕ → Type
  | leaf {m : ℕ} (accept : Bool) : Program n m
  | compute {m : ℕ} (line : Instruction n m) (next : Program n (m + 1)) : Program n m
  | branch {m : ℕ} (test : SignTest) (arg : Fin n ⊕ Fin m) (yes no : Program n m) : Program n m

/-- **Evaluation along the reached path.** Given input `x` and preceding results `r` (newest
first), a successful evaluation returns the reached leaf's label and the number of vertices on
its path, including the leaf. A computation must produce a defined value, prepended to `r` for
the child. A sign test evaluates only the selected child. Each internal vertex adds one to the
child's cost. -/
inductive Program.Evaluates (x : Fin n → ℝ) :
    {m : ℕ} → (Fin m → ℝ) → Program n m → Bool → ℕ → Prop
  | leaf {m : ℕ} (r : Fin m → ℝ) (b : Bool) : Evaluates x r (.leaf b) b 1
  | compute {m : ℕ} {r : Fin m → ℝ} {line : Instruction n m} {next : Program n (m + 1)}
      {z : ℝ} {b : Bool} {k : ℕ} (h : line.Evaluates x r z)
      (run : Evaluates x (Fin.cons z r) next b k) : Evaluates x r (.compute line next) b (k + 1)
  | yes {m : ℕ} {r : Fin m → ℝ} {test : SignTest} {arg : Fin n ⊕ Fin m} {yes no : Program n m}
      {b : Bool} {k : ℕ} (h : test.Holds (Sum.elim x r arg)) (run : Evaluates x r yes b k) :
      Evaluates x r (.branch test arg yes no) b (k + 1)
  | no {m : ℕ} {r : Fin m → ℝ} {test : SignTest} {arg : Fin n ⊕ Fin m} {yes no : Program n m}
      {b : Bool} {k : ℕ} (h : ¬ test.Holds (Sum.elim x r arg)) (run : Evaluates x r no b k) :
      Evaluates x r (.branch test arg yes no) b (k + 1)

private theorem BinaryOp.Evaluates.unique {op : BinaryOp} {a b y z : ℝ}
    (hy : op.Evaluates a b y) (hz : op.Evaluates a b z) : y = z := by
  cases hy <;> cases hz <;> rfl

private theorem Instruction.Evaluates.unique {x : Fin n → ℝ} {r : Fin m → ℝ}
    {line : Instruction n m} {y z : ℝ} (hy : line.Evaluates x r y) (hz : line.Evaluates x r z) :
    y = z := by
  cases hy <;> cases hz
  · exact BinaryOp.Evaluates.unique ‹_› ‹_›
  · exact BinaryOp.Evaluates.unique ‹_› ‹_›
  · rfl

/-- **Deterministic evaluation.** Two successful runs of the same program with the same input
and preceding results have equal labels and equal vertex counts. -/
theorem Program.Evaluates.unique {x : Fin n → ℝ} {r : Fin m → ℝ} {p : Program n m}
    {b b' : Bool} {k k' : ℕ} (h : p.Evaluates x r b k) (h' : p.Evaluates x r b' k') :
    b = b' ∧ k = k' := by
  induction h generalizing b' k' with
  | leaf => cases h'; exact ⟨rfl, rfl⟩
  | compute ha _ ih =>
      cases h' with
      | compute ha' run' =>
          cases ha.unique ha'
          obtain ⟨hb, hk⟩ := ih run'
          exact ⟨hb, congrArg (· + 1) hk⟩
  | yes ht _ ih =>
      cases h' with
      | yes _ run' =>
          obtain ⟨hb, hk⟩ := ih run'
          exact ⟨hb, congrArg (· + 1) hk⟩
      | no hf _ => exact False.elim (hf ht)
  | no hf _ ih =>
      cases h' with
      | yes ht _ => exact False.elim (hf ht)
      | no _ run' =>
          obtain ⟨hb, hk⟩ := ih run'
          exact ⟨hb, congrArg (· + 1) hk⟩

private def Program.height : {m : ℕ} → Program n m → ℕ
  | _, .leaf _ => 1
  | _, .compute _ next => next.height + 1
  | _, .branch _ _ yes no => max yes.height no.height + 1

private theorem Program.Evaluates.le_height {x : Fin n → ℝ} {r : Fin m → ℝ}
    {p : Program n m} {b : Bool} {k : ℕ} (h : p.Evaluates x r b k) : k ≤ p.height := by
  induction h with
  | leaf => exact le_rfl
  | compute _ _ ih => exact Nat.succ_le_succ ih
  | yes _ _ ih => exact Nat.succ_le_succ (ih.trans (le_max_left ..))
  | no _ _ ih => exact Nat.succ_le_succ (ih.trans (le_max_right ..))

end AlgebraicComputationTree

/-- **Algebraic computation tree.** A finite rooted program on `x : Fin n → ℝ` starts with no
ancestor results and has a successful run to a YES or NO leaf for every input `x` (including
the empty tuple when `n = 0`). A one-child vertex performs `+`, `-`, `*`, `/` on two available
values or with a real constant on the left, or takes a square root. Available values are inputs
and computed ancestor results. Division by zero and square roots of negative numbers are
forbidden on reached paths only. Two-child vertices test an available value against zero by
`>`, `≥` or `=`. A run counts all vertices it visits, including the root and leaf. `Solves`
compares the leaf label with membership, `complexity` takes the maximum cost over inputs, and
`membershipComplexity` takes the least cost among solvers (`⊤` if none exists). See Michael
Ben-Or, *Lower Bounds For Algebraic Computation Trees (Preliminary Report)*, §2, p. 81. -/
structure AlgebraicComputationTree (n : ℕ) where
  /-- The finite program, with no preceding computations at its root. -/
  program : AlgebraicComputationTree.Program n 0
  /-- Every input has a defined run from the root to a leaf. -/
  total (x : Fin n → ℝ) : ∃ b k, program.Evaluates x Fin.elim0 b k

namespace AlgebraicComputationTree

variable {n : ℕ}

/-- **Solving membership.** A tree solves membership in `W ⊆ ℝⁿ` when its returned label is YES
if and only if its input lies in `W`, for every input. The tree already requires that each input
reaches a leaf. -/
structure Solves (T : AlgebraicComputationTree n) (W : Set (Fin n → ℝ)) : Prop where
  /-- The correctness equivalence for a run from the root on any input. -/
  correct {x : Fin n → ℝ} {b : Bool} {k : ℕ} (h : T.program.Evaluates x Fin.elim0 b k) :
    b = true ↔ x ∈ W

/-- **Tree complexity.** `C(T)` is the largest vertex count of a root-to-leaf run on some input
in `ℝⁿ`. Root and leaf both count (a single leaf costs one), and unreachable paths do not count.
The counts form a nonempty set bounded by the syntactic height. -/
noncomputable def complexity (T : AlgebraicComputationTree n) : ℕ :=
  sSup {k | ∃ x b, T.program.Evaluates x Fin.elim0 b k}

/-- **The worst-case cost is attained.** `C(T)` is a cost of an actual run and bounds the cost
of every run of `T`. -/
theorem complexity_spec (T : AlgebraicComputationTree n) :
    IsGreatest {k | ∃ x b, T.program.Evaluates x Fin.elim0 b k} T.complexity := by
  apply Set.Nonempty.isGreatest_csSup
  · obtain ⟨b, k, run⟩ := T.total (fun _ ↦ 0)
    exact ⟨k, _, b, run⟩
  · exact Set.finite_Iic T.program.height |>.subset fun _ ⟨_, _, run⟩ => run.le_height

/-- **Membership complexity.** `C(W)` is the least `C(T)` over trees on `ℝⁿ` solving membership
in `W`, or `⊤` in the extended naturals if there is no such tree. -/
noncomputable def membershipComplexity (W : Set (Fin n → ℝ)) : ℕ∞ :=
  ⨅ T : {T : AlgebraicComputationTree n // T.Solves W}, (T.val.complexity : ℕ∞)

/-- **The least solving-tree cost is attained.** If a solver exists, there is one whose
complexity is `C(W)`, and no solver is cheaper. -/
theorem membershipComplexity_spec (W : Set (Fin n → ℝ))
    (h : ∃ T : AlgebraicComputationTree n, T.Solves W) :
    IsLeast (Set.range fun T : {T : AlgebraicComputationTree n // T.Solves W} =>
      (T.val.complexity : ℕ∞)) (membershipComplexity W) := by
  have : Nonempty {T : AlgebraicComputationTree n // T.Solves W} :=
    h.elim fun T hT => ⟨⟨T, hT⟩⟩
  exact ⟨ENat.exists_eq_iInf _, fun _ ⟨T, hT⟩ => hT ▸ iInf_le _ T⟩

/-- **Unsolvable membership problems.** The membership complexity is infinite exactly when no
algebraic computation tree solves membership in `W`. -/
theorem membershipComplexity_eq_top_iff (W : Set (Fin n → ℝ)) :
    membershipComplexity W = ⊤ ↔ ¬ ∃ T : AlgebraicComputationTree n, T.Solves W := by
  rw [membershipComplexity, ENat.iInf_natCast_eq_top, ← not_nonempty_iff]
  exact not_congr ⟨fun ⟨T⟩ => ⟨T.val, T.property⟩, fun ⟨T, hT⟩ => ⟨⟨T, hT⟩⟩⟩

end AlgebraicComputationTree
end Cslib.Algorithms.Lean.Geometry
