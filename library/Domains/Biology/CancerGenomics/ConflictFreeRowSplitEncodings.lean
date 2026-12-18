/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM
public import MathlibExt.Combinatorics.ConflictFreeRowSplit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-!
# Encodings for the running times of conflict-free row splits

The unit-cost real RAM programs, bounded runs and memory encodings of binary matrices, row
splits and branchings, and the binary matrix multiplication exponent, in which
`WantedExt.Biology.ConflictFreeRowSplitsWanted.conflictFreeRowSplits_eq_minimumUncoveringBranchings`
states the running times of the correspondence
`Matrix.conflictFreeRowSplit_branching_correspondence` between conflict-free row splits and
branchings of Hujdurović, Husić, Milanič, Rizzi and Tomescu (2018). The statement is proved in
`Domains.Biology.CancerGenomics.ConflictFreeRowSplitRunningTimes`.

Three properties of the encodings matter for programs:

* only the encoded input is given: every other memory cell holds an arbitrary real number, so a
  program writes every work cell before reading it;
* the outputs start at cell `0`, so they overlap the work registers below `64`;
* indirect reads and writes go through cells holding natural numbers.
-/

@[expose] public section

namespace WantedExt.Biology.ConflictFreeRowSplitsWanted

open Cslib.Computability.RealExpRAM

/-- **Arithmetic program.** A program of the unit-cost real RAM `RealExpRAM` (memory cells
indexed by `ℕ` holding reals; instructions: load a natural-number literal, indirect read and
write through a cell holding a natural number, `+`, `-`, `×`, real division, a comparison branch
`≤`, `exp` and `halt`) that contains no `exp` instruction. -/
def ArithmeticProgram (code : List Instruction) : Prop :=
  ∀ a b, Instruction.exp a b ∉ code

/-- **Bounded run.** Started at instruction `0` with memory `input`, the program `code` halts
after at most `bound` executed instructions, the final `halt` included, and its final memory
satisfies `post`. -/
def RunsWithin (code : List Instruction) (input : ℕ → ℝ) (bound : ℝ)
    (post : (ℕ → ℝ) → Prop) : Prop :=
  ∃ (t : ℕ) (output : ℕ → ℝ), run code t 0 input = some output ∧
    (t : ℝ) ≤ bound ∧ post output

/-- **Matrix encoding.** The binary matrix `M` with `m` rows and `n` columns is stored row by
row from cell `base`: entry `(i, j)` is at cell `base + i n + j`, as `1` for `true` and `0` for
`false`. -/
def EncodesMatrix {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (M : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i j, mem (base + i.val * n + j.val) = ((M i j).toNat : ℝ)

/-- **Input encoding.** Cells `64` and `65` hold `m` and `n`, and the matrix `M` is stored row by
row from cell `66`; cells below `64` are free as work registers. -/
def EncodesOriginal {m n : ℕ} (mem : ℕ → ℝ) (M : Matrix (Fin m) (Fin n) Bool) : Prop :=
  mem 64 = m ∧ mem 65 = n ∧ EncodesMatrix 66 mem M

/-- **Row split encoding.** A matrix `M'` with `m'` rows and `n` columns and a map `p` from its
rows to the `m` rows of the original matrix are stored from cell `base`: cell `base` holds `m'`,
the matrix `M'` follows row by row from cell `base + 1`, and cell `base + 1 + m' n + r` holds
`p r`. -/
def EncodesSplit {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool)
    (p : Fin m' → Fin m) : Prop :=
  mem base = m' ∧ EncodesMatrix (base + 1) mem M' ∧
    ∀ r, mem (base + 1 + m' * n + r.val) = (p r).val

/-- **Branching encoding.** A digraph `B` on the column supports of `M` is stored from cell
`base` by the number `k` of distinct column supports (cell `base`), one representative column
`cols i` for each support (cells `base + 1 + i`), listing every support once, and `k` parent
pointers (cells `base + 1 + k + i`): pointer `0` means that support `i` has no outgoing arc, and
pointer `j + 1` means that `B` has the arc from support `i` to support `j` and no other arc from
support `i`. -/
def EncodesBranching {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (M : Matrix (Fin m) (Fin n) Bool)
    (B : Digraph M.colSupports) : Prop :=
  ∃ (k : ℕ) (cols : Fin k → Fin n),
    M.colSupports.card = k ∧ Function.Injective (fun i => M.colSupport (cols i)) ∧
    Finset.univ.image (fun i => M.colSupport (cols i)) = M.colSupports ∧
    mem base = k ∧ (∀ i, mem (base + 1 + i.val) = (cols i).val) ∧
    (∀ i : Fin k, ∃ q : ℕ, q ≤ k ∧ mem (base + 1 + k + i.val) = q) ∧
    ∀ i j, B.Adj ⟨M.colSupport (cols i), M.colSupport_mem_colSupports (cols i)⟩
        ⟨M.colSupport (cols j), M.colSupport_mem_colSupports (cols j)⟩ ↔
      mem (base + 1 + k + i.val) = (j.val + 1 : ℕ)

/-- **Binary matrix multiplication exponent.** `ω` is such an exponent when one arithmetic
program multiplies any two binary `d × d` matrices, given `d` at cell `64` and the two matrices
row by row from cells `65` and `65 + d²`, in at most `C (1 + d^ω)` executed instructions for a
constant `C > 0`, leaving their integer product row by row from cell `0`. This is the matrix
multiplication condition of Hujdurović, Husić, Milanič, Rizzi and Tomescu (2018), whose
statement fixes no machine model. -/
def BinaryMatrixMultiplicationExponent (ω : ℝ) : Prop :=
  ∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) Bool) (input : ℕ → ℝ),
      input 64 = d → EncodesMatrix 65 input A →
      EncodesMatrix (65 + d * d) input B →
      RunsWithin code input (C * (1 + (d : ℝ) ^ ω)) fun output =>
        ∀ i j, output (i.val * d + j.val) =
          ((A.map fun b => (b.toNat : ℝ)) * (B.map fun b => (b.toNat : ℝ))) i j

end WantedExt.Biology.ConflictFreeRowSplitsWanted
