/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CodonOmega
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace Domains.Biology.Phylogenetics.JcMgPartialLieClosure

open MathlibExt.Biology.Phylogenetics.CodonModel
open MathlibExt.Biology.Phylogenetics.JukesCantor
open scoped BigOperators

/-- **Partial Lie closure of JC-MG.** On all $64$ codons of the standard genetic code, the
entry in row $i$ and column $j$ is the rate from $j$ to $i$. A single-nucleotide change
between sense codons has rate $\alpha$ if synonymous and $\alpha\omega$ otherwise, with
$\alpha,\omega\geq 0$. All other off-diagonal rates vanish, and each column sums to zero.

The partial closure $P_k$ is the real span of bracket expressions with at most $k$ inputs
from the linear closure of these generators. Equivalently, $P_k$ is the intersection of
the spaces $F_k$ over all increasing sequences of real matrix subspaces with
$F_0=\{0\}$, with all JC-MG generators in $F_1$, and with $AB-BA\in F_{r+s}$ whenever
$A\in F_r$ and $B\in F_s$. In particular, $P_1$ is the linear closure. -/
noncomputable def jcMgPartialLieClosure (k : ℕ) : Submodule ℝ (Matrix Codon Codon ℝ) :=
  -- The three indices are the bases in reading order, each in the order A, C, G, T.
  -- Values are one-letter amino-acid symbols; '*' marks a stop.
  let code : Fin 4 → Fin 4 → Fin 4 → Char :=
    ![![!['K', 'N', 'K', 'N'], !['T', 'T', 'T', 'T'],
        !['R', 'S', 'R', 'S'], !['I', 'I', 'M', 'I']],
      ![!['Q', 'H', 'Q', 'H'], !['P', 'P', 'P', 'P'],
        !['R', 'R', 'R', 'R'], !['L', 'L', 'L', 'L']],
      ![!['E', 'D', 'E', 'D'], !['A', 'A', 'A', 'A'],
        !['G', 'G', 'G', 'G'], !['V', 'V', 'V', 'V']],
      ![!['*', 'Y', '*', 'Y'], !['S', 'S', 'S', 'S'],
        !['*', 'C', 'W', 'C'], !['L', 'F', 'L', 'F']]]
  let aa (c : Codon) : Char := code (c 0) (c 1) (c 2)
  -- In the Kronecker summand for position p, the other two positions contribute identities.
  let triplet (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (i j : Codon) : ℝ :=
    ∑ p : Fin 3, if (∀ q : Fin 3, q ≠ p → i q = j q) then N p (i p) (j p) else 0
  let mg (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (ω : ℝ) : Matrix Codon Codon ℝ :=
    let off (i j : Codon) : ℝ :=
      if IsSingleChange i j ∧ aa i ≠ '*' ∧ aa j ≠ '*' then
        triplet N i j * (if aa i = aa j then 1 else ω)
      else 0
    Matrix.of fun i j => if i = j then -(∑ c : Codon, off c j) else off i j
  -- The nucleotide generator takes the total exit rate, three times the rate to one other base.
  let jcMg (α ω : ℝ) := mg (fun _ => jcRateMatrix (3 * α)) ω
  sInf {V : Submodule ℝ (Matrix Codon Codon ℝ) |
    ∃ F : ℕ → Submodule ℝ (Matrix Codon Codon ℝ),
      V = F k ∧ F 0 = ⊥ ∧ Monotone F ∧
      (∀ α ω : ℝ, 0 ≤ α → 0 ≤ ω → jcMg α ω ∈ F 1) ∧
      ∀ (r s : ℕ) (A B : Matrix Codon Codon ℝ),
        A ∈ F r → B ∈ F s → A * B - B * A ∈ F (r + s)}

end Domains.Biology.Phylogenetics.JcMgPartialLieClosure
