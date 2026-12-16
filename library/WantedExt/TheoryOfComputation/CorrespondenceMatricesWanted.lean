/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.PCP
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.TheoryOfComputation.CorrespondenceMatricesWanted

open Cslib.Decidability.Post

/-- **Ternary value of a binary word.** For a word $w = a_{m-1} \cdots a_1 a_0$ over
$\{0, 1\}$, listed from its first letter $a_{m-1}$ to its last letter $a_0$,
$\mathrm{int}(w) = \sum_{i=0}^{m-1} a_i 3^i$, its value read as a number in base $3$; the
empty word has value $0$.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
p. 308. -/
def wordValue (w : List (Fin 2)) : ℕ :=
  Nat.ofDigits 3 (w.reverse.map Fin.val)

/-- **The matrix of a binary word.** For a word $w$ over $\{0, 1\}$ of length $|w|$,
$M(w) = \begin{pmatrix} 3^{|w|} & 0 \\ \mathrm{int}(w) & 1 \end{pmatrix}$ over $\mathbb{N}$,
where $\mathrm{int}(w)$ is the ternary value of $w$.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
p. 308. -/
def wordMatrix (w : List (Fin 2)) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![3 ^ w.length, 0; wordValue w, 1]

/-- **The duplicated-row matrix of a binary word.** For a word $w$ over $\{0, 1\}$, the
matrix $\begin{pmatrix} \mathrm{int}(w) & 1 \\ \mathrm{int}(w) & 1 \end{pmatrix}$ over
$\mathbb{N}$, both of whose rows are $(\mathrm{int}(w), 1)$, where $\mathrm{int}(w)$ is the
ternary value of $w$.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
p. 310. -/
def duplicatedRowMatrix (w : List (Fin 2)) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![wordValue w, 1; wordValue w, 1]

/-- **The matrix of a domino.** For a domino $(u, v)$ over $\{0, 1\}$, the $6 \times 6$
matrix over $\mathbb{N}$ written in consecutive $2 \times 2$ blocks as
$\begin{pmatrix} M(u) & 0 & 0 \\ 0 & M(u) & 0 \\ 0 & 0 & M(v) \end{pmatrix}$, where $M$ is the
matrix of a binary word.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
p. 308. -/
def dominoMatrix (d : Domino (Fin 2)) : Matrix (Fin 6) (Fin 6) ℕ :=
  let e : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv
  Matrix.reindex e e
    (Matrix.fromBlocks (wordMatrix d.1) 0 0
      (Matrix.fromBlocks (wordMatrix d.1) 0 0 (wordMatrix d.2)))

/-- **The matrix of the first domino.** For a domino $(u, v)$ over $\{0, 1\}$, with $U$ and
$V$ the duplicated-row matrices of $u$ and $v$, the $6 \times 6$ matrix over $\mathbb{N}$
written in consecutive $2 \times 2$ blocks as
$\begin{pmatrix} U & U & 0 \\ 0 & U & 0 \\ 0 & 0 & V \end{pmatrix}$.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
pp. 308 and 310. -/
def firstPairMatrix (d : Domino (Fin 2)) : Matrix (Fin 6) (Fin 6) ℕ :=
  let e : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv
  Matrix.reindex e e
    (Matrix.fromBlocks (duplicatedRowMatrix d.1)
      (Matrix.fromCols (duplicatedRowMatrix d.1) 0) 0
      (Matrix.fromBlocks (duplicatedRowMatrix d.1) 0 0 (duplicatedRowMatrix d.2)))

/-- **The fixed matrix $C$.** The $6 \times 6$ matrix over $\mathbb{N}$ whose only nonzero
entries are $C_{3,1} = C_{5,1} = 1$, with rows and columns numbered from $1$.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
p. 308. -/
def fixedMatrix : Matrix (Fin 6) (Fin 6) ℕ :=
  fun i j => if (i = 2 ∨ i = 4) ∧ j = 0 then 1 else 0

/-- **The six-by-six matrices of a correspondence instance with a fixed first pair.**
For a nonempty list `P = ((u₁, v₁), …, (uₖ, vₖ))` of dominoes with nonempty binary
words, this is the finite set `𝓜_P = {A₁, …, Aₖ, B, C}` of natural matrices.
Words are most significant letter first:
`int(w) = Nat.ofDigits 3 (w.reverse.map Fin.val)` and
`M(w) = [[3^|w|, 0], [int(w), 1]]`.
In consecutive two-by-two blocks, `Aᵢ = diag(M(uᵢ), M(uᵢ), M(vᵢ))` and
`B = [[U₁, U₁, 0], [0, U₁, 0], [0, 0, V₁]]`, where both rows of `U₁` are
`[int(u₁), 1]` and both rows of `V₁` are `[int(v₁), 1]`.
The only nonzero entries of `C` are the one-based entries `C₃₁ = C₅₁ = 1`;
the Lean indices run from zero to five.

Source: S. Iván, "Synchronizing weighted automata", AFL 2014, EPTCS 151,
pp. 301–313, doi:10.4204/EPTCS.151.21; arXiv:1403.5729v3, proof of Theorem 2,
pp. 308 and 310. -/
def_wanted correspondenceMatrices (P : List (Domino (Fin 2))) (hP : P ≠ [])
    (_hwords : NonemptyWords P) :
    { S : Finset (Matrix (Fin 6) (Fin 6) ℕ) //
      S = insert (firstPairMatrix (P.head hP))
        (insert fixedMatrix (P.map dominoMatrix).toFinset) }

end WantedExt.TheoryOfComputation.CorrespondenceMatricesWanted
