/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.FMatrix

/-!
# F matrices of isochronous and fully heterochronous ranked tree shapes

The F matrix of a ranked tree shape determines the shape
(`MathlibExt.Biology.PopulationGenetics.Coalescent.RankedTreeShape.fMatrix_injective`). The
statements here say which matrices arise: in the isochronous case and in the fully heterochronous
case they are the lower-triangular nonnegative integer matrices satisfying explicit row, column,
diagonal and neighbour constraints. Every admissible diagonal starts some F matrix, and F matrices
can be filled in one pass, entry by entry, without backtracking.
-/

namespace WantedExt.Biology.Phylogenetics.FullyHeterochronousFMatrix

open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- **F matrices of isochronous ranked tree shapes.** Isochronous ranked tree shapes with $n$
leaves are in bijection with the lower-triangular $(n-1) \times (n-1)$ nonnegative integer
matrices $F$ such that
1. rows increase: $F_{i,j-1} \le F_{i,j}$ for $1 \le j \le i \le n-2$;
2. columns decrease by at most one: $F_{i-1,j} - 1 \le F_{i,j} \le F_{i-1,j}$ for
   $0 \le j < i \le n-2$;
3. every entry with $2 \le i \le n-2$ and $1 \le j \le i-2$ is pinned by its three neighbours:
   $F_{i,j-1} + F_{i-1,j} - F_{i-1,j-1} - 1 \le F_{i,j} \le F_{i,j-1} + F_{i-1,j} - F_{i-1,j-1}$;
4. the diagonal is $F_{i,i} = i + 2$ ($0 \le i \le n-2$) and the subdiagonal is $F_{i,i-1} = i$
   ($1 \le i \le n-2$).
These are the page's constraints 1, 2 and 5 with $2n-3$ replaced by $n-2$, with the diagonal and
the subdiagonal fixed.

Conventions: the isochronous ranked tree shapes with `n` leaves are main's
`RankedTreeShape n 1` (one sampling event), and `fMatrix` is their F matrix, of size
`n + 1 - 2 = n - 1`, with rows and columns counted from the root from `0` as on the page. Main
proves that `fMatrix` is injective (`RankedTreeShape.fMatrix_injective`). The bijection is
therefore the statement that its range is the set of matrices above. In the constraints `f i j` is
the entry `F i j` read in `ℤ`, and `0` off the matrix. The page's indices need `n ≥ 2`.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`tree-shape-and-balance/f-matrices-of-heterochronous-ranked-tree-shapes/`
`f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md`, which credits
[C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, *Generalizing matrix
representations to fully heterochronous ranked tree shapes*
(Theorem 1)][jenningsshaffer2026generalizing] (not read; unverified). -/
public theorem_wanted range_fMatrix_isochronous {n : ℕ} (hn : 2 ≤ n) :
    Set.range (RankedTreeShape.fMatrix (n := n) (m := 1)) =
      {F | let f : ℕ → ℕ → ℤ := fun i j =>
          if h : i < n + 1 - 2 ∧ j < n + 1 - 2 then (F ⟨i, h.1⟩ ⟨j, h.2⟩ : ℤ) else 0
        (∀ i j : Fin (n + 1 - 2), i < j → F i j = 0) ∧
        (∀ i j, 1 ≤ j → j ≤ i → i ≤ n - 2 → f i (j - 1) ≤ f i j) ∧
        (∀ i j, j < i → i ≤ n - 2 → f (i - 1) j - 1 ≤ f i j ∧ f i j ≤ f (i - 1) j) ∧
        (∀ i j, 2 ≤ i → i ≤ n - 2 → 1 ≤ j → j ≤ i - 2 →
          f i (j - 1) + f (i - 1) j - f (i - 1) (j - 1) - 1 ≤ f i j ∧
            f i j ≤ f i (j - 1) + f (i - 1) j - f (i - 1) (j - 1)) ∧
        (∀ i ≤ n - 2, f i i = i + 2) ∧ ∀ i, 1 ≤ i → i ≤ n - 2 → f i (i - 1) = i}

/-- **F matrices of fully heterochronous ranked tree shapes.** Fully heterochronous ranked tree
shapes with $n$ leaves are in bijection with the lower-triangular $(2n-2) \times (2n-2)$ matrices
$F$ of nonnegative integers such that
1. rows increase: $F_{i,j-1} \le F_{i,j}$ for $1 \le j \le i \le 2n-3$;
2. columns decrease by at most one: $F_{i-1,j} - 1 \le F_{i,j} \le F_{i-1,j}$ for
   $0 \le j < i \le 2n-3$;
3. the diagonal is positive with $F_{0,0} = 2$, $F_{i,i} = F_{i-1,i-1} \pm 1$ for $0 < i < 2n-3$
   ($-1$ at a sampling event, $+1$ at a coalescent event), and $F_{2n-3,2n-3} = 1$;
4. the subdiagonal is $F_{i,i-1} = F_{i-1,i-1} - 1$ for $1 \le i \le 2n-3$;
5. every remaining entry ($2 \le i \le 2n-3$, $1 \le j \le i-2$) is pinned by its three
   neighbours:
   $F_{i,j-1} + F_{i-1,j} - F_{i-1,j-1} - 1 \le F_{i,j} \le F_{i,j-1} + F_{i-1,j} - F_{i-1,j-1}$.

Conventions: a fully heterochronous ranked tree shape with `n` leaves samples each leaf at its own
time. It is main's `RankedTreeShape n n` (`n` sampling events of one leaf each), and `fMatrix` is
its F matrix, of size `n + n - 2 = 2n - 2`, with rows and columns counted from the root from `0`
as on the page. Main proves that `fMatrix` is injective (`RankedTreeShape.fMatrix_injective`).
The bijection is therefore the statement that its range is the set of matrices above. In the
constraints `f i j` is the entry `F i j` read in `ℤ`, and `0` off the matrix. The page's
parenthetical reading of the diagonal steps is not a separate constraint. The page's indices need
`n ≥ 2`.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`tree-shape-and-balance/f-matrices-of-heterochronous-ranked-tree-shapes/`
`f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md`, which credits
[C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, *Generalizing matrix
representations to fully heterochronous ranked tree shapes*
(Theorem 2)][jenningsshaffer2026generalizing] (not read; unverified). -/
public theorem_wanted range_fMatrix_fullyHeterochronous {n : ℕ} (hn : 2 ≤ n) :
    Set.range (RankedTreeShape.fMatrix (n := n) (m := n)) =
      {F | let f : ℕ → ℕ → ℤ := fun i j =>
          if h : i < n + n - 2 ∧ j < n + n - 2 then (F ⟨i, h.1⟩ ⟨j, h.2⟩ : ℤ) else 0
        (∀ i j : Fin (n + n - 2), i < j → F i j = 0) ∧
        (∀ i j, 1 ≤ j → j ≤ i → i ≤ 2 * n - 3 → f i (j - 1) ≤ f i j) ∧
        (∀ i j, j < i → i ≤ 2 * n - 3 → f (i - 1) j - 1 ≤ f i j ∧ f i j ≤ f (i - 1) j) ∧
        (f 0 0 = 2 ∧
          (∀ i, 0 < i → i < 2 * n - 3 →
            f i i = f (i - 1) (i - 1) + 1 ∨ f i i = f (i - 1) (i - 1) - 1) ∧
          f (2 * n - 3) (2 * n - 3) = 1 ∧ ∀ i ≤ 2 * n - 3, 0 < f i i) ∧
        (∀ i, 1 ≤ i → i ≤ 2 * n - 3 → f i (i - 1) = f (i - 1) (i - 1) - 1) ∧
        ∀ i j, 2 ≤ i → i ≤ 2 * n - 3 → 1 ≤ j → j ≤ i - 2 →
          f i (j - 1) + f (i - 1) j - f (i - 1) (j - 1) - 1 ≤ f i j ∧
            f i j ≤ f i (j - 1) + f (i - 1) j - f (i - 1) (j - 1)}

/-- **Admissible diagonals of fully heterochronous F matrices.** Any sequence of positive integers
$f_0 = 2$, $f_i = f_{i-1} \pm 1$, $f_i \le 2n - i - 2$ ($0 \le i \le N \le 2n-3$) is the initial
diagonal of some F matrix of a fully heterochronous ranked tree shape with $n$ leaves.

Conventions: the sequence is `d : ℕ → ℕ`, read on `0, …, N`. The F matrices are those of main's
`RankedTreeShape n n`, as for `range_fMatrix_fullyHeterochronous`. The page's indices need
`n ≥ 2`.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`tree-shape-and-balance/f-matrices-of-heterochronous-ranked-tree-shapes/`
`f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md`, which credits
[C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, *Generalizing matrix
representations to fully heterochronous ranked tree shapes*
(Corollary 1)][jenningsshaffer2026generalizing] (not read; unverified). -/
public theorem_wanted exists_fMatrix_diag_fullyHeterochronous {n : ℕ} (hn : 2 ≤ n) (N : ℕ)
    (hN : N ≤ 2 * n - 3) (d : ℕ → ℕ) (h0 : d 0 = 2)
    (hstep : ∀ i, 0 < i → i ≤ N → d i = d (i - 1) + 1 ∨ d i + 1 = d (i - 1))
    (hpos : ∀ i ≤ N, 0 < d i) (hle : ∀ i ≤ N, d i ≤ 2 * n - i - 2) :
    ∃ T : RankedTreeShape n n, ∀ i (hi : i ≤ N),
      T.fMatrix ⟨i, by omega⟩ ⟨i, by omega⟩ = d i

/-- **Single-pass filling of fully heterochronous F matrices.** Call a partial filling of the first
$N$ rows and the first $M + 1$ entries of row $N$ (lexicographic order) an F-sequence if its
diagonal satisfies the conditions of the diagonal corollary, its entries off the diagonal and the
subdiagonal satisfy $L(i,j) \le f_{i,j} \le U(i,j)$ with
$L(i,j) = \max(f_{i,j-1}, f_{i-1,j} - 1, f_{i,j-1} + f_{i-1,j} - f_{i-1,j-1} - 1)$ and
$U(i,j) = \min(f_{i-1,j}, f_{i,j-1} + f_{i-1,j} - f_{i-1,j-1})$ (entries with a negative index read
as $0$), and $f_{i-1,j} = f_{i-1,i-1} \implies f_{i,j} = f_{i-1,i-1} - 1$. Every F-sequence extends
by one entry to an F-sequence, so F matrices can be filled in one pass without backtracking.

Conventions: a partial filling up to the position `(N, M)`, with `M ≤ N`, is a function
`f : ℕ → ℕ → ℕ` read on the filled positions: the `(i, j)` with `j ≤ i` and either `i < N`, or
`i = N` and `j ≤ M`. `IsFSeq N M f` is the page's F-sequence condition on those positions, with
the diagonal conditions of `exists_fMatrix_diag_fullyHeterochronous`, and the forced-value
condition on every filled entry below the diagonal. On the subdiagonal that condition gives
$f_{i,i-1} = f_{i-1,i-1} - 1$, the page's subdiagonal rule. The next position in lexicographic
order is `(N, M + 1)` if `M < N` and `(N + 1, 0)` otherwise, and the statement covers every next
position inside the `(2n - 2) × (2n - 2)` matrix. The page's parenthetical description of how to
choose the new entry is not part of the statement. The page's indices need `n ≥ 2`.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`tree-shape-and-balance/f-matrices-of-heterochronous-ranked-tree-shapes/`
`f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md`, which credits
[C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, *Generalizing matrix
representations to fully heterochronous ranked tree shapes*
(Proposition 1)][jenningsshaffer2026generalizing] (not read; unverified). -/
public theorem_wanted fSequence_extends {n : ℕ} (hn : 2 ≤ n) :
    let IsFSeq : ℕ → ℕ → (ℕ → ℕ → ℕ) → Prop := fun N M f =>
      let e : ℤ → ℤ → ℤ := fun i j => if 0 ≤ i ∧ 0 ≤ j then (f i.toNat j.toNat : ℤ) else 0
      let filled : ℕ → ℕ → Prop := fun i j => j ≤ i ∧ (i < N ∨ (i = N ∧ j ≤ M))
      (∀ i, filled i i →
        (i = 0 → e 0 0 = 2) ∧
        (0 < i → e i i = e (i - 1) (i - 1) + 1 ∨ e i i = e (i - 1) (i - 1) - 1) ∧
        0 < e i i ∧ e i i ≤ 2 * n - i - 2) ∧
      (∀ i j, filled i j → j + 2 ≤ i →
        max (max (e i (j - 1)) (e (i - 1) j - 1))
            (e i (j - 1) + e (i - 1) j - e (i - 1) (j - 1) - 1) ≤ e i j ∧
          e i j ≤ min (e (i - 1) j) (e i (j - 1) + e (i - 1) j - e (i - 1) (j - 1))) ∧
      ∀ i j, filled i j → 1 ≤ i → j < i →
        e (i - 1) j = e (i - 1) (i - 1) → e i j = e (i - 1) (i - 1) - 1
    ∀ (N M : ℕ) (f : ℕ → ℕ → ℕ), M ≤ N → IsFSeq N M f →
      (if M < N then N else N + 1) ≤ 2 * n - 3 →
      ∃ v : ℕ, IsFSeq (if M < N then N else N + 1) (if M < N then M + 1 else 0)
        (fun i j => if i = (if M < N then N else N + 1) ∧ j = (if M < N then M + 1 else 0)
          then v else f i j)

/-- **The forced-value condition is needed.** Without the forced-value condition of
`fSequence_extends`, a partial matrix can satisfy constraints 1–5 so far and still have no valid
completion: the page's $n = 3$ example with rows $2 \mid 1\ 3 \mid 0\ 2\ 2 \mid 0\ 2$ is forced to
$F_{3,2} = F_{3,3} = 1$, so $F_{3,1} = 2$ breaks row monotonicity. Hence no fully heterochronous
ranked tree shape with $3$ leaves has an F matrix beginning with these entries.

Conventions: the F matrices are those of main's `RankedTreeShape 3 3`, of size `4`, with rows and
columns counted from the root from `0` as on the page.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`tree-shape-and-balance/f-matrices-of-heterochronous-ranked-tree-shapes/`
`f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md`, which credits
[C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, *Generalizing matrix
representations to fully heterochronous ranked tree shapes*
(Proposition 1)][jenningsshaffer2026generalizing] (not read; unverified). -/
public theorem_wanted not_exists_fMatrix_three_example :
    ¬∃ T : RankedTreeShape 3 3,
      T.fMatrix 0 0 = 2 ∧ T.fMatrix 1 0 = 1 ∧ T.fMatrix 1 1 = 3 ∧ T.fMatrix 2 0 = 0 ∧
        T.fMatrix 2 1 = 2 ∧ T.fMatrix 2 2 = 2 ∧ T.fMatrix 3 0 = 0 ∧ T.fMatrix 3 1 = 2

end WantedExt.Biology.Phylogenetics.FullyHeterochronousFMatrix
