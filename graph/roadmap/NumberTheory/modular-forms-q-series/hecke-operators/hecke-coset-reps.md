# Hecke Coset Reps

The finite set of `heckeDiagMatrix p` and the `heckeUpperMatrix p j`, $0 \le j < p$, in
$\mathrm{GL}_2(\mathbb{R})$. For $p \ne 0$ these are the matrices
$\begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}$.
For a prime $p$, the sum of main's `ModularForm.heckeT k p` is a sum over this set, a separate
theorem (`CuspForm.sum_heckeCosetReps`). That the set then has $p + 1$ elements is also a separate
fact, not proved by this definition: the upper-right entry distinguishes the $p$ upper matrices,
and the upper-left entry distinguishes the diagonal one, as $p > 1$.
