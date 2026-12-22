# Circuit polynomial of a represented matroid

Let $n$ be a nonnegative integer, let $L\subseteq\mathbb{C}^n$ be a linear subspace, and let $x_i$ be the $i$th coordinate form for $i\in[n]=\{1,\ldots,n\}$. A circuit $C$ is a subset of $[n]$ for which the indexed family $(x_i|_L)_{i\in C}$ is linearly dependent but every proper subfamily is independent. For coefficients $a_i\in\mathbb{C}\setminus\{0\}$ satisfying $\sum_{i\in C}a_i x_i|_L=0$, define the associated circuit polynomial in $\mathbb{C}[y_1,\ldots,y_n]$ by

$$
f_C=\sum_{i\in C}a_i\prod_{j\in C\setminus\{i\}}y_j.
$$

The empty product is $1$.

## Depends on

- [Representations of matroids over division rings](../../../../Combinatorics/matroid-theory/representability-of-matroids/representations-of-matroids-over-division-rings.md)

## Proof depends on

None.

## Sources

- Nicholas Proudfoot and David Speyer, A broken circuit ring, Beitr. Algebra Geom. 47 (2006), no. 1, 161–166; arXiv:math/0410069v2, §1, pp. 1–2.
