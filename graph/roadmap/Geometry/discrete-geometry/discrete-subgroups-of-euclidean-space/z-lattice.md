# Lattice in a normed vector space

Let $K$ be a normed field and $E$ a normed vector space over $K$. Let $L \subseteq E$ be a
$\mathbb{Z}$-submodule of $E$, that is, an additive subgroup, which is discrete in the subspace
topology. Then $L$ is a *$\mathbb{Z}$-lattice* of $E$ (over $K$) if it spans $E$ as a $K$-vector
space:

$$\operatorname{span}_K(L) = E.$$

Discreteness is part of the setting: the notion is only defined for a discrete $L$. No
finite-dimensionality of $E$ is required by the definition. The main case is $K = \mathbb{R}$ and
$E = \mathbb{R}^n$, where a lattice is a discrete subgroup of $\mathbb{R}^n$ that is not contained in
any proper linear subspace; for example $\mathbb{Z}^n$, and more generally the set of integer
combinations of a basis of $\mathbb{R}^n$.

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), Definition 1 (a lattice as the integer combinations of linearly independent
  vectors; full-rank when their number is the dimension) and Corollary 6 (lattice points are
  uniformly separated).
