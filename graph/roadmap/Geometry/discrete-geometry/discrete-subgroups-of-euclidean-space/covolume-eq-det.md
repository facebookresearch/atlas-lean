# The covolume of a lattice in ℝⁿ is the absolute value of a determinant

Let $\iota$ be a finite set and $L \subseteq \mathbb{R}^\iota$ a [lattice](z-lattice.md): an
additive subgroup, discrete in the subspace topology, that spans $\mathbb{R}^\iota$. Let
$(b_i)_{i \in \iota}$ be a basis of $L$ as a $\mathbb{Z}$-module, indexed by the same set $\iota$, and
let $B$ be the $\iota \times \iota$ real matrix whose row $i$ is the vector $b_i$. Then the
[covolume](covolume.md) of $L$ for Lebesgue measure is

$$\operatorname{covol}(L) = |\det B|.$$

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), Definition 5 (for a full-rank lattice the determinant equals $|\det B|$).
