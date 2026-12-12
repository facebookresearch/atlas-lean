# Covering $\mathbb R^n$ by translates of a set along a lattice

Let $K\subseteq\mathbb R^n$ and let $L\le\mathbb R^n$ be an additive subgroup, in the application a [full-rank lattice](full-rank-lattice.md). The sumset is $K+L=\{k+\ell: k\in K,\ \ell\in L\}$. The lattice $L$ **covers** $K$ when

$$K+L=\mathbb R^n,$$

that is, when the translates $\ell+K$ with $\ell\in L$ cover every point of $\mathbb R^n$. The condition is exact: no point is left out, and covering almost every point does not suffice. It involves no volume, no symmetry of $K$ and no boundary condition on $K$.

## Sources

- [`LatticeCovers`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SingleLatticeCovering.lean#L17-L18): `K + (L : Set (Space n)) = Set.univ` for a set `K` and a `ℤ`-submodule `L` of `Fin n → ℝ`, in the source's Lean statement of the theorem.
- O. Ordentlich, O. Regev and B. Weiss, *New bounds on the density of lattice coverings*, J. Amer. Math. Soc. 35 (2022), 295–308, [doi:10.1090/JAMS/984](https://doi.org/10.1090/JAMS/984), §1: a lattice $L$ and a dilate $r\cdot K$ of a convex body satisfy $\mathbb R^n=L+r\cdot K$.
