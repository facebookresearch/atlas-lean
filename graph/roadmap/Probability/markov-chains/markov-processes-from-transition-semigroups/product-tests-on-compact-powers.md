# Product tests on compact powers

Let $E$ be a nonempty compact metric space, let $k\ge1$ be an integer, and let $\nu_N,\nu$ be Borel probability measures on $E^k$. If

$$\int_{E^k}\prod_{i=1}^k f_i(x_i)\,d\nu_N(x)\longrightarrow\int_{E^k}\prod_{i=1}^k f_i(x_i)\,d\nu(x)$$

for every $f_1,\ldots,f_k\in C(E,\mathbb R)$, then $\nu_N$ converges weakly to $\nu$. The converse holds because each product test is bounded and continuous.

The finite linear combinations of product tests form an algebra: products of two such tests are again product tests, and taking every $f_i=1$ gives the constant one. If two tuples differ, a continuous function of one differing coordinate separates them. The real Stone–Weierstrass theorem therefore gives uniform density on the compact space $E^k$. For a continuous test $g$ and an approximating combination $h$ with $\|g-h\|_\infty<\epsilon$, replacing $g$ by $h$ in the two integrals costs at most $2\epsilon$ in total, since both measures have mass one. Convergence for $h$ follows by linearity. Letting $\epsilon$ decrease to zero gives convergence for $g$.

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- [Mathlib, `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L398), specialized to real continuous functions, for the density step.
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley, 1986, Chapter 4, p. 168, (2.24)–(2.26), for the product tests on finite-dimensional laws.
