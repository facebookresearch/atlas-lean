# Framed bordism ring

For each integer $k \ge 0$, the framed bordism group $\Omega_k^{\mathrm{fr}}$ consists of cobordism classes of closed smooth $k$-manifolds equipped with a stable framing (a homotopy class of trivializations of the stable normal bundle). Disjoint union and Cartesian product make $\Omega_*^{\mathrm{fr}} = \bigoplus_{k \ge 0} \Omega_k^{\mathrm{fr}}$ a graded-commutative ring.

Fix an integer $k \ge 0$. A **framed $k$-manifold** embedded in $\mathbb{R}^{k+N}$ ($N \ge 0$) is a pair $(M, \varphi)$ where $M \subset \mathbb{R}^{k+N}$ is a closed smooth $k$-dimensional submanifold and $\varphi \colon \nu(M \hookrightarrow \mathbb{R}^{k+N}) \xrightarrow{\sim} M \times \mathbb{R}^N$ is a smooth trivialization of its normal bundle. Equivalently, a **stably framed closed $k$-manifold** is a closed smooth $k$-manifold $M$ equipped with an isomorphism $TM \oplus \underline{\mathbb{R}}^m \xrightarrow{\sim} \underline{\mathbb{R}}^{k+m}$ for some $m \ge 0$, considered up to stabilization by adding $\underline{\mathbb{R}}$ and homotopy of trivializations.

Two framed $k$-manifolds $(M_0, \varphi_0)$ and $(M_1, \varphi_1)$ in $\mathbb{R}^{k+N}$ are **framed cobordant** if there exists a compact smooth $(k+1)$-dimensional submanifold with boundary $W \subset \mathbb{R}^{k+N} \times [0, 1]$ meeting the boundary orthogonally in

$$
\partial W = (M_0 \times \{0\}) \sqcup (M_1 \times \{1\}),
$$

together with a framing $\Phi$ of the normal bundle of $W$ in $\mathbb{R}^{k+N} \times [0, 1]$ that restricts to $\varphi_0$ along $M_0 \times \{0\}$ and to $\varphi_1$ along $M_1 \times \{1\}$. Passing to the direct limit $N \to \infty$ via the standard inclusion $\mathbb{R}^{k+N} \hookrightarrow \mathbb{R}^{k+N+1}$ (extending a framing by the new unit normal vector) yields an abelian group $\Omega_k^{\mathrm{fr}}$ under disjoint union, with inverse given by reversing the sign of one normal frame vector. Taking Cartesian products of stably framed manifolds defines a graded-commutative associative ring structure on

$$
\Omega_*^{\mathrm{fr}} = \bigoplus_{k \ge 0} \Omega_k^{\mathrm{fr}}
$$

with unit given by a single positively framed point in $\Omega_0^{\mathrm{fr}} \cong \mathbb{Z}$.

## Depends on

- [Unoriented and oriented smooth cobordism rings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/thom-transversality-theorem/thom-isomorphism-and-cobordism/smooth-cobordism-rings.md)

## Proof depends on

- [Unoriented and oriented smooth cobordism rings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/thom-transversality-theorem/thom-isomorphism-and-cobordism/smooth-cobordism-rings.md)

## Sources

- J. W. Milnor, [*Topology from the Differentiable Viewpoint*](https://doi.org/10.1515/9781400881802), Princeton University Press, 1997, Section 7, pp. 42–50.
- R. E. Stong, [*Notes on Cobordism Theory*](https://doi.org/10.1515/9781400879977), Princeton University Press, 1968, Chapter II, pp. 18–25.
