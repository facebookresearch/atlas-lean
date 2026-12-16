# Pontryagin–Thom isomorphism for framed cobordism

For every integer $k \ge 0$, the Pontryagin–Thom collapse construction induces a canonical isomorphism $\Phi_k \colon \Omega_k^{\mathrm{fr}} \xrightarrow{\sim} \pi_k^s$ from the $k$-th framed bordism group to the $k$-th stable homotopy group of spheres, assembling into a graded ring isomorphism $\Omega_*^{\mathrm{fr}} \xrightarrow{\sim} \pi_*^s$.

For a framed $k$-manifold $(M, \varphi)$ embedded in $\mathbb{R}^{k+N} \subset S^{k+N} = \mathbb{R}^{k+N} \cup \{\infty\}$, choose an open tubular neighborhood $U \cong M \times \mathbb{R}^N$ identified via $\varphi$. The **Pontryagin–Thom collapse map** $c_{(M, \varphi)} \colon S^{k+N} \to S^N = \mathbb{R}^N \cup \{\infty\}$ projects $U \cong M \times \mathbb{R}^N$ onto the normal fiber $\mathbb{R}^N$ and collapses $S^{k+N} \setminus U$ to $\infty$.

1. For fixed $k \ge 0$ and $N \ge 1$, the collapse map induces a bijection from framed cobordism classes of framed $k$-submanifolds of $\mathbb{R}^{k+N}$ to $\pi_{k+N}(S^N)$, with inverse obtained by smoothly approximating a map $f \colon S^{k+N} \to S^N$ so that $0 \in \mathbb{R}^N \subset S^N$ is a regular value and equipping $M = f^{-1}(0)$ with the pullback framing of $T_0 \mathbb{R}^N$.
2. Stabilization $M \subset \mathbb{R}^{k+N} \hookrightarrow \mathbb{R}^{k+N+1}$ corresponds to suspension $E \colon \pi_{k+N}(S^N) \to \pi_{k+N+1}(S^{N+1})$. Passing to the limit $N \to \infty$ (which stabilizes once $N \ge k + 2$) yields a graded ring isomorphism

$$
\Phi \colon \Omega_*^{\mathrm{fr}} \xrightarrow{\;\sim\;} \pi_*^s = \bigoplus_{k \ge 0} \pi_k(\mathbb{S}),
$$

sending disjoint union to addition and Cartesian product to the composition (equivalently smash) product on $\pi_*^s$.

## Expansion

Break the proof into: (1) tubular neighborhood uniqueness up to ambient isotopy and well-definedness of the collapse homotopy class under framed cobordism in $\mathbb{R}^{k+N} \times [0, 1]$; (2) smooth approximation and Sard/Thom transversality producing a regular value $0 \in S^N$ and relative transversality for homotopies $S^{k+N} \times [0, 1] \to S^N$ giving the framed cobordism inverse; (3) compatibility of embedding stabilization with topological suspension $E$; and (4) verification that disjoint union maps to track addition and Cartesian product maps to the smash product on spheres.

## Depends on

- [Framed bordism ring](framed-bordism-ring.md)
- [Comparison of suspension-colimit and spectrum homotopy groups](stabilization-colimit-spectrum-homotopy.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Proof depends on

- [Framed bordism ring](framed-bordism-ring.md)
- [Comparison of suspension-colimit and spectrum homotopy groups](stabilization-colimit-spectrum-homotopy.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/tubular-smooth-retraction.md)
- [Approximation by maps having zero as a regular value, compact case](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/thom-transversality-theorem/thom-transversality-compact-source-unifo.md)
- [Freudenthal suspension theorem](../../unstable-to-stable-and-serre-finiteness/freudenthal-suspension-theorem.md)

## Sources

- J. W. Milnor, [*Topology from the Differentiable Viewpoint*](https://doi.org/10.1515/9781400881802), Princeton University Press, 1997, Section 7, Theorem (Pontryagin), pp. 42–50.
- R. E. Stong, [*Notes on Cobordism Theory*](https://doi.org/10.1515/9781400879977), Princeton University Press, 1968, Chapter II, Theorem, pp. 18–25.
- A. A. Kosinski, [*Differential Manifolds*](https://doi.org/10.1016/C2013-0-07410-5), Academic Press, 1993, Chapter IX, Section 5, Theorem 5.5.
