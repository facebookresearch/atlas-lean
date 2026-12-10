# Lefschetz fixed-point theorem

If $X$ is a finite simplicial complex, or more generally a retract of a finite simplicial complex, and $f:X\to X$ is a map with nonzero Lefschetz number, then $f$ has a fixed point. The Lefschetz number is defined more widely: for a space $X$ whose homology groups are finitely generated and vanish in high dimensions,

$$\tau(f)=\sum_{n}(-1)^n\operatorname{tr}\big(f_*:H_n(X)\to H_n(X)\big),$$

where the trace of an endomorphism of a finitely generated abelian group is that of the induced endomorphism of its quotient by torsion. Homotopic maps have the same Lefschetz number, and a map homotopic to the identity has the Euler characteristic $\chi(X)$ as its Lefschetz number. With real coefficients, for a space whose real [singular homology](../../homology-cohomology/singular-homology-functor.md) groups are finite dimensional and vanish in sufficiently high degrees, one sets

$$L(f)=\sum_{j\geq 0}(-1)^j\operatorname{tr}\big(f_*:H_j(X;\mathbb R)\to H_j(X;\mathbb R)\big),$$

which also depends only on the homotopy class of $f$. Compactness is essential: a translation of $\mathbb R$ has Lefschetz number $1$ and no fixed point. Local properties matter too, as the worked example below shows on a compact space.

## Why a fixed-point-free map has zero trace sum

The trace is additive for an endomorphism of a short exact sequence. Applied to the sequences $0\to B_j\to Z_j\to H_j\to0$ and $0\to Z_j\to C_j\to B_{j-1}\to0$ of boundaries, cycles, homology and chains, this shows that a chain endomorphism of a bounded complex of finite-dimensional vector spaces has the same alternating trace on chains as on homology. We apply this to the cellular chains of a finite complex, which compute singular homology, **not** to its generally infinite-dimensional singular chain groups.

Suppose $f$ has no fixed point on a finite simplicial complex $X$. With a metric on $X$, compactness gives $\varepsilon>0$ such that $d(x,f(x))>\varepsilon$ for all $x$. Choose a subdivision $L$ of $X$ whose simplex stars have diameter less than $\varepsilon/2$. Simplicial approximation gives a subdivision $K$ of $L$ and a simplicial map $g:K\to L$ homotopic to $f$, with $f(\sigma)$ contained in the star of the simplex $g(\sigma)$ for each simplex $\sigma$ of $K$. Then $g(\sigma)\cap\sigma=\varnothing$ for each simplex $\sigma$ of $K$: for $x\in\sigma$, $g(\sigma)$ lies within $\varepsilon/2$ of $f(x)$ and $\sigma$ lies within $\varepsilon/2$ of $x$. Since $g$ is simplicial, it takes the $n$-skeleton $K^n$ into $L^n\subseteq K^n$, so it induces a chain map of the cellular chain complex $H_n(K^n,K^{n-1})$ of $K$ to itself. Its matrix has zeros down the diagonal, because $g(\sigma)\cap\sigma=\varnothing$ for each $n$-simplex $\sigma$. So every trace vanishes, and the Lefschetz number of $f$, which is that of $g$, is $0$.

For a retraction $r:K\to X$ of a finite simplicial complex $K$ onto $X$, the composition $fr:K\to X\subseteq K$ has exactly the same fixed points as $f$. Since $r_*:H_n(K)\to H_n(X)$ is projection onto a direct summand, $\operatorname{tr}(f_*r_*)=\operatorname{tr}(f_*)$, and $fr$ has the same Lefschetz number as $f$. This proves the retract case.

## Two consequences

On $S^n$, $n\geq 1$, a map of degree $d$ has Lefschetz number $1+(-1)^nd$, which vanishes only for $d=(-1)^{n+1}$, the degree of the antipodal map. So every self-map of $S^n$ whose degree differs from that of the antipodal map has a fixed point. On a compact connected orientable surface of genus $g\geq 2$, a self-map homotopic to the identity has Lefschetz number $\chi=2-2g\neq0$ and therefore has a fixed point.

The theorem for finite simplicial complexes and their retracts, the integral Lefschetz number and the simplicial proof are in Allen Hatcher, [*Algebraic Topology*, §2.C, Theorem 2C.3, pp.179–181](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188). Frédéric Paulin defines the real Lefschetz number and gives its homotopy invariance, the chain trace identity and the sphere and surface applications in [*Topologie algébrique élémentaire*, E.85(2) and (4–5), pp.178–179](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), with [indications on pp.193–194](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193).

## Worked example

- [A fixed-point-free homeomorphism with Lefschetz number one](compact-double-limit-spiral.md)

## Expansion

Derived here, not stated by the cited sources: for a retract of a finite simplicial complex the integral homology groups are finitely generated, $H_n(X;\mathbb R)\cong H_n(X)\otimes\mathbb R$, and the trace of an endomorphism of $H_n(X)$ modulo torsion equals the trace of its extension of scalars to $\mathbb R$. So $L(f)=\tau(f)$ there, and the theorem holds with either number.
