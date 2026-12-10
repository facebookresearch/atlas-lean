# Self-dual Yang–Mills equations and topological instanton bound

On a closed oriented Riemannian $4$-manifold, the Yang–Mills action is bounded below by a topological Chern–Weil invariant, with equality precisely for self-dual or anti-self-dual connections, which automatically solve the Yang–Mills equations.

Let $(M, g)$ be a closed oriented smooth Riemannian $4$-manifold and $\pi : P \to M$ a smooth principal $\mathrm{SU}(N)$-bundle ($N \ge 2$) with associated fundamental complex vector bundle $E = P \times_{\mathrm{SU}(N)} \mathbb{C}^N$ and positive-definite $\operatorname{Ad}$-invariant inner product $\langle X, Y \rangle_{\mathfrak{g}} = -\operatorname{tr}(XY)$ on $\mathfrak{su}(N)$.

In Riemannian signature in dimension $4$, the Hodge star satisfies $\star^2 = +1$ on $\Omega^2(M; \operatorname{ad} P)$, giving an $L^2$-orthogonal decomposition into self-dual ($+1$ eigenspace) and anti-self-dual ($-1$ eigenspace) parts:

$$
F_A = F_A^+ + F_A^-, \qquad \star F_A^+ = F_A^+, \qquad \star F_A^- = -F_A^-.
$$

**Theorem (Topological lower bound and instanton equations).** Let $c_2(E)[M] \in \mathbb{Z}$ denote the second Chern number of $E$, represented by the connection-independent Chern–Weil integral

$$
c_2(E)[M] = \frac{1}{8\pi^2} \int_M \operatorname{tr}(F_A \wedge F_A).
$$

Then for every smooth connection $A \in \mathcal{A}(P)$:

1. The $L^2$ norms of $F_A^\pm$ satisfy

$$
\mathcal{YM}(A) = \frac{1}{2}\!\left(\|F_A^+\|_{L^2}^2 + \|F_A^-\|_{L^2}^2\right), \qquad 8\pi^2 c_2(E)[M] = \|F_A^-\|_{L^2}^2 - \|F_A^+\|_{L^2}^2.
$$

2. Consequently, the Yang–Mills action satisfies the topological lower bound

$$
\mathcal{YM}(A) \ge 4\pi^2 |c_2(E)[M]|.
$$

3. Equality holds if and only if $A$ is anti-self-dual ($F_A^+ = 0$, when $c_2(E)[M] \ge 0$) or self-dual ($F_A^- = 0$, when $c_2(E)[M] \le 0$).
4. Every self-dual or anti-self-dual connection satisfies $d_A(\star F_A) = \pm d_A F_A = 0$ by the second Bianchi identity, and therefore automatically solves the second-order Yang–Mills equations $d_A^* F_A = 0$.

## Depends on

- [Yang–Mills field equations](yang-mills-field-equations.md)
- [Second Bianchi identity for principal connections](second-bianchi-identity-for-principal-connections.md)

## Proof depends on

- [Yang–Mills field equations](yang-mills-field-equations.md)
- [Second Bianchi identity for principal connections](second-bianchi-identity-for-principal-connections.md)

## Sources

- S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press, 1990. https://doi.org/10.1093/oso/9780198535539.001.0001, Chapter 2, §2.1.4, pp. 40–42 (self-dual decomposition, second Chern number, and absolute minima of the Yang–Mills functional).
- M. F. Atiyah, N. J. Hitchin and I. M. Singer, "Self-duality in four-dimensional Riemannian geometry", *Proceedings of the Royal Society of London A* 362 (1978), 425–461. https://doi.org/10.1098/rspa.1978.0143, §1–§2 (self-dual Yang–Mills equations on oriented Riemannian $4$-manifolds).
