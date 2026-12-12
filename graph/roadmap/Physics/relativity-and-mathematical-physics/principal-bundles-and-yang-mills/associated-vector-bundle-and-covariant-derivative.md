# Associated vector bundles and covariant exterior derivative

A linear representation $\rho : G \to \mathrm{GL}(V)$ associates to a principal $G$-bundle a vector bundle $E = P \times_\rho V$ on which a principal connection induces the covariant exterior derivative $d_A$ with $d_A^2 = \rho_*(F_A)$.

Let $\pi : P \to M$ be a smooth principal $G$-bundle and $\rho : G \to \mathrm{GL}(V)$ a smooth linear representation of $G$ on a finite-dimensional real or complex vector space $V$, with derived Lie algebra representation $\rho_* : \mathfrak{g} \to \operatorname{End}(V)$. The **associated vector bundle** is the quotient manifold

$$
E = P \times_\rho V = (P \times V) / G, \qquad (pg, v) \sim (p, \rho(g)v),
$$

with projection $[p, v] \mapsto \pi(p)$. For each integer $k \ge 0$, smooth $E$-valued $k$-forms $\Omega^k(M; E)$ correspond canonically to basic (horizontal, $G$-equivariant) $V$-valued $k$-forms $\Omega^k_{\mathrm{hor}}(P; V)^G$, where equivariance means $(R_g)^* \tilde\alpha = \rho(g^{-1}) \circ \tilde\alpha$.

Given a principal connection $\omega \in \mathcal{A}(P)$, the **covariant exterior derivative** $d_A : \Omega^k(M; E) \to \Omega^{k+1}(M; E)$ is defined via this isomorphism by

$$
\widetilde{d_A \alpha} = D \tilde\alpha = d \tilde\alpha + \rho_*(\omega) \wedge \tilde\alpha.
$$

It satisfies the graded Leibniz rule

$$
d_A(\eta \wedge \alpha) = d\eta \wedge \alpha + (-1)^p \eta \wedge d_A \alpha
$$

for $\eta \in \Omega^p(M)$ and $\alpha \in \Omega^k(M; E)$, and its square measures the curvature:

$$
d_A^2 \alpha = \rho_*(F_A) \wedge \alpha \qquad \text{for all } \alpha \in \Omega^k(M; E),
$$

where $F_A \in \Omega^2(M; \operatorname{ad} P)$ is the bundle-valued curvature corresponding to $\Omega$. For $k = 0$, $d_A : \Gamma(E) \to \Omega^1(M; E)$ is a linear Koszul connection $\nabla^A$ on $E$, and for $\rho = \operatorname{Ad}$ ($E = \operatorname{ad} P$), $d_A^2 \alpha = [F_A \wedge \alpha]$.

## Depends on

- [Principal bundles and Ehresmann connections](principal-bundle-and-ehresmann-connection.md)
- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)

## Proof depends on

- [Principal bundles and Ehresmann connections](principal-bundle-and-ehresmann-connection.md)
- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 4, §4.7 and Chapter 5, §§5.9 and 5.12–5.13 (associated vector bundles, covariant derivative, and exterior covariant derivative).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience / Wiley, 1963 (ISBN 978-0-471-15733-5), Chapter III, §1 (associated vector bundles and induced linear connections).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapter 3 (associated bundles and covariant derivatives).
