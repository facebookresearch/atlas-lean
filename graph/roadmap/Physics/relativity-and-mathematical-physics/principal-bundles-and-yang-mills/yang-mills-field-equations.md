# Yang–Mills field equations

A smooth connection $A$ is a critical point of the Yang–Mills action under all compactly supported connection variations if and only if its curvature satisfies $d_A(\star F_A) = 0$, equivalently $d_A^* F_A = 0$.

Let $(M, g)$ be an oriented smooth $n$-dimensional pseudo-Riemannian manifold ($n \ge 2$) of signature $(p, q)$ (with $q$ negative eigenvalues), let $\pi : P \to M$ be a smooth principal $G$-bundle, and fix a nondegenerate $\operatorname{Ad}$-invariant symmetric bilinear pairing $\langle \cdot, \cdot \rangle_{\mathfrak{g}}$ on $\mathfrak{g}$.

For any smooth connection $A \in \mathcal{A}(P)$ and any compactly supported variation $a \in \Omega^1_c(U; \operatorname{ad} P)$ on a relatively compact open subset $U \Subset M$, the family $A_t = A + t a$ lies in $\mathcal{A}(P)$ and its curvature expands as

$$
F_{A + t a} = F_A + t\, d_A a + \frac{t^2}{2} [a \wedge a].
$$

Define the formal codifferential $d_A^*$ from $\Omega^k(M; \operatorname{ad} P)$ to $\Omega^{k-1}(M; \operatorname{ad} P)$ by $d_A^* \beta = (-1)^{n(k+1)+1+q} \star d_A \star \beta$, which satisfies the integration-by-parts identity

$$
\int_M \langle d_A \alpha, \beta \rangle_{\mathfrak{g}, g}\,\mathrm{vol}_g = \int_M \langle \alpha, d_A^* \beta \rangle_{\mathfrak{g}, g}\,\mathrm{vol}_g
$$

whenever $\alpha$ or $\beta$ has compact support.

**Theorem (Yang–Mills equations).** A smooth connection $A \in \mathcal{A}(P)$ satisfies $\left.\frac{d}{dt}\right|_{t=0} \mathcal{YM}_U(A + t a) = 0$ for every relatively compact open $U \Subset M$ and every $a \in \Omega^1_c(U; \operatorname{ad} P)$ if and only if

$$
d_A^* F_A = 0, \qquad \text{equivalently} \qquad d_A(\star F_A) = 0.
$$

In local coordinates, this second-order nonlinear PDE system for $A_\mu$ reads $\frac{1}{\sqrt{|g|}}\,\partial_\mu\bigl(\sqrt{|g|}\,F^{\mu\nu}\bigr) + [A_\mu, F^{\mu\nu}] = 0$, with $|g| = |\det g_{\mu\nu}|$. Coupled to a matter field with $\operatorname{ad} P$-valued current $1$-form $J$, the inhomogeneous Yang–Mills equation is $d_A^* F_A = J$; for $G = \mathrm{U}(1)$, the homogeneous and inhomogeneous equations together recover Maxwell's equations $dF = 0$ and $d^* F = J$.

## Depends on

- [Yang–Mills action functional](yang-mills-action-functional.md)

## Proof depends on

- [Yang–Mills action functional](yang-mills-action-functional.md)
- [Associated vector bundles and covariant exterior derivative](associated-vector-bundle-and-covariant-derivative.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 7, §7.2, Theorems 7.2.10 and 7.2.12 (codifferential adjointness), and §7.3, Theorem 7.3.9 (Euler–Lagrange derivation of the Yang–Mills equations).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapters 4–5 (variational derivation of the Yang–Mills field equations).
- S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press, 1990. https://doi.org/10.1093/oso/9780198535539.001.0001, Chapter 2, §2.1.4 (Yang–Mills equation $d_A^* F_A = 0$).
