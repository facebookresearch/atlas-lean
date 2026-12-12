# Klein–Gordon inner product and the positive-frequency Hilbert space

For $m > 0$ the Klein–Gordon form $i\int(\bar\phi\, \partial_t\psi - \partial_t\bar\phi\, \psi)\, d^3x$ on spatially Schwartz solutions of $(\partial_t^2 - \Delta + m^2)\phi = 0$ is time-independent. It is positive definite on positive-frequency solutions, negative definite on negative-frequency ones, and maps the positive-frequency solutions isometrically onto a dense subspace of $L^2(\mathbb{R}^3, d^3p/((2\pi)^3 2\omega_p))$.

**Setting.** Fix $m > 0$ and write $\omega_p = \sqrt{|\mathbf{p}|^2 + m^2}$ for $\mathbf{p} \in \mathbb{R}^3$, with metric $\eta = \operatorname{diag}(+1, -1, -1, -1)$ and $p \cdot x = \omega_p t - \mathbf{p} \cdot \mathbf{x}$ for $p = (\omega_p, \mathbf{p})$ and $x = (t, \mathbf{x})$. Let $\mathcal{S}(\mathbb{R}^3)$ be the Schwartz space and let $\mathcal{K}_m$ be the space of functions $\phi \in C^\infty(\mathbb{R} \times \mathbb{R}^3; \mathbb{C})$ with

$$
\partial_t^2 \phi - \Delta \phi + m^2 \phi = 0, \qquad \phi(t, \cdot) \in \mathcal{S}(\mathbb{R}^3) \text{ and } \partial_t \phi(t, \cdot) \in \mathcal{S}(\mathbb{R}^3) \text{ for every } t \in \mathbb{R}.
$$

Let $d\mu(\mathbf{p}) = d^3p / ((2\pi)^3\, 2\omega_p)$; it is the image of the Lorentz-invariant measure on the mass hyperboloid $\{p : p \cdot p = m^2,\ p^0 > 0\}$ under $p \mapsto \mathbf{p}$. For $\phi, \psi \in \mathcal{K}_m$ and $t \in \mathbb{R}$ set

$$
\langle \phi, \psi \rangle_{\mathrm{KG}}(t) = i \int_{\mathbb{R}^3} \left( \overline{\phi(t, \mathbf{x})}\, \partial_t \psi(t, \mathbf{x}) - \partial_t \overline{\phi(t, \mathbf{x})}\, \psi(t, \mathbf{x}) \right) d^3x .
$$

**Theorem.**

1. **Mode expansion:** every $\phi \in \mathcal{K}_m$ has a unique representation

    $$
    \phi(t, \mathbf{x}) = \int_{\mathbb{R}^3} \left( a(\mathbf{p})\, e^{-i p \cdot x} + b(\mathbf{p})\, e^{i p \cdot x} \right) d\mu(\mathbf{p})
    $$

    with $a, b \in \mathcal{S}(\mathbb{R}^3)$, and every such pair $(a, b)$ defines an element of $\mathcal{K}_m$. Call $\phi$ of **positive frequency** if $b = 0$ and of **negative frequency** if $a = 0$; let $\mathcal{K}_m^\pm$ be these subspaces, so $\mathcal{K}_m = \mathcal{K}_m^+ \oplus \mathcal{K}_m^-$.
2. **Conservation and explicit form:** for $\phi \leftrightarrow (a, b)$ and $\psi \leftrightarrow (c, d)$, and every $t \in \mathbb{R}$,

    $$
    \langle \phi, \psi \rangle_{\mathrm{KG}}(t) = \int_{\mathbb{R}^3} \left( \overline{a(\mathbf{p})}\, c(\mathbf{p}) - \overline{b(\mathbf{p})}\, d(\mathbf{p}) \right) d\mu(\mathbf{p}).
    $$

    In particular $\langle \phi, \psi \rangle_{\mathrm{KG}}(t)$ does not depend on $t$, and $\mathcal{K}_m^+$ and $\mathcal{K}_m^-$ are orthogonal for it.
3. **Definiteness:** $\langle \phi, \phi \rangle_{\mathrm{KG}} > 0$ for every nonzero $\phi \in \mathcal{K}_m^+$, and $\langle \phi, \phi \rangle_{\mathrm{KG}} < 0$ for every nonzero $\phi \in \mathcal{K}_m^-$; the form is indefinite on $\mathcal{K}_m$.
4. **One-particle Hilbert space:** the map $\phi \mapsto a$ is a linear isometry from $(\mathcal{K}_m^+, \langle \cdot, \cdot \rangle_{\mathrm{KG}})$ onto the dense subspace $\mathcal{S}(\mathbb{R}^3)$ of $L^2(\mathbb{R}^3, d\mu)$, so it extends to a unitary isomorphism from the completion of $\mathcal{K}_m^+$ onto $L^2(\mathbb{R}^3, d\mu)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. M. Wald, *Quantum Field Theory in Curved Spacetime and Black Hole Thermodynamics*, University of Chicago Press, 1994, Chapter 3 (the Klein–Gordon inner product and the one-particle Hilbert space of positive-frequency solutions in Minkowski spacetime).
- C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill, 1980, §3-1 (the Klein–Gordon field, its conserved scalar product and the invariant measure $d^3p/(2\omega_p)$).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 24 (positive-frequency solutions and the Klein–Gordon equation).
