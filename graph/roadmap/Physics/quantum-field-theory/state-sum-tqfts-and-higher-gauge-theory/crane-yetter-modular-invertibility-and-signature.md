# Signature formula for modular Crane–Yetter theory

When the input ribbon fusion category $\mathcal{B}$ is modular, the Crane–Yetter–Kauffman 4D state-sum invariant evaluates on any closed oriented $4$-manifold $M$ solely in terms of its Euler characteristic $\chi(M)$ and Hirzebruch signature $\sigma(M)$.

Let $\mathcal{B}$ be a [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md) over $\mathbb{C}$ with global dimension $N = \dim(\mathcal{B}) = \sum_{a \in \mathrm{Irr}(\mathcal{B})} d_a^2 \ne 0$ and [Gauss sums](../fusion-and-modular-tensor-categories/modular-s-and-t-matrices.md) $\tau_\pm = \sum_{a \in \mathrm{Irr}(\mathcal{B})} d_a^2 \theta_a^{\pm 1}$ (non-vanishing since $\tau_+ \tau_- = N$). Let $Z_{\mathrm{CY}}^{\mathcal{B}}$ be the [Crane–Yetter–Kauffman 4D state sum](crane-yetter-4d-state-sum.md).

**Theorem (Crane–Kauffman–Yetter signature formula).** For every closed oriented smooth (or PL) $4$-manifold $M$ with Euler characteristic $\chi(M)$ and Hirzebruch signature $\sigma(M)$, the modular Crane–Yetter invariant evaluates to

$$
Z_{\mathrm{CY}}^{\mathcal{B}}(M) = (\sqrt{N})^{\chi(M)} \, y^{\sigma(M)}, \qquad y = \frac{\tau_+}{\sqrt N},
$$

where the same square root of $N$ is used in both factors, $N \ne 0$ and $\tau_\pm \ne 0$ (established for general modular tensor categories by Crane–Kauffman–Yetter, and via skein theory for the Temperley–Lieb $\mathrm{SU}(2)_k$ family by Roberts).

## Expansion

A full breakdown of this theorem requires developing four intermediate ingredients:

- **4-manifold handle decompositions and 4D Kirby calculus:** handlebody presentations of closed oriented $4$-manifolds, dotted circles, and $2$-handle framing matrices.
- **Intersection form and Hirzebruch signature:** definition of $Q_M$ on $H_2(M; \mathbb{Z})/\text{torsion}$, $\sigma(M) = b_2^+ - b_2^-$, and additivity under connected sum.
- **4D chain-mail evaluation for ribbon categories:** identification of the Crane–Yetter state sum on a handle decomposition with the Reshetikhin–Turaev evaluation of the attaching link colored by the Kirby element $\Omega = \sum_a d_a X_a$, times a power of $N$ that depends only on the numbers of handles. This factor is needed: $S^4$ with one $0$-handle and one $4$-handle has the empty link, whose evaluation is $1$, while the invariant is $N$.
- **Modular handle-slide and stabilization identities:** showing non-degeneracy of $\mathcal{B}$ decouples $2$-handles via the Killing property of $\Omega$ and evaluates each $\pm 1$-framed unknot to $\tau_\pm$.

## Depends on

- [Modular S- and T-matrices and Gauss sums](../fusion-and-modular-tensor-categories/modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Crane–Yetter–Kauffman 4D state-sum TQFT](crane-yetter-4d-state-sum.md)

## Proof depends on

- [Modular S- and T-matrices and Gauss sums](../fusion-and-modular-tensor-categories/modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Crane–Yetter–Kauffman 4D state-sum TQFT](crane-yetter-4d-state-sum.md)

## Sources

- [L. Crane, L. H. Kauffman, D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramifications 6 (1997), 177–234, Proposition 6.2](https://doi.org/10.1142/s0218216597000145)
- [J. Roberts, *Skein theory and Turaev–Viro invariants*, Topology 34 (1995), 771–787, Theorem 2](https://doi.org/10.1016/0040-9383(94)00053-0)
