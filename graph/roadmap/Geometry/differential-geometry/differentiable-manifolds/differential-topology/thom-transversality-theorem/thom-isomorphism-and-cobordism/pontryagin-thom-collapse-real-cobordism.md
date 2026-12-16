# Pontryagin–Thom theorem for unoriented and oriented cobordism

The Pontryagin–Thom collapse construction identifies the unoriented and oriented smooth cobordism rings with the homotopy groups of the universal Thom spectra $MO$ and $MSO$: $\Omega_n^O \cong \pi_n(MO)$ and $\Omega_n^{SO} \cong \pi_n(MSO)$ for every $n \ge 0$.

For each integer $k \ge 1$, let $\gamma_k \to BO(k)$ and $\tilde\gamma_k \to BSO(k)$ be the universal real and oriented rank-$k$ vector bundles over the infinite Grassmannians, with Thom spaces $MO(k) = \operatorname{Th}(\gamma_k)$ and $MSO(k) = \operatorname{Th}(\tilde\gamma_k)$.

Given a closed smooth $n$-manifold $M$, choose a smooth embedding $M \hookrightarrow \mathbb{R}^{n+k}$ with normal bundle $\nu$, collapse the complement of an open tubular neighborhood of $M$ in $S^{n+k} = \mathbb{R}^{n+k} \cup \{\infty\}$ to the basepoint, and compose with the classifying map $\operatorname{Th}(\nu) \to MO(k)$ (or $MSO(k)$ when $M$ is oriented). Passing to the stable limit $k \to \infty$ defines natural graded ring isomorphisms

$$\Phi^O : \Omega_n^O \xrightarrow{\;\sim\;} \pi_n(MO), \qquad \Phi^{SO} : \Omega_n^{SO} \xrightarrow{\;\sim\;} \pi_n(MSO)$$

for every $n \ge 0$, with inverses obtained by perturbing a representative map $S^{n+k} \to MO(k)$ to be smooth and transverse to the zero section $BO(k)$ and taking its preimage.

## Depends on

- [Unoriented and oriented smooth cobordism rings](smooth-cobordism-rings.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](../../tubular-smooth-retraction.md)
- [Approximation by maps having zero as a regular value, compact case](../thom-transversality-compact-source-unifo.md)
- [Homotopy groups of a spectrum](../../../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra-and-the-stable-homotopy-category/stable-homotopy-groups.md)

## Proof depends on

- [Unoriented and oriented smooth cobordism rings](smooth-cobordism-rings.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](../../tubular-smooth-retraction.md)
- [Approximation by maps having zero as a regular value, compact case](../thom-transversality-compact-source-unifo.md)
- [Pontryagin–Thom identification of complex bordism](../../../../../../Topology/algebraic-topology/complex-oriented-cohomology/pontryagin-thom.md)

## Sources

- R. Thom, [*Quelques propriétés globales des variétés différentiables*](https://doi.org/10.1007/BF02566923), Comment. Math. Helv. 28 (1954), 17–86, Theorem IV.6.
- R. E. Stong, [*Notes on Cobordism Theory*](https://doi.org/10.1515/9781400879977), Princeton University Press, 1968, Ch. II, pp. 18–26.
