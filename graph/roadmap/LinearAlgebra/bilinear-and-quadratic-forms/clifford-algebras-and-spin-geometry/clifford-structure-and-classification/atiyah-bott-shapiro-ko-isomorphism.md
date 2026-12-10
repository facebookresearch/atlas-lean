# Atiyah–Bott–Shapiro isomorphism with topological K-theory of spheres

The difference-bundle construction maps the graded Clifford module ring $A_*$ isomorphically onto the reduced real $K$-theory ring $\bigoplus_{k \ge 0} \widetilde{KO}(S^k)$ (and $A_*^{\mathbb{C}}$ onto $\bigoplus_{k \ge 0} \widetilde{K}(S^k)$), identifying the degree-$8$ Clifford generator with the real Bott element.

For $k = 0$, $A_0 \cong \mathbb{Z} \cong \widetilde{KO}(S^0)$ sends a graded $C\ell(0, 0)$-module $M^0 \oplus M^1$ to $\dim M^0 - \dim M^1$. For $k \ge 1$, let $D^k \subset \mathbb{R}^k$ be the closed unit ball with boundary sphere $S^{k-1}$, and identify $D^k / S^{k-1} \cong S^k$. Given a finite-dimensional $\mathbb{Z}/2$-graded $C\ell(0, k)$-module $M = M^0 \oplus M^1$, Clifford multiplication by $v \in S^{k-1}$ defines an isomorphism $\mu(v) : M^0 \xrightarrow{\sim} M^1$ over $S^{k-1}$, determining a relative difference class $\varphi_k([M]) = [D^k \times M^0, D^k \times M^1; \mu] \in KO(D^k, S^{k-1}) \cong \widetilde{KO}(S^k)$.

**Theorem (Atiyah–Bott–Shapiro, 1964).** The assignment $[M] \mapsto \varphi_k([M])$ vanishes on $i^*(\mathfrak{M}_{k+1})$ and descends to graded ring isomorphisms

$$
\varphi : A_* = \bigoplus_{k \ge 0} A_k \xrightarrow{\;\sim\;} \bigoplus_{k \ge 0} \widetilde{KO}(S^k), \qquad \varphi^{\mathbb{C}} : A_*^{\mathbb{C}} = \bigoplus_{k \ge 0} A_k^{\mathbb{C}} \xrightarrow{\;\sim\;} \bigoplus_{k \ge 0} \widetilde{K}(S^k).
$$

In particular, $\varphi_8(\lambda) \in \widetilde{KO}(S^8) \cong \mathbb{Z}$ is the real Bott generator $\beta_{\mathbb{R}}$ (and for the generator $\lambda_{\mathbb{C}}$ of $A_2^{\mathbb{C}} \cong \mathbb{Z}$, $\varphi_2^{\mathbb{C}}(\lambda_{\mathbb{C}}) \in \widetilde{K}(S^2) \cong \mathbb{Z}$ is the complex Bott generator).

## Expansion

A proof requires establishing the following staged prerequisites before decomposing into leaf theorem pages:

1. **Relative topological $K$-theory and difference bundles:** Construction of $KO(X, Y)$ and $K(X, Y)$ via triples $(E^0, E^1; \sigma)$ of vector bundles over a compact pair $(X, Y)$ with an isomorphism $\sigma : E^0|_Y \xrightarrow{\sim} E^1|_Y$, together with the external smash product $KO(D^j, S^{j-1}) \otimes KO(D^k, S^{k-1}) \to KO(D^{j+k}, S^{j+k-1})$.
2. **Well-definedness and multiplicativity of $\varphi$:** Verification that modules extending to $C\ell(0, k+1)$ yield null-homotopic clutching maps on $S^{k-1}$ (hence $0$ in $KO(D^k, S^{k-1})$) and that $\varphi$ converts graded tensor products of Clifford modules into smash products of difference bundles.
3. **Real Bott periodicity and computation in low degrees:** Real Bott periodicity $\widetilde{KO}(S^{k+8}) \cong \widetilde{KO}(S^k)$ (matching the complex Bott periodicity theorem already in the graph) together with direct identification of $\varphi_k$ for $0 \le k \le 8$ using the Hopf bundles over $S^1, S^2, S^4, S^8$ and the $J$-homomorphism.

## Depends on

- [Grothendieck ring of graded Clifford modules and its mod-8 table](graded-clifford-module-grothendieck-group.md)
- [Complex Bott periodicity](../../../../Topology/algebraic-topology/stable-homotopy-theory/bott-periodicity.md)

## Proof depends on

- [Grothendieck ring of graded Clifford modules and its mod-8 table](graded-clifford-module-grothendieck-group.md)
- [Complex Bott periodicity](../../../../Topology/algebraic-topology/stable-homotopy-theory/bott-periodicity.md)

## Sources

- M. F. Atiyah, R. Bott, and A. Shapiro, [*Clifford modules*](https://doi.org/10.1016/0040-9383(64)90003-5), Topology 3, Suppl. 1 (1964), 3–38, Part III.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- M. Karoubi, [*K-Theory: An Introduction*](https://doi.org/10.1007/978-3-540-79890-3), Classics in Mathematics, Springer, 2008 (orig. Grundlehren 226, 1978), Ch. III.
