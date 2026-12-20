# Yetter's 4D higher-gauge state-sum TQFT

For a finite crossed module $\mathcal{G} = (H \xrightarrow{t} G, \triangleright)$, Yetter's higher-gauge state sum counts discrete flat $\mathcal{G}$-configurations weighted by $|G|^{-|V|} |H|^{|V| - |E|}$, yielding a triangulation-independent homotopy invariant of closed manifolds.

Let $\mathcal{G} = (G, H, t, \triangleright)$ be a finite [crossed module](crossed-modules-and-strict-2-groups.md) ($|G| \ge 1$, $|H| \ge 1$) and let $(M, \mathcal{T})$ be a closed combinatorial $4$-manifold (more generally any closed combinatorial $n$-manifold, $n \ge 3$) equipped with a branching structure. Let $\mathrm{Flat}(\mathcal{T}, \mathcal{G})$ be the finite set of [discrete flat $\mathcal{G}$-configurations](higher-gauge-2-bundles-and-fake-flatness.md) (satisfying fake flatness on every $2$-simplex and $2$-flatness on every $3$-simplex).

**Yetter's higher-gauge state sum** is defined by

$$
Z_{\mathrm{Y}}^{\mathcal{G}}(M, \mathcal{T}) = \frac{|H|^{|V(\mathcal{T})| - |E(\mathcal{T})|}}{|G|^{|V(\mathcal{T})|}} \, \bigl|\mathrm{Flat}(\mathcal{T}, \mathcal{G})\bigr|,
$$

where $|G|^{|V(\mathcal{T})|} \ge 1$ and $|H|^{|E(\mathcal{T})|} \ge 1$ are strictly positive. By Yetter (1993) and Martins–Porter (2007, Theorems 2.13 and 2.25), $Z_{\mathrm{Y}}^{\mathcal{G}}(M, \mathcal{T})$ is invariant under [Pachner moves](pachner-moves-and-pl-triangulation-equivalence.md) and defines a homotopy invariant of closed manifolds, extending untwisted [Dijkgraaf–Witten theory](dijkgraaf-witten-state-sum-tqft.md) (recovered when $H = \{1\}$) and equal to the homotopy cardinality of the mapping space $\operatorname{Map}(M, B\mathcal{G})$.

## Depends on

- [Crossed modules and equivalence with strict 2-groups](crossed-modules-and-strict-2-groups.md)
- [Discrete 2-group higher gauge configurations and fake flatness](higher-gauge-2-bundles-and-fake-flatness.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)
- [Three-dimensional Dijkgraaf–Witten state-sum model](dijkgraaf-witten-state-sum-tqft.md)

## Proof depends on

- [Crossed modules and equivalence with strict 2-groups](crossed-modules-and-strict-2-groups.md)
- [Discrete 2-group higher gauge configurations and fake flatness](higher-gauge-2-bundles-and-fake-flatness.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)
- [Three-dimensional Dijkgraaf–Witten state-sum model](dijkgraaf-witten-state-sum-tqft.md)

## Sources

- [D. N. Yetter, *TQFT's from homotopy 2-types*, J. Knot Theory Ramifications 2 (1993), 113–123, Section 2](https://doi.org/10.1142/s0218216593000076)
- [T. Porter, *Topological quantum field theories from homotopy n-types*, J. London Math. Soc. 58 (1998), 723–732, Section 3](https://doi.org/10.1112/s0024610798006838)
- [J. F. Martins, T. Porter, *On Yetter's invariant and an extension of the Dijkgraaf–Witten invariant to categorical groups*, Theory Appl. Categ. 18 (2007), 118–150, Theorems 2.13 and 2.25](https://doi.org/10.70930/tac/lrpb1xih)
