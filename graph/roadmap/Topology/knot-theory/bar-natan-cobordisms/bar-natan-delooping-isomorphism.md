# Bar-Natan delooping isomorphism in the dotted-cobordism category

In $\operatorname{Mat}(\mathcal{C}\mathrm{ob}^3_{\bullet/l}(B))$, removing a closed loop $O$ from any smoothing object produces a degree-preserving isomorphism $O \sqcup \mathcal{O} \cong \mathcal{O}\{+1\} \oplus \mathcal{O}\{-1\}$ realized explicitly by dotted and undotted cups and caps.

**Lemma (Bar-Natan 2007, Lemma 4.1).** Let $\mathcal{O}$ be an object of $\mathcal{C}\mathrm{ob}^3_{\bullet/l}(B)$ and let $O \sqcup \mathcal{O}$ denote the object obtained by adding a disjoint closed circle $O$ in $\operatorname{int}(D^2)$. Define degree-$0$ morphisms in $\operatorname{Mat}(\mathcal{C}\mathrm{ob}^3_{\bullet/l}(B))$:

$$
\phi = \begin{pmatrix} \mathrm{cap}_\bullet \\ \mathrm{cap} \end{pmatrix} : O \sqcup \mathcal{O} \longrightarrow \mathcal{O}\{+1\} \oplus \mathcal{O}\{-1\}, \qquad \psi = \begin{pmatrix} \mathrm{cup} & \mathrm{cup}_\bullet \end{pmatrix} : \mathcal{O}\{+1\} \oplus \mathcal{O}\{-1\} \longrightarrow O \sqcup \mathcal{O},
$$

acting as the identity cylinder on $\mathcal{O}$ and as an undotted/dotted cap or cup on $O$. Then $\phi$ and $\psi$ are mutually inverse degree-$0$ isomorphisms:

1. $\phi \circ \psi = \begin{pmatrix} S^2_\bullet & S^2_{\bullet\bullet} \\ S^2 & S^2_\bullet \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ by the sphere ($S$) and $\bullet^2 = 0$ relations;
2. $\psi \circ \phi = (\mathrm{cup} \circ \mathrm{cap}_\bullet) + (\mathrm{cup}_\bullet \circ \mathrm{cap}) = \mathrm{id}_{O \sqcup \mathcal{O}}$ by the dotted neck-cutting relation ($NC$).

Iterating delooping reduces any crossingless diagram with $k$ closed circles to a direct sum of $2^k$ shifted copies of the circle-free diagram, matching $(q + q^{-1})^k$.

## Depends on

- [Bar-Natan local relations: sphere, dot, neck-cutting, torus, and 4Tu](bar-natan-local-relations-and-neck-cutting.md)

## Proof depends on

- [Bar-Natan local relations: sphere, dot, neck-cutting, torus, and 4Tu](bar-natan-local-relations-and-neck-cutting.md)

## Sources

- D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007), no. 3, 243-255, Lemma 4.1, [doi:10.1142/S0218216507005294](https://doi.org/10.1142/S0218216507005294).
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005), 1443-1499, Section 11.2, [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).
