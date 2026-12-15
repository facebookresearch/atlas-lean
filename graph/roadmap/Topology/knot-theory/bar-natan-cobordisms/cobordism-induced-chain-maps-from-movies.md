# Movie-induced cobordism chain maps on the formal bracket and Khovanov homology

Every movie $M$ representing a smooth link cobordism $\Sigma : L_0 \to L_1$ induces a chain map $\Phi_M : \llbracket D_0 \rrbracket \to \llbracket D_1 \rrbracket$ of bidegree $(0, \chi(\Sigma))$ by composing elementary Morse cobordisms and Reidemeister homotopy equivalences.

Let $M = (D_0, D_1, \dots, D_m)$ be a movie for a smooth oriented link cobordism $\Sigma : L_0 \to L_1$. To each elementary step $D_{k-1} \to D_k$, assign a chain map $\phi_k : \llbracket D_{k-1} \rrbracket \to \llbracket D_k \rrbracket$ in $\operatorname{Kom}(\operatorname{Mat}(\mathcal{C}\mathrm{ob}^3_{\bullet/l}(\emptyset)))$:

- **Planar isotopy:** the canonical tautological isomorphism of cubes (bidegree $(0, 0)$);
- **Reidemeister move (R1, R2, R3):** the local chain-homotopy equivalence from Bar-Natan tangle invariance extended by the identity outside the move disk (bidegree $(0, 0)$);
- **Birth (cup):** disjoint cup cobordism on every smoothing state (bidegree $(0, +1)$);
- **Death (cap):** disjoint cap cobordism on every smoothing state (bidegree $(0, +1)$);
- **Saddle:** local saddle cobordism on every smoothing state (bidegree $(0, -1)$).

The composite $\Phi_M = \phi_m \circ \cdots \circ \phi_1 : \llbracket D_0 \rrbracket \to \llbracket D_1 \rrbracket$ is a chain map of homological degree $0$ and quantum degree

$$
\deg_q(\Phi_M) = (\#\text{births}) + (\#\text{deaths}) - (\#\text{saddles}) = \chi(\Sigma).
$$

Applying the Khovanov TQFT functor $\mathcal{F}_A$ and passing to cohomology induces a homomorphism $\Phi_M^* : \operatorname{Kh}^{i,j}(D_0; R) \to \operatorname{Kh}^{i, j + \chi(\Sigma)}(D_1; R)$.

## Depends on

- [Smooth link cobordisms and elementary Morse pieces](smooth-link-cobordism.md)
- [Planar-algebra locality and Reidemeister homotopy invariance of the formal bracket](bar-natan-canopolis-and-tangle-invariance.md)
- [Ambient-isotopy invariance of Khovanov homology](../khovanov-homology/khovanov-homology-link-invariance.md)

## Proof depends on

- [Planar-algebra locality and Reidemeister homotopy invariance of the formal bracket](bar-natan-canopolis-and-tangle-invariance.md)

## Sources

- M. Jacobsson, *An invariant of link cobordisms from Khovanov homology*, Algebr. Geom. Topol. 4 (2004), 1211-1251, Section 2, [doi:10.2140/agt.2004.4.1211](https://doi.org/10.2140/agt.2004.4.1211).
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005), 1443-1499, Section 8, [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).
