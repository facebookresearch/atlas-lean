# The Lee map of a movie

Fix a movie $M$ of a smooth oriented link cobordism in $\mathbb R^3\times[0,1]$, from a diagram $D_0$ to a diagram $D_m$. Write $H_{\mathrm{Lee}}(D)$ for total Lee homology over $\mathbb Q$, with the empty diagram assigned $\mathbb Q$. Use the algebra $\mathbb Q[X]/(X^2-1)$, the specialization $(h,t)=(0,1)$.

Choose representatives for the elementary maps of the formal bracket and evaluate them with this Frobenius algebra. Write $f_j$ for the map on homology of the step $D_{j-1}\to D_j$. A planar isotopy identifies the resolutions, and a Reidemeister step uses the corresponding Lee isomorphism or its inverse. For a Morse step the map on each resolution acts on the affected factors as follows:

- a birth inserts the unit;
- a death applies the counit;
- a saddle uses multiplication when two resolution circles merge and comultiplication when one splits.

The **Lee map of the movie** is the composite

$$
\Phi_M=f_m\circ\cdots\circ f_1:H_{\mathrm{Lee}}(D_0)\longrightarrow H_{\mathrm{Lee}}(D_m),
$$

with the empty composite interpreted as the identity.

## Depends on

- [Smooth link cobordisms and elementary Morse pieces](../bar-natan-cobordisms/smooth-link-cobordism.md)
- [Movie representations and the Carter-Saito movie-move theorem](../bar-natan-cobordisms/movie-representation-and-carter-saito-movie-moves.md)
- [Movie-induced cobordism chain maps on the formal bracket and Khovanov homology](../bar-natan-cobordisms/cobordism-induced-chain-maps-from-movies.md)
- [Khovanov's universal rank-two Frobenius extension](../bar-natan-cobordisms/universal-frobenius-extension-and-bar-natan-deformation.md)
- [Lee's filtered Frobenius algebra deformation](lee-filtered-frobenius-algebra.md)
- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)

## Proof depends on

None.

## Sources

- J. Rasmussen, [*Khovanov homology and the slice genus*](https://doi.org/10.1007/s00222-010-0275-6), Invent. Math. 182 (2010), 419–447, [author version](https://arxiv.org/pdf/math/0402131v1#page=9), §§4.1–4.2, pp. 9–10, elementary maps and composition.
- T. Sano, [*Fixing the functoriality of Khovanov homology: A simple approach*](https://doi.org/10.1142/S0218216521500747), J. Knot Theory Ramifications 30 (2021), 2150074, [author version](https://arxiv.org/pdf/2008.02131v4#page=3), Definitions 2.4–2.5 and Remark 2.6, p. 3, and Definition 2.14, p. 5, specialization and evaluation of the formal bracket.
- C. Manolescu, M. Marengon, S. Sarkar and M. Willis, [*A generalization of Rasmussen’s invariant, with applications to surfaces in some four-manifolds*](https://doi.org/10.1215/00127094-2022-0039), Duke Math. J. 172 (2023), 231–311, [author version](https://arxiv.org/pdf/1910.08195v2#page=9), §2.1, p. 9, value on the empty diagram and specialization at $t=1$.
