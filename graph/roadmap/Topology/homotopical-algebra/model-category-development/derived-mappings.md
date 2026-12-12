# Derived mapping objects and stable invariants

Use functorial replacements and frames to compute the derived mapping space of two model-category objects. The homotopy category is enriched in the homotopy category of simplicial sets. A compatible closed monoidal model of spectra also gives a derived function spectrum. For an ordinary stable model category, use all integer powers of the ordinary suspension to define the represented groups.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)

## Expansion

- **3.1** Construct derived mapping spaces with replacement invariance, both-variable functoriality, and the composition and units of the homotopy-category enrichment. Construct function spectra in the compatible spectral models below.

- **3.2** In an ordinary stable model category, construct all integer suspension shifts and the represented homotopy groups.

- **3.3** Compare derived mapping components with homotopy-category morphisms and represented groups with the stated Omega-spectrum level calculations.

- **3.4** Detect weak equivalences with all integer shifts of the specified homotopy generators, including the free images of Hovey's generating-cofibration endpoints.

- **3.5** For symmetric sphere spectra, retain the arbitrary-endpoint implication from naive homotopy-group isomorphisms and the converse for two semistable endpoints.

## Source-specific criteria

### Derived mapping spaces and function spectra

Let \(q:Q\to\mathrm{id}\) and \(r:\mathrm{id}\to R\) be functorial cofibrant and fibrant replacements of a model category \(C\). Its right and left frames compute the same homotopy function complex in \(\operatorname{Ho}(\mathrm{sSet})\), naturally in both variables. Use \(Q\) in the source and \(R\) in the target. The resulting derived mapping-space bifunctor is independent up to natural isomorphism of the replacement and frame choices. Composition and units are those of the \(\operatorname{Ho}(\mathrm{sSet})\)-enrichment of \(\operatorname{Ho}(C)\), and components recover \(\operatorname{Ho}(C)(X,Y)\). In a simplicial model category the simplicial mapping object on \((QX,RY)\) computes that complex. The corresponding topological enrichment computes it by singularization.

For symmetric spectra of pointed simplicial sets in the ordinary stable model, write \(F^{\mathbf R}(X,Y)=\operatorname{Hom}_S(QX,RY)\) for the derived function spectrum. Its maps act contravariantly through \(Q\) and covariantly through \(R\). The derived smash–function adjunction sends the identity of \(X\) to the unit map \(S\to F^{\mathbf R}(X,X)\). The composition \(F^{\mathbf R}(Y,Z)\wedge^{\mathbf L}F^{\mathbf R}(X,Y)\to F^{\mathbf R}(X,Z)\) is adjoint to the composite of the two evaluation maps. The positive and negative powers of the ordinary suspension \(\Sigma\) give

\[
[\Sigma^k X,Y]\cong[\Sigma^k S,\operatorname{Hom}_S(QX,RY)]\qquad(k\in\mathbb Z).
\]

Here \(S\) is the sphere spectrum and \(F_0\) is the free spectrum in level zero. The natural identification \(X\wedge F_0S^1\cong X\wedge S^1\) identifies the action of the shifted unit with ordinary suspension. Iterating this action and its inverse gives \(\Sigma^k S\wedge^{\mathbf L}X\cong\Sigma^k X\) for every integer \(k\). The derived adjunction gives the natural comparison of abelian groups.

### Detection by shifted homotopy generators

Let \(C\) be a pointed model category in which derived suspension and loop are inverse equivalences. In \(\operatorname{Ho}(C)\) write \([A,Z]\) for the group of morphisms and \(\Sigma^k\) for the \(k\)-th power of suspension, with negative powers given by the inverse equivalence. Fix a set \(\mathcal G\) of cofibrant objects such that \(Z\simeq0\) whenever \([\Sigma^k A,Z]=0\) for every \(A\in\mathcal G\) and \(k\in\mathbb Z\). A set of compact generators in the sense of Schwede–Shipley supplies such a set after cofibrant replacement. For ordinary sphere spectra one may take the sphere spectrum.

A map \(f:X\to Y\) in \(C\) is a weak equivalence exactly when every full postcomposition homomorphism

\[
[\Sigma^k A,X]\xrightarrow{[\Sigma^k A,f]}[\Sigma^k A,Y]
\qquad(A\in\mathcal G,\ k\in\mathbb Z)
\]

is an isomorphism. Apply all the displayed functors to a triangle of \(f\). Exactness in consecutive integer degrees makes every group of the cofiber zero, so the stated generator condition makes the cofiber zero. The other implication follows by functoriality.

In Hovey's stable sequential and symmetric spectrum models, let \(I\) be the generating cofibrations of the pointed, left proper cellular base and \(F_n\dashv\operatorname{Ev}_n\) the free–evaluation adjunctions. For the sequential model the coordinate is a left Quillen endofunctor. For the symmetric model the base is a model category over a left proper cellular symmetric monoidal model category and the coordinate is cofibrant in the latter. When the spectrum model is ordinary stable, take \(\mathcal G\) to consist of \(F_nQA\) for every \(n\ge0\) and every domain or codomain \(A\) of a map of \(I\).

To check the generator condition, let \(R_s Z\) be a stable fibrant replacement. The groups \([\Sigma^j F_nQA,Z]\) for \(j\ge0\) compute the homotopy groups of the derived mapping space from \(F_nQA\) to \(Z\), with the zero morphism as basepoint. Vanishing in degree zero gives a single component. Vanishing in the remaining degrees then gives a contractible mapping space. The derived free–evaluation adjunction identifies it with the mapping space from \(QA\) to \((R_s Z)_n\). The mapping-space criterion of Hovey's Proposition 3.2, applied to \((R_s Z)_n\to0\), makes every level weakly trivial. Thus \(Z\simeq0\) and the all-integer detection theorem applies to the free images.

### Naive and represented groups of symmetric sphere spectra

For a symmetric sphere spectrum \(X\) of pointed simplicial sets or pointed spaces, define the naive group of degree \(k\in\mathbb Z\) by

\[
\pi_k^{\mathrm{naive}}(X)=\mathop{\mathrm{colim}}_{n, k+n\ge2}\pi_{k+n}(X_n).
\]

The maps are suspension followed by the map of the original bonding arrow \(S^1\wedge X_n\to X_{n+1}\), or \(X_n\wedge S^1\to X_{n+1}\) for the right-module convention. The indicated cofinal tail consists of abelian groups. A spectrum map acts by the maps on all original levels. On an \(\Omega\)-spectrum the transition maps on this tail are isomorphisms, so any such level computes the group.

For a functorial stable fibrant replacement \(X\to R_sX\), the natural comparison with \([\Sigma^k S,X]\) applies the replacement unit to the naive groups and then uses the \(\Omega\)-spectrum calculation on \(R_sX\). For \(n+k\ge2\), the free spectrum \(F_nS^{n+k}\) represents the level group. Its stable class is \(\Sigma^k S\), by the free structure maps \(F_{i+1}(A\wedge S^1)\to F_i A\) and invertibility of ordinary suspension. The comparison is an isomorphism in all degrees exactly when \(X\) is semistable. For topological symmetric spectra, Schwede identifies this condition with triviality of the action of the monoid of injective self-maps of the positive integers on all the naive groups. This action is functorial in the original spectrum maps, including the replacement unit.

A map inducing isomorphisms on the naive groups in every integer degree is a stable equivalence for arbitrary endpoints. If both endpoints are semistable, a stable equivalence also induces isomorphisms on all those naive groups.

### Almost finite generation and telescope detection

Let \(C\) be an almost finitely generated model category in which sequential colimits preserve finite products. Let \(G\dashv U\) be an endofunctor Quillen adjunction with \(U\) preserving sequential colimits. On sequential \(G\)-spectra, write \((RX)_n=U X_{n+1}\). Use the adjoint structure maps as \(\iota_X:X\to RX\) and write \(R^\infty X\) for the colimit of the tower with arrows \(R^m\iota_X\). If \(L'\) is a projective fibrant replacement, then \(X\to R^\infty L'X\) is a stable equivalence into a \(U\)-spectrum, and \(f\) is a stable equivalence exactly when \(R^\infty L'f\) is a level equivalence.

If \(C\) is also pointed, left proper and cellular, \(A\) is cofibrant and finitely presented, \(A\) has a finitely presented cylinder object, and \(Y\) is level fibrant, then

\[
[F_k A,Y]_{\mathrm{st}}\cong\mathop{\mathrm{colim}}_m [A,U^mY_{k+m}]_{\operatorname{Ho}(C)}.
\]

The transition maps use the adjoint structure maps of \(Y\) and the iterates of \(U\). Here finitely presented means that the represented functor preserves sequential colimits.

### Related source criteria

- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [Quillen presentation comparisons and coherence](presentation-comparisons.md#source-specific-criteria).
- See [Closed symmetric monoidal stable structure](stable-monoidal-structure.md#source-specific-criteria).
- See [Stable models for general T-spectra](stable-spectrum-models.md#source-specific-criteria).

## References

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, AMS, 1999, Chapter 5 on framings, Theorem 5.7.3, Definition 6.1.1 and Lemma 6.1.2, pp. 145–148, and §§7.1–7.2 on stable model categories. [AMS edition](https://doi.org/10.1090/surv/063)
- Mark Hovey, *Spectra and symmetric spectra in general model categories*, *Journal of Pure and Applied Algebra* 165 (2001), 63–127, [published article](https://doi.org/10.1016/S0022-4049(00)00172-9); [author manuscript, arXiv:math/0004051v3, 9 June 2000](https://arxiv.org/pdf/math/0004051v3). **The following are arXiv v3 numbers:** §2; Definitions 1.2, 4.1–4.2 and 6.3; Propositions 3.2 and 4.4; Theorems 3.4, 4.7–4.9 and 7.8; Corollary 4.10. Proposition 3.2 (pp. 12–13) is the generating-endpoint mapping-space test; Definition 6.3 (p. 30) is the symmetric free/evaluation construction; Theorem 7.8 (p. 32) is the symmetric Ω-spectrum criterion; Definitions 4.1–4.2 and Theorems 4.7–4.9/Corollary 4.10 (pp. 16–20) give the almost-finite-generation and sequential telescope criteria. In the published article, the corresponding symmetric fibrancy theorem is Theorem 8.8. The other displayed locators are explicitly those of arXiv v3.
- Stefan Schwede and Brooke Shipley, *Stable model categories are categories of modules*, Topology 42 (2003), 103–153, §2.1, Definition 2.1.2, Lemma 2.2.1, Remark 2.2(ii) and Example 2.3(i), pp. 107–109. [Published article](https://doi.org/10.1016/S0040-9383(02)00006-X) ([published PDF](https://www.math.uni-bonn.de/people/schwede/stablemodelcats.pdf))
- Mark Hovey, Brooke Shipley and Jeff Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000), 149–208, Definition 2.2.5 and the paragraph preceding Proposition 2.2.6, p. 163, Definition 2.2.9 and Theorem 2.2.10, pp. 164–165, Definition 3.1.9 and Theorems 3.1.11 and 3.1.14, pp. 169–172, Corollaries 5.3.8–5.3.9, p. 201, and Definition 5.6.1 and Propositions 5.6.2 and 5.6.5, pp. 204–206. [Published article](https://doi.org/10.1090/S0894-0347-99-00320-3) ([published PDF](https://www2.math.uic.edu/~bshipley/symmetric.pdf))
- Stefan Schwede, *On the homotopy groups of symmetric spectra*, Geom. Topol. 12 (2008), 1313–1344, (1.1) and Construction 1.2, pp. 1316–1317, §4 and Theorem 4.1, p. 1333, and the start of §5, pp. 1337–1338. [Published article](https://doi.org/10.2140/gt.2008.12.1313) ([published PDF](https://msp.org/gt/2008/12-3/gt-v12-n3-p02-s.pdf))
