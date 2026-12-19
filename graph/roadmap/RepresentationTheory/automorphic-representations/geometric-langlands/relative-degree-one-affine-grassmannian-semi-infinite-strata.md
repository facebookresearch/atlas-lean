# Semi-infinite strata of the relative degree-one affine Grassmannian

**Lemma (Fargues–Scholze, Proposition VI.3.1 and Example VI.3.4, degree-one case).** Let $E$ be a non-archimedean local field with ring of integers $\mathcal O_E$. Let $G$ be a split connected reductive group over $\mathcal O_E$, and choose a split maximal torus $T$ in a Borel subgroup $B$ of $G$. The degree-one divisor v-sheaf on the integral relative period space $\mathcal Y$ is $D=\mathrm{Div}_{\mathcal Y}^1=\mathrm{Spd}(\mathcal O_E)$: it parametrizes untilts over $\mathcal O_E$.

Let $\mathbb F_q$ be the residue field of $E$. For an affinoid perfectoid space $U=\mathrm{Spa}(R,R^+)$ over $\mathbb F_q$ with untilt $U^\sharp=\mathrm{Spa}(R^\sharp,R^{\sharp+})$ over $\mathcal O_E$, choose a generator $\xi\in W_{\mathcal O_E}(R^+)$ of the kernel of the untilt map $\theta\colon W_{\mathcal O_E}(R^+)\to R^{\sharp+}$ from the ramified Witt vectors. Choose a pseudouniformizer $\varpi\in R^+$ of $R$ and write $[\varpi]$ for its Teichmüller lift. Define $B_U^+$ as the $\xi$-adic completion of $W_{\mathcal O_E}(R^+)[1/[\varpi]]$, and set $B_U=B_U^+[1/\xi]$. For $H=B,T,G$, the relative affine Grassmannian $\mathrm{Gr}_{H,D}$ is the v-sheafification of the presheaf of left cosets $U\mapsto H(B_U)/H(B_U^+)$, formed using the right multiplication action of $H(B_U^+)$.

Let $X_*(T)=\operatorname{Hom}(\mathbb G_m,T)$ be the cocharacter lattice. In degree one the isomorphism $X_*(T)\times D\xrightarrow{\sim}\mathrm{Gr}_{T,D}$ sends a cocharacter $\nu$ over $U\to D$ to the coset $\nu(\xi)T(B_U^+)$. For $\nu\in X_*(T)$, let $S_\nu$ be the inverse image of $\{\nu\}\times D$ under the map $\mathrm{Gr}_{B,D}\to\mathrm{Gr}_{T,D}$ induced by the quotient $B\to T$. Then the map $S_\nu\to\mathrm{Gr}_{G,D}$ induced by $B\subset G$ is a locally closed immersion. Every geometric point of $\mathrm{Gr}_{G,D}$ belongs to exactly one of these semi-infinite strata.

## Depends on

- [Fargues–Fontaine curve and classification of G-bundles by B(G)](fargues-fontaine-curve-and-bun-g-classification.md), for the relative curve setting

## Sources

- L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.1 (relative Grassmannian notation), Proposition VI.3.1 and its proof (p. 200), Lemma VI.3.2 and its proof (p. 201, completed period rings and relative-position convention), Example VI.3.4 (p. 202), and Example VI.3.6 (p. 203, torus Grassmannian) ([author PDF](https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf)).
