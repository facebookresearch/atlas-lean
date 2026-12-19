# Conservativity of the Borel constant term on the degree-one local Hecke stack

**Theorem (Fargues–Scholze, Proposition VI.4.2, split degree-one case).** Let $E$ be a non-archimedean local field of residue characteristic $p$, and let $G$ be a split connected reductive group over its ring of integers $\mathcal O_E$. Choose a split maximal torus $T$ in a Borel subgroup $B$ of $G$. Let $S\to D$ be a small v-sheaf over the integral degree-one divisor v-sheaf $D=\mathrm{Div}_{\mathcal Y}^1=\mathrm{Spd}(\mathcal O_E)$, which parametrizes untilts over $\mathcal O_E$ on the integral relative period space $\mathcal Y$. Let $\Lambda$ be a coefficient ring killed by a positive integer prime to $p$.

Let $\mathbb F_q$ be the residue field of $E$. For an affinoid perfectoid space $U=\mathrm{Spa}(R,R^+)$ over $\mathbb F_q$ with untilt $U^\sharp=\mathrm{Spa}(R^\sharp,R^{\sharp+})$ over $\mathcal O_E$, choose a generator $\xi\in W_{\mathcal O_E}(R^+)$ of the kernel of the untilt map $\theta\colon W_{\mathcal O_E}(R^+)\to R^{\sharp+}$ from the ramified Witt vectors. Choose a pseudouniformizer $\varpi\in R^+$ of $R$ and write $[\varpi]$ for its Teichmüller lift. Define $B_U^+$ as the $\xi$-adic completion of $W_{\mathcal O_E}(R^+)[1/[\varpi]]$, and set $B_U=B_U^+[1/\xi]$.

For $H=B,T,G$, write $\mathrm{Gr}_{H,D}$ for the relative affine Grassmannian, the v-sheafification of $U\mapsto H(B_U)/H(B_U^+)$. Write $\mathrm{Gr}_{G,S}=\mathrm{Gr}_{G,D}\times_D S$ and let $L^+_S G$ be the pullback to $S$ of the positive loop group over $D$, given by $U\mapsto G(B_U^+)$. The local Hecke stack $\mathrm{Hck}_{G,S}=[L^+_S G\backslash\mathrm{Gr}_{G,S}]$ is the quotient for the left multiplication action. Write $q\colon\mathrm{Gr}_{G,S}\to\mathrm{Hck}_{G,S}$ for the quotient map. For a small v-stack $X$, write $D_{\mathrm{\acute{e}t}}(X,\Lambda)$ for the derived category of étale $\Lambda$-sheaves on $X$. Let $A\in D_{\mathrm{\acute{e}t}}(\mathrm{Hck}_{G,S},\Lambda)$ have support quasicompact over $S$.

Write $X_*(T)=\operatorname{Hom}(\mathbb G_m,T)$ for the cocharacter lattice. Use the isomorphism $X_*(T)\times D\xrightarrow{\sim}\mathrm{Gr}_{T,D}$ that sends a cocharacter $\nu$ over $U\to D$ to the coset $\nu(\xi)T(B_U^+)$. For $\nu\in X_*(T)$, let $S_\nu\hookrightarrow\mathrm{Gr}_{G,D}$ be the semi-infinite stratum obtained from the inverse image of $\{\nu\}\times D$ under $\mathrm{Gr}_{B,D}\to\mathrm{Gr}_{T,D}$ using this identification. Let $S_{\nu,S}=S_\nu\times_D S$ and let $p_\nu\colon S_{\nu,S}\to S$ be its structure map. The notation $(q^*A)|_{S_{\nu,S}}$ means restriction along the base-changed stratum inclusion $S_{\nu,S}\hookrightarrow\mathrm{Gr}_{G,S}$.

The Borel constant term, formed by hyperbolic localization, is $\mathrm{CT}_B(q^*A)\in D_{\mathrm{\acute{e}t}}(X_*(T)\times S,\Lambda)$. Its component on $\{\nu\}\times S\cong S$ is the compactly supported pushforward

$$
R(p_\nu)_!\bigl((q^*A)|_{S_{\nu,S}}\bigr)\in D_{\mathrm{\acute{e}t}}(S,\Lambda).
$$

If $\mathrm{CT}_B(q^*A)=0$, then $A=0$.

## Depends on

- [Semi-infinite strata of the relative degree-one affine Grassmannian](relative-degree-one-affine-grassmannian-semi-infinite-strata.md), for the strata on which the constant term is computed

## Sources

- L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.1 (relative Grassmannian and loop-space notation), Lemma VI.3.2 and its proof (p. 201, completed period rings and relative-position convention), Example VI.3.6 (p. 203, torus Grassmannian and component formula), §VI.4 (pp. 204–205, local Hecke quotient), and Proposition VI.4.2 and its proof (pp. 205–206) ([author PDF](https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf)).
