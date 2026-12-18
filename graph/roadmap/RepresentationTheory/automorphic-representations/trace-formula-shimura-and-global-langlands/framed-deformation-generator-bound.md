# Relative generators for a framed global deformation ring

Let $p>2$ be prime, let $F$ be a totally real number field, and let $S$ be a finite set of places of $F$ containing the infinite places and all places above $p$. Let $G_{F,S}$ be the Galois group of the maximal extension of $F$ unramified outside $S$. Choose a set $T$ of finite places in $S$ containing all places above $p$. For $v\in T$, choose a place above $v$ to obtain the restriction map on representations induced by $G_{F_v}\to G_{F,S}$, where $G_{F_v}$ is the absolute Galois group of the completion $F_v$.

Let $\mathcal O$ be the ring of integers of a finite extension of $\mathbb Q_p$ with residue field $k$. Let $V$ be a two-dimensional $k$-vector space with a chosen basis and a continuous action of $G_{F,S}$ whose determinant is the reduction of the $p$-adic cyclotomic character $\chi$. Use local Artinian $\mathcal O$-algebras $A$ with residue field identified with $k$ as coefficient rings. A deformation is a finite free $A$-module with continuous action, determinant given by the image of $\chi$ in $A^\times$, and an identification of its reduction with $V$ (or with $V$ restricted to $G_{F_v}$ for a local deformation). A frame is an ordered $A$-basis lifting the chosen basis of $V$.

Let $R_v^\square$ and $R_{F,S,T}^\square$ be the complete local Noetherian $\mathcal O$-algebras with residue field identified with $k$ that pro-represent, on these Artinian coefficient rings, the functors of local deformations at $v$ with one frame and global deformations with one frame for each $v\in T$, respectively. Both functors take isomorphism classes under isomorphisms preserving the residual identification and all frames. Write $R_{\mathrm{loc}}^\square$ for the completed tensor product over $\mathcal O$ of the $R_v^\square$ for $v\in T$, completed at the sum of their maximal ideals. The local restrictions with their chosen frames give the map $R_{\mathrm{loc}}^\square\to R_{F,S,T}^\square$.

Write $\operatorname{ad}V=\operatorname{End}_k(V)$ with the conjugation action, and let $\operatorname{ad}^0V$ be its trace-zero subspace. Let $H^i$ denote continuous Galois cohomology with discrete coefficients, so $H^0$ denotes invariants. Then $R_{F,S,T}^\square$ is a quotient of $R_{\mathrm{loc}}^\square[[x_1,\ldots,x_g]]$ as an $R_{\mathrm{loc}}^\square$-algebra, where

$$
g=\dim_k\ker\!\left(H^1(G_{F,S},\operatorname{ad}^0V)\longrightarrow\prod_{v\in T}H^1(G_{F_v},\operatorname{ad}^0V)\right)+\sum_{v\in T}\dim_k H^0(G_{F_v},\operatorname{ad}V)-\dim_k H^0(G_{F,S},\operatorname{ad}V).
$$

The arrow in this formula is the product of restriction maps. If $g=0$, the power series ring means $R_{\mathrm{loc}}^\square$ itself.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Kisin, "Moduli of finite flat group schemes, and modularity", Ann. of Math. (2) 170 (2009), 1085–1180, doi:10.4007/annals.2009.170.1085, §3.2.1 and Lemma 3.2.2, pp. 1153–1154.
