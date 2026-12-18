# Relative cross products for two filtered fibrations

Let $p\colon X\to B$ and $q\colon Y\to C$ be Hurewicz fibrations over path-connected CW complexes, with nonempty fibres. Use integral cohomology. Filter by $X_i=p^{-1}(B^{(i)})$, $Y_j=q^{-1}(C^{(j)})$, with negative stages empty and $X_\infty=X$, $Y_\infty=Y$. Use the product CW structure on the bases and put

$$
Z_k=\bigcup_{i+j=k}X_i\times Y_j,\qquad Z_\infty=X\times Y.
$$

For integers $s,u,m,n\ge 0$ and $1\le r\le\infty$, with $r$ finite integral or $\infty$ and $a+\infty-1=\infty$, there are natural relative cross pairings

$$
\begin{aligned}
H^m(X_{s+r-1},X_{s-1})\otimes H^n(Y_{u+r-1},Y_{u-1})
&\longrightarrow H^{m+n}(Z_{s+u+r-1},Z_{s+u-1}),\\
x\otimes y&\longmapsto \mu_r(x,y).
\end{aligned}
$$

They commute with restrictions. For finite $r$, let $\eta$ restrict each input to its first stage above the lower subspace and let $\delta$ be the connecting map for adjoining one more stage at the top. Then

$$
\delta\mu_r(x,y)=\mu_1(\delta x,\eta y)+(-1)^m\mu_1(\eta x,\delta y).
$$

The induced pairing of cohomological Serre sequences adds bidegrees and converges to the cohomology cross product on $X\times Y$.

## Depends on

- [Hurewicz fibration](hurewicz-fibration.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md)
- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)

## Proof depends on

- [Cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Eilenberg–Zilber theorem](../homology-cohomology/eilenberg-zilber-theorem.md)

## Expansion

Separate the relative cross product, the excision isomorphism for the union in Fig. 6.1 and the restriction to the product filtration. For the connecting map isolate the two components with indices $(s+r,u)$ and $(s,u+r)$ and the vanishing of the other components.

## Sources

- John Rognes, [*Spectral Sequences*](https://www.mn.uio.no/math/personer/vit/rognes/kurs/mat9580v21/spseq.pdf), MAT9580, University of Oslo, Spring 2021, Definition 6.2.1, Remark 6.2.2 and Theorem 6.2.3, pp. 117–119; Proposition 6.2.7, pp. 120–121; Definition 6.4.2 and Proposition 6.4.3, pp. 128–133; Lemma 6.4.6, pp. 134–135.
