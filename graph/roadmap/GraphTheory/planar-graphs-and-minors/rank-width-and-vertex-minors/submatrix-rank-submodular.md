# Submodularity of the ranks of submatrices

Let $M$ be a matrix over a field $F$ whose rows are indexed by a finite set $R$ and whose columns
are indexed by a finite set $C$. For $X \subseteq R$ and $Y \subseteq C$, let $M[X, Y]$ be the
submatrix of $M$ with rows $X$ and columns $Y$, and let $\operatorname{rk}$ be the rank over $F$ (a
submatrix with no rows or no columns has rank $0$). Then for all $X_1, X_2 \subseteq R$ and
$Y_1, Y_2 \subseteq C$,

$$\operatorname{rk} M[X_1, Y_1] + \operatorname{rk} M[X_2, Y_2] \ge \operatorname{rk} M[X_1 \cup X_2, Y_1 \cap Y_2] + \operatorname{rk} M[X_1 \cap X_2, Y_1 \cup Y_2].$$

## Sources

- S. Oum and P. Seymour, *Approximating clique-width and branch-width*, J. Combin. Theory Ser. B 96 (2006) 514–528; read in the authors' preprint of 20 October 2004 (https://sangil.dimag.kr/pdf/rwdfpt.pdf), whose numbering is cited here, Proposition 6.1, p. 9, which refers for its proof to K. Murota, *Matrices and matroids for systems analysis*, Proposition 2.1.9, and K. Truemper, *Matroid decomposition*, Lemma 2.3.11; not confirmed against the published text.
- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Proposition 4.1, p. 14, with the same references for its proof; not confirmed against the published text.
