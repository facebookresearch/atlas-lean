# Block determinants detecting the null cone of the left–right action

Let $K$ be an infinite field, $n\ge 2$ and $m\ge1$. Write $V=\operatorname{Mat}_n(K)^m$. The group $G=\mathrm{SL}_n(K)\times\mathrm{SL}_n(K)$ acts on $V$ by sending each entry $X_i$ of a tuple to $AX_iB^{-1}$ for $(A,B)\in G$. Let $R(n,m)=K[V]^G$ with its usual grading by total degree in the matrix entries. Its null cone $\mathcal N(n,m)$ is the common zero set in $V$ of the homogeneous invariants of positive degree.

For a positive integer $d$ and $T=(T_1,\ldots,T_m)\in\operatorname{Mat}_d(K)^m$, consider the block determinant

$$
f_T(X)=\det\!\left(\sum_{i=1}^{m} X_i\otimes T_i\right).
$$

Here the $(j,k)$ block of $X_i\otimes T_i$ is $(X_i)_{jk}T_i$; $f_T$ is a homogeneous invariant of degree $nd$ when nonzero. If $X\notin\mathcal N(n,m)$, then for **every** integer $d\ge n-1$ there exists such a tuple $T$ with $f_T(X)\ne0$. In particular, the block determinants at size $d=n-1$ cut out $\mathcal N(n,m)$ as a set. The witness may depend on both $X$ and $d$.

To state the resulting degree bounds, let $\delta(n,m)$ be the least positive integer $s$ such that every tuple outside the null cone has a nonzero witness $f_T(X)$ at some size $1\le d\le s$. Let $\gamma(n,m)$ be the least positive degree bound for which the homogeneous invariants of positive degree up to that bound have common zero set $\mathcal N(n,m)$. Then

$$
\delta(n,m)\le n-1,\qquad \gamma(n,m)\le n(n-1).
$$

These are upper bounds for detecting the zero set, not assertions that the displayed degrees are minimal or generate its defining ideal.

## Depends on


- [The square Kronecker blow-up](../../../../LinearAlgebra/matrix-algebra/matrix-spaces-wong-sequences-and-blow-ups/kronecker-blow-ups-and-amplification-of-subspace/kronecker-blowup.md) gives the matrix space spanned by the Kronecker products for the subspace spanned by the $X_i$ (Derksen–Makam, Definitions 2.1–2.2, p. 4).
- Derksen–Makam, §§1.1–1.2 (pp. 1–3), define the action, the determinants and the numerical bounds in Definitions 1.5 and 1.7.
- [Null cone of the matrix left–right action](matrix-semi-invariant-null-cone.md)
- [Block size needed to detect the matrix null cone](null-cone-witness-size.md)
- [Invariant degree needed to cut out the matrix null cone](null-cone-detecting-degree.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Proof depends on


- The determinantal generating family recalled in Theorem 1.4 and Corollary 1.6 (pp. 2–3) detects points outside the null cone without initially bounding the block size.
- Lemma 2.4 (v1, p. 5) equates a nonzero size-$e$ witness with full blow-up rank $ne$; replacing each $T_i$ by a block-diagonal sum of copies of itself yields, after reindexing, a direct sum of the original witness matrix, so [Rank of a block-diagonal matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-zero-zero.md) lets the descent start above any prescribed $d\ge n-1$ (proof of Theorem 1.8, v1, p. 7).
- The regularity lemma of Ivanyos, Qiao and Subrahmanyam, recalled as Proposition 2.3 (p. 5), makes the maximum rank in a square blow-up divisible by its block size.
- Corollary 2.8 and Proposition 2.10 (pp. 6–7) use concavity of the maximum rank in each block dimension to descend from full rank at size $d+1$ to full rank at size $d$ when $d\ge n-1$.
- [Separate concavity of rectangular blow-up rank](rectangular-blowup-rank-concavity.md)
- [Full rank from a nonzero determinant](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/full-rank-from-a-nonzero-determinant.md)
- [Rank under reindexing](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank-under-reindexing.md)

## Expansion

Establish the prescribed-size witness of Theorem 1.8. Use the determinantal generation theorem and Corollary 1.6 to obtain a witness at some size $e$, then use Lemma 2.4 to turn it into full square blow-up rank. Repeat the witness in a block-diagonal sum to begin at a multiple of $e$ at least as large as the prescribed $d$. For the one-step descent of Proposition 2.10, combine separate concavity with the rank-one case of Lemma 2.9 and square-rank divisibility from Proposition 2.3. Iterate down to $d\ge n-1$ and use Lemma 2.4 in reverse. At $d=n-1$, identify the common zero set of the block determinants with the null cone to obtain $\delta(n,m)\le n-1$. Use their invariance and positive homogeneous degree $n(n-1)$ when nonzero to show that all positive-degree homogeneous invariants of degree at most $n(n-1)$ have that same common zero set, giving $\gamma(n,m)\le n(n-1)$.

## Sources

- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://doi.org/10.1016/j.aim.2017.01.018), *Adv. Math.* **310** (2017), 44–63. Locators refer to [arXiv:1512.03393v1](https://arxiv.org/pdf/1512.03393v1): §1.1, pp. 1–2; Theorem 1.4, p. 2; Definitions 1.5 and 1.7, Corollary 1.6 and Theorem 1.8, p. 3; rank lemmas and proof of Theorem 1.8, §2, pp. 4–7.
