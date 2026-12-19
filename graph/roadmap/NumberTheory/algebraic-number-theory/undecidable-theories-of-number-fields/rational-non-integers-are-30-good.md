# The rational non-integers have a 30-witness normal form with square tests

**Lemma (Zhang and Sun, proof of Theorem 1.1, Section 3).** Let $\square^\times=\{r^2:r\in\mathbb Q,\ r\ne 0\}$. There is a finite list of branches indexed by $s=1,\ldots,k$, each with an integer-coefficient polynomial $f_s$ and a finite list of integer-coefficient polynomials $g_{s,1},\ldots,g_{s,\ell_s}$, all in $(t,x_1,\ldots,x_{30})$. For every $t\in\mathbb Q$, one has

$$
t\notin\mathbb Z\quad\Longleftrightarrow\quad \exists\mathbf x\in\mathbb Q^{30}\ \bigvee_{s=1}^{k}\left(f_s(t,\mathbf x)=0\ \land\ \bigwedge_{j=1}^{\ell_s}g_{s,j}(t,\mathbf x)\in\square^\times\right).
$$

This is the assertion that $\mathbb Q\setminus\mathbb Z$ is $30$-good in the sense of Definition 3.1. The count is for the displayed tuple $\mathbf x$; the square tests have not yet been replaced by polynomial equations with explicit witnesses.

The proof tests $t^{-1}$ using Daans’ identity. The branch indexed by a pair $(1+4u^2,2v)$ uses two witnesses for $u,v$, two each for the two unit conditions from Lemma 3.3, and twelve each for the two $J$-set memberships from Lemma 3.5. The separate prime-$2$ branch fits in the same tuple, and the condition $t\ne 0$ is the test $t^2\in\square^\times$.

## Proof depends on

- [Daans’ local identity for reciprocals of rational non-integers](daans-local-identity-for-reciprocals-of-non-integers.md)

## Sources

- G.-R. Zhang and Z.-W. Sun, "$\mathbb{Q} \setminus \mathbb{Z}$ is diophantine over $\mathbb{Q}$ with 32 unknowns", Bulletin of the Polish Academy of Sciences Mathematics 70 (2022), no. 2, 93–106, https://doi.org/10.4064/ba221231-19-3; arXiv:2104.02520v4, Section 3, Definition 3.1, Remark 3.2, Lemmas 3.3 and 3.5, and the proof of Theorem 1.1, pp. 6–9.
