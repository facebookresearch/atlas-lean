# Jeřábek's variant of R represents every partial recursive function by a Sigma-1 formula

**Theorem (Jeřábek, Proposition 2.10).** Let $\mathsf R_{\mathrm J}$ be Jeřábek's variant of Robinson's theory $\mathsf R$ with primitive $<$, and write $\underline n=\operatorname{succ}^{n}(0)$ for the numeral for $n\in\mathbb N$. For every $k\in\mathbb N$ and every partial recursive function $F:\mathbb N^k\rightharpoonup\mathbb N$, there is a $\Sigma_1$ formula $\varphi(\mathbf x,y)$, with $\mathbf x=(x_0,\ldots,x_{k-1})$, that represents $F$. This means that whenever $F(\mathbf n)=m$ for a tuple $\mathbf n\in\mathbb N^k$, one has

$$\mathsf R_{\mathrm J}\vdash \varphi(\underline{\mathbf n},y)\leftrightarrow y=\underline m,$$

where $\underline{\mathbf n}$ is the tuple of input numerals. The formula is not required to satisfy any condition on numeral inputs outside the domain of $F$.

## Proof

The proof starts from a definition of the graph of $F$ in $\mathbb N$ by a formula $\exists z\,\vartheta(\mathbf x,y,z)$ with $\vartheta$ bounded. Using the formula $\alpha(w)$ from the [finite bound disjunction](finite-bound-disjunction-in-jerabeks-r.md), set

$$\varphi(\mathbf x,y)\;\equiv\;\exists w\,\exists z\,\bigl(\alpha(w)\land y<w\land z<w\land\vartheta(\mathbf x,y,z)\land\forall u<w\,\forall v<w\,(\vartheta(\mathbf x,u,v)\to u=y)\bigr).$$

Only the leading existential quantifiers are unbounded, so $\varphi$ is $\Sigma_1$. Fix $F(\mathbf n)=m$ and a natural number $r$ witnessing $\vartheta(\underline{\mathbf n},\underline m,\underline r)$ in $\mathbb N$. In $\mathbb N$ a bound above both $m$ and $r$ satisfies $\alpha$, and any pair below it satisfying $\vartheta(\underline{\mathbf n},u,v)$ has output $u=m$ because $\vartheta$ defines the graph after existential quantification in its last argument. Thus $\varphi(\underline{\mathbf n},\underline m)$ is true in $\mathbb N$ and is provable in $\mathsf R_{\mathrm J}$ by Proposition 2.9.

For uniqueness, work in $\mathsf R_{\mathrm J}$ and suppose $\varphi(\underline{\mathbf n},y)$ holds with witnesses $w,z$. Applying the finite bound disjunction at $m$ and $r$, either $w$ equals a standard numeral or both $\underline m<w$ and $\underline r<w$ hold. In the second case, Proposition 2.9 gives the true bounded instance $\vartheta(\underline{\mathbf n},\underline m,\underline r)$, so the bounded universal clause with $u=\underline m$ and $v=\underline r$ yields $y=\underline m$. In the first case, the order axiom below the numeral for $w$ makes $y$ and $z$ numerals as well. For any such pair $\underline a,\underline b$ with $a\ne m$, the bounded sentence $\neg\vartheta(\underline{\mathbf n},\underline a,\underline b)$ is true in $\mathbb N$ and therefore provable in $\mathsf R_{\mathrm J}$. This rules out every candidate output other than $\underline m$. Together with provability at $\underline m$, this gives the required equivalence.

## Depends on

- [Jeřábek's primitive-order variant of Robinson's theory R](jerabeks-primitive-order-variant-of-r.md)
- [Function represented in a theory](function-represented-in-a-theory.md)

## Proof depends on

- [True Sigma-1 sentences are provable in Jeřábek's variant of R](true-sigma-1-sentences-in-jerabeks-r.md)
- [The finite bound disjunction in Jeřábek's variant of R](finite-bound-disjunction-in-jerabeks-r.md)

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2), Section 2.2, p. 6, Definition 2.2; Section 2.3, p. 9, Proposition 2.10 and its proof, including equation (5).
