# Marcinkiewicz-Zygmund strong law of large numbers

For i.i.d. variables and 0 < p < 2, centred partial sums are o(n^{1/p}) almost surely exactly when the p-th absolute moment is finite.

**Theorem (Marcinkiewicz and Zygmund).** Let $X,X_1,X_2,\dots$ be independent identically distributed real random variables, $S_n=X_1+\dots+X_n$, and $0<p<2$. Then there is a constant $c\in\mathbb{R}$ with

$$
\frac{S_n-nc}{n^{1/p}}\longrightarrow0\quad\text{almost surely}
$$

if and only if $E|X|^p<\infty$. In that case one may take $c=EX$ if $1\le p<2$ and $c=0$ if $0<p<1$ (any $c$ works when $p<1$). For $p=1$ this is Kolmogorov's strong law of large numbers.

## Expansion

Necessity: almost sure convergence forces $X_n/n^{1/p}\to0$, and the second Borel-Cantelli lemma gives $\sum P(|X|^p>n)<\infty$, i.e. $E|X|^p<\infty$. Sufficiency: truncate at $n^{1/p}$, show by the moment condition that truncation changes finitely many terms almost surely, verify $\sum\operatorname{Var}(X_n\mathbf 1\{|X_n|\le n^{1/p}\})/n^{2/p}<\infty$, apply the Kolmogorov convergence criterion and Kronecker's lemma, and control the centring terms separately for $p<1$ and $p\ge1$. Pages needed: Kronecker's lemma and the Kolmogorov variance criterion for series.

## Depends on

- [Strong law for pairwise independent variables with bounded second moments](../strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)

## Proof depends on

- [Strong law for pairwise independent variables with bounded second moments](../strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)
- [Kolmogorov's three-series theorem (sufficiency direction)](../kolmogorov-s-three-series-theorem/three-series-theorem/kolmogorov-three-series-sufficiency.md)
- [Kolmogorov's maximal inequality for finitely-valued variables](../kolmogorov-maximal-inequality-theorem/kolmogorov-maximal-inequality.md)

## Sources

- J. Marcinkiewicz and A. Zygmund, Sur les fonctions indépendantes, Fundamenta Mathematicae 29 (1937), 60-90, <https://doi.org/10.4064/fm-29-1-60-90>
- A. Gut, Probability: A Graduate Course, 2nd ed., Springer Texts in Statistics, Springer (2013), Chapter 6 (The Law of Large Numbers), <https://doi.org/10.1007/978-1-4614-4708-5>
