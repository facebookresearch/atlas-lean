# Kolmogorov-Feller weak law of large numbers

The weak law of large numbers with truncated-mean centring holds for an i.i.d. sequence exactly when x P(|X| > x) tends to zero, so a finite mean is not necessary.

**Theorem (Kolmogorov and Feller).** Let $X,X_1,X_2,\dots$ be independent identically distributed real random variables and $S_n=X_1+\dots+X_n$. There are constants $c_n\in\mathbb{R}$ with $(S_n-c_n)/n\to0$ in probability if and only if

$$
\lim_{x\to\infty}x\,P(|X|>x)=0 .
$$

In that case one may take $c_n=nE\big[X\mathbf 1\{|X|\le n\}\big]$. If $E|X|<\infty$ this holds with $c_n=nEX$, but it also holds for some laws without a finite mean, for instance symmetric laws with $P(|X|>x)\sim(x\log x)^{-1}$.

## Expansion

Sufficiency truncates at level $n$: the probability that some summand exceeds $n$ is at most $nP(|X|>n)\to0$, and Chebyshev's inequality applied to the truncated sum needs $E[X^2\mathbf 1\{|X|\le n\}]/n\to0$, which follows from $xP(|X|>x)\to0$ by integrating the tail. Necessity applies the degenerate-convergence criterion for triangular arrays ($nP(|X|>\varepsilon n)\to0$), which is the zero-limit case of the Gnedenko-Kolmogorov criterion. Pages needed: the truncation lemma and the degenerate convergence criterion.

## Depends on

- [L² weak law of large numbers](../l2-weak-law-of-large-numbers/l2-weak-law.md)

## Proof depends on

- [L² weak law of large numbers](../l2-weak-law-of-large-numbers/l2-weak-law.md)
- [Truncation of a random variable](../kolmogorov-s-three-series-theorem/truncation/truncated-rv.md)

## Sources

- A. Kolmogoroff, Über die Summen durch den Zufall bestimmter unabhängiger Größen, Mathematische Annalen 99 (1928), 309-319, <https://doi.org/10.1007/BF01459098>
- A. Gut, Probability: A Graduate Course, 2nd ed., Springer Texts in Statistics, Springer (2013), Chapter 6 (The Law of Large Numbers), <https://doi.org/10.1007/978-1-4614-4708-5>
