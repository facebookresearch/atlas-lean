# Occupation strong law for a finite irreducible Markov chain

Let $(X_n)_{n\geq 0}$ be a finite irreducible Markov chain with transition matrix $P$ on a nonempty state set $S$. Let $\pi$ be its stationary probability vector. From any initial probability law, almost surely

$$\frac{1}{n}\sum_{k=0}^{n-1}\mathbf 1_{\{X_k=y\}}\longrightarrow\pi(y)\qquad\text{for all }y\in S.$$

Consequently, on the same event, for every $f:S\to\mathbb R$,

$$\frac{1}{n}\sum_{k=0}^{n-1} f(X_k)\longrightarrow\sum_{y\in S}\pi(y)f(y).$$

Neither assertion requires aperiodicity.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stationary law from a return cycle](../../stationary-laws-reversibility-and-absorption-in-finite-chains/stationary-law-from-return-cycle.md)
- [Irreducible stochastic matrix](../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary vector](../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Geometric return tail for a finite irreducible Markov chain](geometric-return-tail-for-a-finite-irreducible-markov-chain.md)
- [Strong Markov property for a.s.-finite stopping times](../../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Chebyshev's inequality](../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Variance of a finite sum](../../../moments/variances-and-covariances/centering-and-variance-of-finite-sums/variance-sum-eq-sum-variance-add.md)
- [First Borel–Cantelli lemma for outer measures](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Proof

Fix $y$. The first hit $H_y$ is finite almost surely. Starting at that hit, the successive positive return increments $D_1,D_2,\ldots$ are independent and identically distributed by the strong Markov property: at each return the conditional law of the next increment given the stopped past is the same law as that of the first positive return started at $y$. The geometric return bound gives them finite variance. Set $A_j=\sum_{i=1}^j D_i$, $A_0=0$, and $m_y=\mathbb E_yR_y\geq 1$.

For each $\delta>0$, Chebyshev's inequality at $j=k^2$ gives a summable bound $\operatorname{Var}(D_1)/(k^2\delta^2)$ on the probability that $|A_{k^2}/k^2-m_y|>\delta$. Borel–Cantelli and a countable sequence of positive $\delta$ decreasing to zero give convergence along the squares. If $k^2\leq j<(k+1)^2$, monotonicity gives $A_{k^2}\leq A_j\leq A_{(k+1)^2}$. The ratios of successive squares tend to $1$, so $A_j/j\to m_y$ almost surely along all $j$.

The successive visit times are $H_y+A_j$ for $j\geq 0$. If $N_n$ counts visits at times $0$ through $n-1$, then for all large $n$,

$$H_y+A_{N_n-1}<n\leq H_y+A_{N_n}.$$

There are infinitely many returns almost surely, so $N_n\to\infty$. Divide the bounds by $N_n$ to get $n/N_n\to m_y$, hence $N_n/n\to1/m_y=\pi(y)$ by the return-cycle identity. Intersect the finitely many probability-one events over $y$ and take the finite linear combination with coefficients $f(y)$ to obtain the second assertion on that same event.

The two-state chain with transition matrix $\begin{psmallmatrix}1-a&a\\ b&1-b\end{psmallmatrix}$, $0<a,b\leq1$, has stationary law $(b,a)/(a+b)$. When $a=b=1$, every trajectory alternates and the frequencies converge to $(1/2,1/2)$ although the one-time distribution started at one state does not converge.

## Sources

- R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press (2019), [Theorems 5.2.5, 5.5.11 and 5.6.1](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), for the stopped Markov identity, reciprocal mean return time, and inversion from return times to occupation frequencies. The finite-variance argument along squares supplies the required law of large numbers here.
