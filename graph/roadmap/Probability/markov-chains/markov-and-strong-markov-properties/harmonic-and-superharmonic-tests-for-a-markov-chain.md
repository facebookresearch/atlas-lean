# Harmonic and superharmonic tests for a Markov chain

Let $(X_n)_{n\ge 0}$ be a Markov chain on a measurable state space $S$ with transition kernel $K$ relative to $(\mathcal F_n)_{n\ge 0}$ on a probability space. For a bounded measurable $f:S\to\mathbb R$, put

$$Kf(x)=\int_S f(y)\,K(x,dy).$$

If $Kf=f$ pointwise on $S$, then $(f(X_n))_{n\ge 0}$ is a martingale. If $Kf\le f$ pointwise, then $(f(X_n))_{n\ge 0}$ is a supermartingale. The filtration in either conclusion is the one relative to which the Markov property holds.

## Depends on

- [Markov chain with respect to a filtration](../chapman-kolmogorov-equations/is-markov-chain.md)
- [Martingales, submartingales and supermartingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [One-step Chapman–Kolmogorov equation for functions](../chapman-kolmogorov-equations/cond-exp-one-step-eq-integral.md)

## Proof

Boundedness gives integrability at every time, and the process is adapted. The one-step conditional expectation is

$$\mathbb E[f(X_{n+1})\mid\mathcal F_n]=(Kf)(X_n)\qquad\text{almost surely}.$$

Use the respective pointwise equality or inequality at $X_n$. If a two-time formulation is used, iterate with the tower property and conditional monotonicity.

For example, take the neutral Wright–Fisher count chain with $M\ge 1$ gene copies: conditional on $X_n=i$, the next count has distribution $\operatorname{Binomial}(M,i/M)$. For $f(i)=i/M$, the binomial mean gives $Kf(i)=f(i)$, so allele frequency is a bounded martingale, including at the absorbing endpoints $0$ and $1$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, [Theorem 5.2.3 and Example 5.1.4](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) (the Markov property and the neutral Wright–Fisher transition law, respectively).
