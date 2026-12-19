# Harmonic and superharmonic tests for a Markov chain

Let $(X_n)_{n\ge 0}$ be a Markov chain on a measurable state space $S$ with transition kernel $K$ relative to $(\mathcal F_n)_{n\ge 0}$ on a probability space. For a bounded measurable $f:S\to\mathbb R$, put

$$Kf(x)=\int_S f(y)\,K(x,dy).$$

If $Kf=f$ pointwise on $S$, then $(f(X_n))_{n\ge 0}$ is a martingale. If $Kf\le f$ pointwise, then $(f(X_n))_{n\ge 0}$ is a supermartingale. The filtration in either conclusion is the one relative to which the Markov property holds.

## Remarks

The source's claims beyond the statement above. In the neutral Wright–Fisher model the number of copies of one allele among $M$ gene copies is a Markov chain whose next value, given the value $i$, is binomial with $M$ trials and success probability $i/M$ (Example 5.1.4), and Exercises 5.2.8 and 5.2.9 have the reader show that this count is a martingale.

## Sources

- R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, [Theorem 5.2.3 and Example 5.1.4](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) (the Markov property and the neutral Wright–Fisher transition law, respectively).
