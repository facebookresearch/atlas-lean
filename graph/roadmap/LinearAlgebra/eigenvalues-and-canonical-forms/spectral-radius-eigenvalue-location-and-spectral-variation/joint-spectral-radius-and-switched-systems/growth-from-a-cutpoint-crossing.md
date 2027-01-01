# Growth from a word above the cut-point

Let $P_a$ be rational row-stochastic $n\times n$ matrices indexed by a finite
nonempty alphabet, with $n\ge1$. Let $\pi$ be a rational probability column of length $n$ and
$\eta$ a $0$-$1$ column of length $n$ marking the accepting states. For a word
$w=a_1\cdots a_t$ put $Q_w=P_{a_1}\cdots P_{a_t}$, with $Q_w=I_n$ for the
empty word. For a rational cut-point $0<\lambda<1$, set
$R=\eta\pi^{\mathsf T}/\lambda$ and $\Sigma=\{P_a\}_a\cup\{R\}$.

If $\pi^{\mathsf T}Q_w\eta>\lambda$ for a word of length $t\ge0$, then for some
$\varepsilon>0$ the joint spectral radius satisfies

$$
\rho(\Sigma)\ge (1+\varepsilon)^{1/(t+1)}>1.
$$

## Depends on

- [Row-stochastic matrices](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md): allow an initial distribution instead of a single start state.
- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md): use the limit over product lengths.
- [Eigenvectors of linear maps](../../eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): use the action on row vectors.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [*The boundedness of all products of a pair of matrices is undecidable*](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), Systems & Control Letters 41 (2000), §2, proof of Theorem 1, p. 137, the product ending in the added matrix and the lower bound at length $t+1$.
