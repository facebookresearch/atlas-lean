# A uniform row-sum bound for products with a reset

Let $P_a$ be rational row-stochastic $n\times n$ matrices indexed by a finite
nonempty alphabet, with $n\ge1$. Let $\pi$ be a rational probability column of length $n$ and
$\eta$ a $0$-$1$ column of length $n$ marking the accepting states. For a word
$w=a_1\cdots a_t$ put $Q_w=P_{a_1}\cdots P_{a_t}$, with $Q_w=I_n$ for the
empty word. For a rational cut-point $0<\lambda<1$, set
$R=\eta\pi^{\mathsf T}/\lambda$ and $\Sigma=\{P_a\}_a\cup\{R\}$.

Suppose $\eta\ne0$ and $\pi^{\mathsf T}Q_w\eta\le\lambda$ for every word,
including the empty word. Write $E=\eta\eta^{\mathsf T}/(\eta^{\mathsf T}\eta)$.
Use the maximum absolute row-sum norm on $n\times n$ matrices $C$. For every
product $B$ of matrices in $\Sigma$ in which $R$ occurs at least once,

$$
\|B\|_{\mathrm{row}}\le\|ER\|_{\mathrm{row}},\qquad
\|C\|_{\mathrm{row}}=\max_{1\le i\le n}\sum_{j=1}^n|C_{ij}|.
$$

## Depends on

- [Row-stochastic matrices](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md): allow an initial distribution instead of a single start state.

## Proof depends on

- [Row-stochastic matrices](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md): products of transition matrices preserve the row sums.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [*The boundedness of all products of a pair of matrices is undecidable*](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), Systems & Control Letters 41 (2000), §2, proof of Theorem 1, p. 137, right column, the projection $E$ and the maximum absolute row-sum estimate.
