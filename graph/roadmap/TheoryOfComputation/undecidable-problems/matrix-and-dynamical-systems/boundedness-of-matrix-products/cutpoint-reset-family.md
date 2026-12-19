# A reset matrix encodes a strict cut-point language

Consider a rational probabilistic automaton with $n\ge 1$ states, a finite input alphabet, row-stochastic transition matrices $P^a$, an initial probability column $\pi$, and a zero–one column $\eta$ indicating the accepting states. For a word $w=a_1\cdots a_t$, write $Q_w=P^{a_1}\cdots P^{a_t}$, with $Q_w=I$ for the empty word. The acceptance probability is $f(w)=\pi^{\mathsf T}Q_w\eta$.

For a rational cut-point $0<\lambda<1$, adjoin the reset matrix $P^*=\eta\pi^{\mathsf T}/\lambda$ to the transition matrices and call the resulting finite set $\Sigma$. Each of the following conditions is equivalent to **emptiness** of the strict cut-point language, that is, to $f(w)\le\lambda$ for every word $w$:

- the joint spectral radius of $\Sigma$ is at most one;
- the products of $\Sigma$ are bounded.

These equivalences concern this constructed family.

## Depends on

- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md) (here the initial state has distribution $\pi$)
- [Row-stochastic matrices](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Joint spectral radius](joint-spectral-radius.md)
- [Bounded matrix products](bounded-matrix-products.md)

## Proof depends on

- [A finite product bounds the generalized spectral radius from below](product-spectral-radius-bound.md)
- [The generalized and joint spectral radii agree](berger-wang-equality.md)
- [Maximum row-sum seminorm](maximum-row-sum-norm.md)
- [The joint spectral radius is a norm-independent limit](joint-spectral-radius-limit.md)

## Proof sketch

If a word crosses the cut-point, Blondel and Tsitsiklis use the product $Q_wP^*$ to obtain a spectral radius greater than one and hence a joint spectral radius greater than one. Its products are then unbounded. In the other direction, their proof groups a product at the occurrences of $P^*$. With $E=\eta\eta^{\mathsf T}/(\eta^{\mathsf T}\eta)$, the identities $EP^*=P^*$ and $E^2=E$ let them use the entrywise bounds $P^*Q_wE\le E$ on the interior groups. The stochastic end factors have maximum absolute row sum one. The proof obtains a uniform norm bound and takes roots to bound the joint spectral radius.

## Expansion

The displayed projection requires $\eta^{\mathsf T}\eta\ne 0$, while the input allows no accepting states. A full proof must cover that case, products with no reset factor, and the empty word in the cut-point test.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [“The boundedness of all products of a pair of matrices is undecidable”](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), *Systems & Control Letters* 41 (2000), 135–140: §2, pp. 136–137 (PFA EMPTINESS and the two cases in the proof of Theorem 1), and p. 138 (boundedness for this family).
