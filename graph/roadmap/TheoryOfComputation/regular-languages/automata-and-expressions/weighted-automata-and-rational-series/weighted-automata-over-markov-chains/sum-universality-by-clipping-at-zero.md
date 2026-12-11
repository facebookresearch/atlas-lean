# Testing Sum-automaton universality by clipping at zero

Given a nondeterministic Sum-automaton $A$ over a finite alphabet $\Sigma$ with transition weights in $\{-1,0,1\}$, the construction in the proof of Theorem 7 gives a Sum-automaton $A'$ over the same alphabet whose value on every finite word $w$ is

$$
L_{A'}(w)=\min\{L_A(w),0\}.
$$

Under the uniform measure on finite words (uniform letter-or-stop draws), the two expected word values agree exactly when every word has value at most zero in $A$:

$$
\mathbb E(A)=\mathbb E(A') \quad\Longleftrightarrow\quad L_A(w)\le 0\ \text{for every }w\in\Sigma^*.
$$

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [Uniform letter-or-stop probabilities for finite words](../uniform-word-mass.md)

## Proof depends on

- [Singleton probabilities in the finite-word law](../word-law-singleton.md)
- [When a Sum-automaton has infinite expectation](../sum-expectation-eq-top-iff.md)
- [Expected-sum bounds for accepted words](../sum-expectation-mem-icc.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, proof of Theorem 7(1), pp. 12–13 (the construction of $A'$ and the expectation comparison); §3.2, p. 10 (uniform finite words).
