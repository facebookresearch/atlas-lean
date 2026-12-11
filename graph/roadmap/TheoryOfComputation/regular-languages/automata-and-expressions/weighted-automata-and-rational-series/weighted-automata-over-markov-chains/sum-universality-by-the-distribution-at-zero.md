# Testing Sum-automaton universality by the distribution at zero

Let $A$ be a nondeterministic Sum-automaton over a finite alphabet $\Sigma$, with transition weights in $\{-1,0,1\}$. Write $L_A(w)$ for the value of the finite word $w$. Under uniform letter-or-stop draws, let $D_A(0)$ be the probability that the word has value at most zero. Then

$$
D_A(0)=1 \quad\Longleftrightarrow\quad L_A(w)\le 0\ \text{for every }w\in\Sigma^*.
$$

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [Uniform letter-or-stop probabilities for finite words](../uniform-word-mass.md)

## Proof depends on

- [Singleton probabilities in the finite-word law](../word-law-singleton.md)

## Sources

- J. Michaliszyn and J. Otop, “Non-deterministic weighted automata evaluated over Markov chains”, *Journal of Computer and System Sciences* 108 (2020), 118–136, [doi:10.1016/j.jcss.2019.10.001](https://doi.org/10.1016/j.jcss.2019.10.001). In [arXiv:1908.04625v2](https://arxiv.org/abs/1908.04625v2), §4, proof of Theorem 7(1), p. 12 (the test at threshold zero); §3.2, proof of Theorem 6, p. 10 (the uniform terminating chain).
