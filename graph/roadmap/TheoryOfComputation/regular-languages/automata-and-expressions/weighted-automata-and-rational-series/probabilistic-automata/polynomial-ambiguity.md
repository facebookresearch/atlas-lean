# Polynomial ambiguity of a probabilistic automaton

A probabilistic finite automaton over a finite alphabet $\Sigma$ has an initial probability distribution $x$ on its $n$ states, a final-state indicator $y\in\{0,1\}^n$, and a row-stochastic transition matrix $M_a$ for each letter $a$. The initial distribution need not be concentrated at one state. The acceptance probability of $w=a_1\cdots a_k$ is $f(w)=x^{\mathsf T}M_{a_1}\cdots M_{a_k}y$.

To count paths, keep an $a$-edge from $i$ to $j$ exactly when $(M_a)_{ij}>0$. An accepting path on $w$ starts at a state with positive initial probability, follows the letters of $w$ in order and ends at a state marked by $y$. Write $d(w)$ for the number of these paths, not the sum of their probabilities. The automaton is *polynomially ambiguous* if there is a univariate polynomial $h$ with positive integer coefficients such that $d(w)\le h(|w|)$ for every $w\in\Sigma^*$. The bound is over all words, even when a cut-point question is asked only on a restricted input language.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Relation-valued transitions of a nondeterministic automaton](../../cslib-nondeterministic-automata-and-mathlib-nfas/to-nfa.md)

## Proof depends on

This is a definition.

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §§2.2–2.3: the initial distribution, acceptance function, underlying nondeterministic automaton and growth of the number of accepting paths; see the convention on restricted inputs after Theorem 5. [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
