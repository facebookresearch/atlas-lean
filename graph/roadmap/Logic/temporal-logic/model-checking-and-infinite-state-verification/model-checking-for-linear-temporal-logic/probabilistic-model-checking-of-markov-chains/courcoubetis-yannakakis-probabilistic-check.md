# Courcoubetis–Yannakakis complexity of probabilistic verification

Deciding whether a finite Markov chain satisfies a linear temporal logic property with probability one, or with at least a given rational probability, is PSPACE-complete and polynomial in the chain, while for Markov decision processes it is complete for doubly exponential time.

**Theorem (Courcoubetis and Yannakakis, 1995).** Let $\mathcal M$ be a finite Markov chain with rational transition probabilities and a given initial state (or a rational initial distribution), let $\varphi$ be an LTL formula, and let $\Pr_{\mathcal M}(\varphi)$ be the probability that a run from the start satisfies $\varphi$. Deciding whether $\Pr_{\mathcal M}(\varphi) = 1$ (qualitative model checking) is $\mathrm{PSPACE}$-complete and solvable in time polynomial in $|\mathcal M|$ and exponential in $|\varphi|$. The exact value $\Pr_{\mathcal M}(\varphi)$ can be computed in time polynomial in $|\mathcal M|$ and exponential in $|\varphi|$, and deciding whether it is at least a given rational number is $\mathrm{PSPACE}$-complete too. For a finite Markov decision process $\mathcal M$ with a given initial state, deciding whether every scheduler yields $\Pr(\varphi) = 1$ is $\mathrm{2EXPTIME}$-complete, and solvable in time polynomial in $|\mathcal M|$ and doubly exponential in $|\varphi|$.

## Expansion

For Markov chains, the formula is eliminated one temporal operator at a time: for each innermost subformula the chain is refined so that the truth of that subformula becomes a state property, with probabilities adjusted by solving linear systems, which keeps the chain size exponential only in the formula. For the comparison with a given number, the exact probability is the solution of rational linear systems of exponential size, and rational linear systems can be solved in space polylogarithmic in their size; so the bits of the solution, and with them the result of the comparison, are found in polynomial space. The value itself need not have a short representation: a chain that writes out blocks of $n$ random bits runs through all values of an $n$-bit counter in the right order, from the first block on, with probability $2^{-n 2^n}$, and a formula of length polynomial in $n$ expresses this property.

For Markov decision processes the negated formula $\neg\varphi$ is translated into a deterministic Rabin automaton of doubly exponential size. Some scheduler gives $\neg\varphi$ a positive probability if and only if an [end component](../../probabilistic-model-checking/end-components.md) of the product that is accepting for $\neg\varphi$ is reachable from the initial state, so every scheduler satisfies $\varphi$ with probability one if and only if there is none. (End components that are accepting for $\varphi$ do not answer the question: if one choice leads surely to a good state and another surely to a bad one, such a component is reachable for the property "eventually good", but the second choice violates it.)

Key unstated prerequisites needed before this node is ready for formalization:

- Refinement of a Markov chain by the truth value of a temporal subformula and the linear equations for reachability probabilities
- End components of Markov decision processes and their role in almost-sure satisfaction of Rabin conditions

## Depends on

- [Path measure of a discrete-time Markov chain](../../probabilistic-model-checking/path-measure.md)

## Proof depends on

- [Safra–Piterman determinization of Büchi automata: state bound](../../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)
- [Maximum reachability probabilities are the least Bellman solution](../../probabilistic-model-checking/maximum-reachability-probabilities-are-the-least-bellman-solution.md)

## Sources

- C. Courcoubetis and M. Yannakakis, "The complexity of probabilistic verification", Journal of the ACM 42(4) (1995), 857–907, [doi:10.1145/210332.210339](https://doi.org/10.1145/210332.210339) (Theorem 3.1.2.1 for Markov chains: the qualitative test in polynomial space and the exact probability in exponential time; Theorem 3.2.1 for concurrent programs).
