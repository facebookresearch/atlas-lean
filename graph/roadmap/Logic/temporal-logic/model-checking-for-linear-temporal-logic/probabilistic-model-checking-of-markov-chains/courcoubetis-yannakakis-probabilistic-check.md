# Courcoubetis–Yannakakis complexity of probabilistic verification

Checking a linear temporal logic property of a finite Markov chain, qualitatively or quantitatively, is PSPACE-complete and polynomial in the chain, while for Markov decision processes it is complete for doubly exponential time.

**Theorem (Courcoubetis and Yannakakis, 1995).** Let $\mathcal M$ be a finite Markov chain with rational transition probabilities and $\varphi$ an LTL formula. Deciding whether $\Pr_{\mathcal M}(\varphi) = 1$ (qualitative model checking) is $\mathrm{PSPACE}$-complete and solvable in time polynomial in $|\mathcal M|$ and exponential in $|\varphi|$; the probability $\Pr_{\mathcal M}(\varphi)$ can be computed exactly within the same bounds. For a finite Markov decision process $\mathcal M$, deciding whether every scheduler yields $\Pr(\varphi) = 1$ is $\mathrm{2EXPTIME}$-complete, and solvable in time polynomial in $|\mathcal M|$ and doubly exponential in $|\varphi|$.

## Expansion

For Markov chains, the formula is eliminated one temporal operator at a time: for each innermost subformula the chain is refined so that the truth of that subformula becomes a state property, with probabilities adjusted by solving linear systems, which keeps the chain size exponential only in the formula. For Markov decision processes the formula is translated into a deterministic Rabin automaton of doubly exponential size, and the qualitative problem becomes reachability of accepting end components in the product.

Key unstated prerequisites needed before this node is ready for formalization:

- Refinement of a Markov chain by the truth value of a temporal subformula and the linear equations for reachability probabilities
- End components of Markov decision processes and their role in almost-sure satisfaction of Rabin conditions

## Depends on

- [Path measure of a discrete-time Markov chain](../../probabilistic-model-checking/path-measure.md)

## Proof depends on

- [Safra–Piterman determinization of Büchi automata: state bound](../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)
- [Maximum reachability probabilities are the least Bellman solution](../../probabilistic-model-checking/maximum-reachability-probabilities-are-the-least-bellman-solution.md)

## Sources

- C. Courcoubetis and M. Yannakakis, "The complexity of probabilistic verification", Journal of the ACM 42(4) (1995), 857–907, [doi:10.1145/210332.210339](https://doi.org/10.1145/210332.210339) (main theorems).
