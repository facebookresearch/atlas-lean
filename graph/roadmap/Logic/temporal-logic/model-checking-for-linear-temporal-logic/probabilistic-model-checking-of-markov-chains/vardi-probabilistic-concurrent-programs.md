# Vardi's automata-theoretic verification of probabilistic concurrent programs

Whether a finite-state probabilistic concurrent program satisfies a linear temporal property with probability one under every fair scheduler is decidable in time polynomial in the program and doubly exponential in the formula.

**Theorem (Vardi, 1985).** A finite-state probabilistic concurrent program consists of finitely many processes whose local steps are probabilistic; at each step a scheduler, which may depend on the history, chooses which process moves, so the program is a finite Markov decision process. A scheduler is *fair* in the sense of the paper if, with probability one, every process is scheduled infinitely often. Given such a program $P$ and an LTL formula $\varphi$, it is decidable whether $\Pr^\sigma(\varphi) = 1$ for every fair scheduler $\sigma$, in time polynomial in the size of $P$ and doubly exponential in $|\varphi|$ (Vardi, Theorem 4.5); the same method applies to programs without nondeterminism (finite Markov chains). The answers depend only on the underlying transition graph of $P$, not on the numerical values of the probabilities. These are qualitative (probability-one) results; the computation of the probability itself and the matching lower bounds are due to Courcoubetis and Yannakakis, and the nonprobabilistic linear-in-program bound to Lichtenstein and Pnueli.

## Expansion

The formula is translated into a Büchi automaton and, for the nondeterministic case, into a deterministic $\omega$-automaton of doubly exponential size, whose product with the program is analysed graph-theoretically: satisfaction with probability one under all fair schedulers reduces to the absence of reachable fair end components (sets of states closed under the moves of all processes that each process can take) that are rejecting. Probability-one properties are insensitive to the exact transition probabilities, which allows a purely combinatorial procedure.

Key unstated prerequisites needed before this node is ready for formalization:

- Markov decision processes, schedulers and the fairness condition on processes
- Products with deterministic $\omega$-automata and fair end components
- Insensitivity of qualitative properties to the values of positive probabilities

## Depends on

- [Path measure of a discrete-time Markov chain](../../probabilistic-model-checking/path-measure.md)

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../exists-buchi-card-le.md)
- [Safra–Piterman determinization of Büchi automata: state bound](../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)

## Sources

- M. Y. Vardi, "Automatic verification of probabilistic concurrent finite-state programs", in *Proceedings of the 26th Annual Symposium on Foundations of Computer Science* (1985), 327–338, [doi:10.1109/SFCS.1985.12](https://doi.org/10.1109/SFCS.1985.12) (Theorem 4.5).
