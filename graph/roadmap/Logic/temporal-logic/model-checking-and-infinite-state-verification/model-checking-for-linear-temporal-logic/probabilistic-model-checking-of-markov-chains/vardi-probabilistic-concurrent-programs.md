# Vardi's automata-theoretic verification of probabilistic concurrent programs

Whether a finite-state probabilistic concurrent program satisfies a linear temporal property with probability one under every fair scheduler is decidable in time polynomial in the program and doubly exponential in the formula.

**Theorem (Vardi, 1985).** A finite-state probabilistic concurrent program consists of finitely many processes whose local steps are probabilistic: at every state each process has a probability distribution on the next states, which can be an idle step if the process is blocked. At each step a scheduler, which may depend on the history, chooses which process moves, so the program is a finite Markov decision process whose moves are labelled by processes. Call a scheduler *fair* if, with probability one, every process is scheduled infinitely often. Given such a program $P$ and an LTL formula $\varphi$, it is decidable whether $\Pr^\sigma(\varphi) = 1$ for every fair scheduler $\sigma$, in time polynomial in the size of $P$ and doubly exponential in $|\varphi|$; the same method applies to programs without nondeterminism (finite Markov chains). Vardi's Theorem 4.5 is this bound for a fairness condition on states: there some of the states are declared fair, and with probability one every transition that is possible at a fair state visited infinitely often is taken infinitely often. The answers depend only on the underlying process-labelled transition graph of $P$, not on the numerical values of the probabilities. These are qualitative (probability-one) results; the computation of the probability itself and the matching lower bounds are due to Courcoubetis and Yannakakis, and the nonprobabilistic linear-in-program bound to Lichtenstein and Pnueli.

## Expansion

The formula is translated into a Büchi automaton and, for the nondeterministic case, into a deterministic $\omega$-automaton of doubly exponential size, whose product with the program is analysed graph-theoretically: satisfaction with probability one under all fair schedulers reduces to the absence of reachable fair end components that are rejecting. Here a *fair end component* is a set of states together with a nonempty set of selected processes for each of them, such that every outcome of positive probability of a selected move stays in the set, the selected moves connect the set strongly, and every process is selected at some state of the set. It is enough that the component can be reached, because every process can be chosen at every state, so that a scheduler can still be fair wherever a random step leads. The set need not be closed under the moves of all processes. For example, let process $1$ lead from $a$ to $b$ and process $2$ from $a$ to an absorbing state $g$, and let process $2$ lead from $b$ to $a$ and process $1$ from $b$ to $g$. The scheduler that alternates between the two processes, beginning with process $1$ at $a$, is fair and never reaches $g$, but $\{a, b\}$ is not closed under all moves. The condition on states needs another test, which does not ask that every process is selected. Project the component of the product to the program: for every fair state of the program that occurs there, each transition that is possible at it has to be selected at some state of the component over it. Different transitions may be selected at different states of the automaton. For example, let the moves of two processes at a fair state $s$ lead to $a$ and to $b$, and let every move at $a$ and at $b$ lead back to $s$. A scheduler that goes to $a$ and to $b$ in turn takes both transitions at $s$ infinitely often and violates $\mathbf F((a \wedge \mathbf X \mathbf X a) \vee (b \wedge \mathbf X \mathbf X b))$, where the propositions $a$ and $b$ hold exactly at the states of these names. But the automaton remembers which of $a$ and $b$ came last, and at each state over $s$ a rejecting component can select only the move to the other one. Probability-one properties are insensitive to the exact transition probabilities, which allows a purely combinatorial procedure.

Key unstated prerequisites needed before this node is ready for formalization:

- Markov decision processes, schedulers and the fairness conditions on processes and on states
- Products with deterministic $\omega$-automata and fair end components
- Insensitivity of qualitative properties to the values of positive probabilities

## Depends on

- [Path measure of a discrete-time Markov chain](../../probabilistic-model-checking/path-measure.md)

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../exists-buchi-card-le.md)
- [Safra–Piterman determinization of Büchi automata: state bound](../../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)

## Sources

- M. Y. Vardi, "Automatic verification of probabilistic concurrent finite-state programs", in *Proceedings of the 26th Annual Symposium on Foundations of Computer Science* (1985), 327–338, [doi:10.1109/SFCS.1985.12](https://doi.org/10.1109/SFCS.1985.12) (Section 4 for the model and the fairness of states, Theorem 4.5 for the bound).
