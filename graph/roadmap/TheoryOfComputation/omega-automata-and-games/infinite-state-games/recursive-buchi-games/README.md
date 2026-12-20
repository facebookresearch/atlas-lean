# Recursive Büchi games

In a recursive Büchi game the arena is given by algorithms, but neither player's strategy is required to be computable. The winner problem has a second-level analytical upper bound. Hutagalung, Hundeshagen, Kuske, Lange and Lozes study a lower bound by encoding infinite branches of recursive trees.

- [The recursive Büchi winner problem](recursive-buchi-winner.md)
- [The analytical upper bound](analytical-upper-bound.md)

## The tree reduction

The two tree games give the players opposite choices: in one, player 0 tries to follow a branch forever; in the other, player 1 tries to do so. Theorem 6 states hardness for every finite Boolean combination of lightface $\Sigma^1_1$ sets, a lower bound beyond the arithmetical hierarchy. Its reduction aims to test a positive and a negative branch condition together, then let player 0 choose one of finitely many such pairs. The upper bound is of a different kind: §4 notes that $\Sigma^1_2\cap\Pi^1_2$ has no complete problem, citing H. Rogers, *Theory of Recursive Functions and Effective Computability* (MIT Press, 1987), Theorem 16.1.X.

- [Branches of recursive trees](recursive-tree-branches.md)
- [Hardness of the infinite-branch test](infinite-branch-hardness.md)
- [The game for the existence of a branch](positive-tree-game.md)
- [The game for the absence of a branch](negative-tree-game.md)
- [Choice of a component at the start](choice-of-component.md)
- [The Boolean hardness reduction](boolean-hardness-reduction.md)

## Application to buffer simulation

Section 4 of the same paper relates the winner problem to a simulation game on two nondeterministic Büchi automata. Theorem 9 constructs the automata so that Duplicator wins the simulation exactly when player 0 wins the recursive game. Remark 10 and Corollary 11 use the trace alphabet $(\{a,b\},\{c\})$: the first buffer is unbounded and the second has capacity zero. Corollary 11 states a $B\Sigma^1_1$ lower bound for this simulation relation. With just one unbounded buffer, simulation is decidable in exponential time.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), 213–227, §4, Theorems 6 and 9, Remark 10 and Corollary 11 ([arXiv:1609.04098v1](https://arxiv.org/abs/1609.04098v1)). For the one-buffer comparison, §4, p. 218, cites M. Hutagalung, M. Lange and É. Lozes, [“Buffered Simulation Games for Büchi Automata”](https://doi.org/10.4204/EPTCS.151.20), *EPTCS* **151** (2014), 286–300.
