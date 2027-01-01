# Two-counter halting reduces to satisfiability of counting CTL with diagonal constraints

Let $M$ be a two-counter machine and $\Phi_M$ its [counting CTL formula](two-counter-machine-cctl-formula.md).

**Theorem.** $\Phi_M$ is a CCTL$_{\pm 1}$ formula: each of its constraints, namely $\sharp\top \ge 0$, $\sharp\top = 1$, and $\sharp X^{\oplus} - \sharp X^{\ominus} > 0$ and $\sharp X^{\oplus} - \sharp X^{\ominus} = 0$ for $X \in \{C, D\}$, is a single linear constraint whose coefficients lie in $\{-1, 1\}$, with no Boolean combination of constraints. Moreover $\Phi_M$ is [satisfiable](satisfiable.md), that is, some [Kripke structure](counting-ctl.md), finite with a total transition relation, has a state satisfying $\Phi_M$, if and only if $M$, started at its first instruction with both counters $0$, reaches a halt instruction. Code each machine as a natural number through the finite list of its instructions, each instruction given by its kind, its counter and its targets as natural numbers, by the standard primitive recursive list and pairing encodings, and code the formulas over the propositions $p_0, p_1, \ldots$ by a standard Gödel numbering, primitive recursive in both directions; these codings are this page's own. For them the map $M \mapsto \Phi_M$ is computable.

## Depends on

- [Counting CTL formula of a two-counter machine](two-counter-machine-cctl-formula.md)
- [Counting CTL](counting-ctl.md)
- [Coefficients](coefficients.md)
- [In Fragment](in-fragment.md)
- [Satisfiable](satisfiable.md)

## Proof depends on

- [Models of the two-counter formula follow the machine's computation](two-counter-formula-models-follow-the-machine.md)
- [A halting computation gives a model of the two-counter formula](halting-run-models-the-two-counter-formula.md)

## Expansion

A good expansion adds a page for the step from a model of $\Phi_M$ to a halting computation of $M$, and a page for the computability of $M \mapsto \Phi_M$ under the codings named above.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, Logical Methods in Computer Science 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Section 5, Theorem 5.1 and its proof, p. 20, which builds the CCTL$_{\pm 1}$ formula of $M$ and states that it is satisfiable by a finite Kripke structure if and only if $M$ halts, for its formulas (1) to (5) without the conjunct $q_1$ added here; Section 2.2, Definition 2.2, p. 4, for the fragment CCTL$_{\pm 1}$. The source supplies the base construction; the modification is derived here.
