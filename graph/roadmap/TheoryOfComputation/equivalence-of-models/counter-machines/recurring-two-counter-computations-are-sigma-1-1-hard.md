# Recurring computations of two-counter machines are Σ¹₁-hard

Deciding whether a nondeterministic two-counter machine has a recurring computation is $\Sigma^1_1$-hard.

**Theorem.** The problem of deciding, for a given [nondeterministic two-counter machine](nondeterministic-two-counter-machines.md) $M$, whether $M$ has a recurring computation (an infinite computation from the configuration $(1, 0, 0)$ in which the location counter has the value $1$ infinitely often) is [$\Sigma^1_1$-hard](../../degrees-and-hierarchies/analytical-class-sigma-1-1.md), the machines being coded as natural numbers (Lemma 5.1 of the source).

The source states the lemma right after recalling that the corresponding problem for nondeterministic Turing machines, the existence of a computation on the empty tape that visits the start state infinitely often, is [$\Sigma^1_1$-complete](recurring-computations-of-nondeterministic-turing-machines.md), and gives as its argument only that the lemma is obtained "along the same lines".

## Depends on

- [Nondeterministic two-counter machines and recurring computations](nondeterministic-two-counter-machines.md)
- [The analytical class $\Sigma^1_1$ and $\Sigma^1_1$-hardness under many-one reductions](../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Recurring computations of nondeterministic Turing machines are Σ¹₁-complete](recurring-computations-of-nondeterministic-turing-machines.md)
- [Two-counter machines are universal](two-counter-machines-are-universal.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8): Section 5.1, Lemma 5.1, p. 211, which cites the Turing-machine result to Harel, Pnueli and Stavi.
- D. Harel, A. Pnueli and J. Stavi, "Propositional dynamic logic of nonregular programs", *Journal of Computer and System Sciences* 26(2):222–243, 1983, doi:[10.1016/0022-0000(83)90014-4](https://doi.org/10.1016/0022-0000(83)90014-4): Proposition 5.1, the Turing-machine result.
