# The Fractran program of a Turing machine simulates its steps on codes, and from any positive integer halts or reaches a code

Let $M$ be a Turing machine as on the page of its [Fractran program](fractran-program-of-a-turing-machine.md) $P_M$, with the primes and codes of that page, and let $w$ be a positive integer that is not divisible by any of these primes.

1. Let $c$ be the code of a configuration $C$ of $M$. If $M$ halts at $C$, then no fraction of $P_M$ applies to $wc$. Otherwise let $c'$ be the code of the next configuration. Then $P_M$ gets from $wc$ to $wc'$ in finitely many steps, and in at least one.
2. From every positive integer, $P_M$ gets in finitely many steps, possibly none, to a number to which no fraction applies, or to a number $wc$ with the code $c$ of some configuration and some $w$ as above.
3. $P_M$ halts on the code of a configuration $C$ if and only if $M$ halts from $C$. And $P_M$ halts on every positive integer if and only if $M$ halts from every configuration with finitely many symbols $1$ on the tape.

In item 3 the configurations have any state and any position of the head, and they need not be reachable from an input. A transition of $M$ may keep the state.

## Depends on

- [The Fractran program of a Turing machine](fractran-program-of-a-turing-machine.md)
- [Halting from a configuration](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-from.md), here with a missing entry of the table as the condition for halting

## Proof depends on

- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md) (Mathlib's `Nat.factorization_mul` for natural numbers), for the number of control primes and for the factor $w$

## Expansion

Compare item 1 with the simulation of one transition in the article cited below, and item 3 with its treatment of the numbers that are not codes.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity", in *Automated Deduction – CADE-22*, Lecture Notes in Computer Science 5663, Springer, 2009, pp. 371–387, doi:10.1007/978-3-642-02959-2_28, in the numbering of arXiv:0903.4366v3, Section 2, Lemma 2.8: background, for the simulation of one transition by a Fractran program.
- The statement for the program above and its proof are derived here.
