# The non-guessing restriction in the equivalence problem

For two residual nominal automata over the same orbit-finite alphabet, the equivalence problem asks
whether they accept the same finite words. The restricted problem takes both automata to be
**non-guessing**: each initial state has empty support, and on each transition $q\xrightarrow{a}q'$
we have $\operatorname{supp}(q')\subseteq\operatorname{supp}(q)\cup\operatorname{supp}(a)$.

## Remarks

The source's claims beyond the statement above. Moerman and Sammartino write after Proposition 5.4
(p. 29:18): “These results also hold for the subclass of non-guessing automata, as the constructions
do not introduce any guessing and universality for non-guessing nondeterministic nominal
automata is undecidable.”

## Expansion

To establish the restricted lower bound, give a sourced reduction from universality of non-guessing
nondeterministic nominal automata to equivalence of two residual automata that satisfy **both**
non-guessing conditions. Account for the initial states as well as the transitions, and identify the
accepted languages used in the comparison.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nondeterministic nominal automata, including the non-guessing inputs](universality-lower-bound.md)

## Sources

- Joshua Moerman and Matteo Sammartino, [“Residuality and learning for nondeterministic nominal automata”](https://arxiv.org/pdf/1910.11666v7), *Logical Methods in Computer Science* 18(1):29 (2022), Definition 2.7, p. 29:6; Construction 5.2, p. 29:16; remark following Proposition 5.4, p. 29:18.
