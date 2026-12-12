# Synchronizing two finite transducers on at most one shared variable

Let $T_1(\bar x)$ and $T_2(\bar y)$ be constraints represented by finite multi-tape transducers on finite words, with one track for each variable in each list. A transition reads a letter or the empty word on each tape. Suppose the lists of distinct variables have at most one variable in common.

If $x_i=y_j$ is the common variable, synchronizing the two transducers on these tracks gives a transducer on $\bar x$ followed by the variables of $\bar y$ other than $y_j$. If the lists are disjoint, the product has all the tracks and the runs need not synchronize on a common word. In both cases, the resulting constraint is equivalent to $T_1(\bar x)\wedge T_2(\bar y)$: an assignment to the combined tracks is accepted exactly when each transducer accepts its own tuple.

## Depends on

- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, [“Chain-free string constraints”](https://doi.org/10.1007/978-3-030-31784-3_16), ATVA 2019, pp. 277–293, [extended report](https://arxiv.org/abs/2307.03970v1), §8, “Transducer constraints”.
