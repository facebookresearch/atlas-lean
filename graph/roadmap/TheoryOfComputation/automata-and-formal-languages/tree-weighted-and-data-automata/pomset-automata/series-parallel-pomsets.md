# Series-parallel pomsets

Fix an alphabet $\Sigma$. The empty [pomset](pomsets.md) is denoted by $1$; for $a\in\Sigma$,
$a$ denotes a pomset with one event labeled $a$. To compose $U$ and $V$, use disjoint copies
of their events, keeping their labels and internal orders. The sequential product $U\cdot V$
orders every event of $U$ before every event of $V$. The parallel product $U\parallel V$
leaves events from different copies incomparable.

The **series-parallel pomsets** are the least set of pomsets that contains $1$ and every
one-event pomset and is closed under both products. This defines membership for pomsets
up to labeled order isomorphism; different product expressions can represent the same pomset.

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, [On series-parallel pomset languages: rationality, context-freeness and automata](https://arxiv.org/abs/1812.03058v2), *J. Log. Algebr. Methods Program.* 103 (2019), 130–153, version 2, Definitions 2.2–2.3.
