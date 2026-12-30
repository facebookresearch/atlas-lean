# Deciding bounded variability of MTL over discrete time

Interpret [MTL](metric-temporal-logic.md) over timed words on $\mathbb N$ with the pointwise semantics.

1. **Theorem (Furia and Spoletini).** The problem whether, for a given MTL formula $\varphi$ and given natural numbers $v$ and $V \ge 1$ in binary, every model of $\varphi$ has variability bounded by $v/V$, is EXPSPACE-complete.
2. Every timed word on $\mathbb N$ has variability bounded by $(x+1)/x$ for every integer $x \ge 1$. So over discrete time every MTL formula has a common bound for the variability of its models.

## Depends on

- [Metric temporal logic](metric-temporal-logic.md)

## Expansion

A good expansion first compares the statement with Section 5.2 of the paper of Furia and Spoletini, including the form of the bound in item 2, which depends on whether the windows in the definition of variability are closed. It then gives pages for:

- the EXPSPACE upper bound for satisfiability of MTL over discrete time;
- the EXPSPACE upper bound of Lemma 12 for $v$ given in binary, with a complete proof;
- an MTL formula, computed from $v$ and $V$, whose models are the timed words on $\mathbb N$ with variability bounded by $v/V$;
- the reduction of unsatisfiability to the bounded-variability problem.

## Sources

- C. A. Furia and P. Spoletini, *Bounded Variability of Metric Temporal Logic*, in 21st International Symposium on Temporal Representation and Reasoning (TIME 2014), IEEE, 2014, 155–163, <https://doi.org/10.1109/TIME.2014.18>, Section 5.2, Lemmas 11 and 12, in the numbering of arXiv:1306.2141v2 (not read; unverified), for item 1.

Item 2 is derived here.
