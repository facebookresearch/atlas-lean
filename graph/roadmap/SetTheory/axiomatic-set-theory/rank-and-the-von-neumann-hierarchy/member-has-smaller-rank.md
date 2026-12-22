# Every member of a set in the cumulative hierarchy has strictly smaller ordinal rank

Work in Zermelo-Fraenkel set theory (ZF), with the [cumulative hierarchy](cumulative-hierarchy.md) $(V_\alpha)_{\alpha \in \mathrm{On}}$ and [ordinal rank](rank-in-the-cumulative-hierarchy.md) $\operatorname{rank}$ on $V = \bigcup_{\alpha \in \mathrm{On}} V_\alpha$. For all sets $x, y \in V$, if $y \in x$, then

$$\operatorname{rank}(y) < \operatorname{rank}(x)$$

(that is, $\operatorname{rank}(y) \in \operatorname{rank}(x)$).

## Remarks

The source's claims beyond the statement above. Button states this as Proposition 11.18 (§11.6, p. 159) and proves it from $x \subseteq V_{\operatorname{rank}(x)}$ and Proposition 11.17; Monk states it as Theorem 12.7(ii) (Chapter 12, pp. 175-176). For Mathlib's quotient model `ZFSet` at a fixed universe level, pinned Mathlib states the corresponding fact as `ZFSet.rank_lt_of_mem` ([Every member of a ZF set has strictly smaller ordinal rank](rank-lt-of-mem.md)).

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)
- [Ordinal rank in the cumulative hierarchy](rank-in-the-cumulative-hierarchy.md)

## Proof depends on

- [Membership in a stage of the cumulative hierarchy is characterized by ordinal rank](stage-membership-iff-rank-lt.md), applied to $x \subseteq V_{\operatorname{rank}(x)}$ (Button, §11.6, proof of Proposition 11.18, p. 159; Monk, Chapter 12, proof of Theorem 12.7(ii), p. 176).

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Proposition 11.18, p. 159, <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, Theorem 12.7(ii), pp. 175-176, <https://euclid.colorado.edu/~monkd/full.pdf>.
