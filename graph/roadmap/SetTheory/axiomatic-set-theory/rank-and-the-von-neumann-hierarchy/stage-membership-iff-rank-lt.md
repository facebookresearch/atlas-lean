# Membership in a stage of the cumulative hierarchy is characterized by ordinal rank

Work in Zermelo-Fraenkel set theory (ZF), with the [cumulative hierarchy](cumulative-hierarchy.md) $(V_\alpha)_{\alpha \in \mathrm{On}}$ and [ordinal rank](rank-in-the-cumulative-hierarchy.md) $\operatorname{rank}$ on $V = \bigcup_{\alpha \in \mathrm{On}} V_\alpha$. For every von Neumann ordinal $\alpha$ and every set $x \in V$,

$$x \in V_\alpha \iff \operatorname{rank}(x) < \alpha$$

(equivalently, $V_\alpha = \{x : \operatorname{rank}(x) < \alpha\}$, where $\beta < \alpha$ denotes $\beta \in \alpha$ on ordinals).

## Remarks

The source's claims beyond the statement above. Button states the identity as $V_\alpha = \{x : \operatorname{rank}(x) \in \alpha\}$ (§11.6, Proposition 11.17, p. 159), and Monk states it as $V_\alpha = \{y : \operatorname{rank}(y) < \alpha\}$ (Chapter 12, Theorem 12.7(i), pp. 175-176). For Mathlib's quotient model `ZFSet` at a fixed universe level, pinned Mathlib states the corresponding characterization as `ZFSet.mem_vonNeumann` ([Membership in a von Neumann stage is characterized by ordinal rank](mem-von-neumann-iff-rank-lt.md)).

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)
- [Ordinal rank in the cumulative hierarchy](rank-in-the-cumulative-hierarchy.md)

## Proof depends on

- [Stages of the cumulative hierarchy are transitive and increasing](stages-transitive-and-increasing.md), giving transitivity and monotonicity of the stages $V_\alpha$ (Button, §11.3, Lemma 11.7, p. 154; Monk, Chapter 12, Theorem 12.4, p. 173).
- [In ZF, transfinite induction and minimal elements for von Neumann ordinals](../transitive-sets-and-von-neumann-ordinals/zf-ordinals-transfinite-induction.md), used for the induction showing $x \in V_\alpha \implies \operatorname{rank}(x) < \alpha$ (Button, §11.6, proof of Proposition 11.17, p. 159; Monk, Chapter 12, proof of Theorem 12.7(i), pp. 175-176).

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Proposition 11.17, p. 159, <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, Theorem 12.7(i), pp. 175-176, <https://euclid.colorado.edu/~monkd/full.pdf>.
