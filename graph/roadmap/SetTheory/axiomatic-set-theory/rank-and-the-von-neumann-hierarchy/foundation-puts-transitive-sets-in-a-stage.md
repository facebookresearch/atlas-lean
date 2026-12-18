# In ZF without Foundation, Foundation puts every transitive set inside a stage

Work in ZF without Foundation, with the stages $V_\alpha$ of the cumulative hierarchy. ZF without
Foundation proves: if the axiom of Foundation holds, then for every transitive set $A$ there is an
ordinal $\alpha$ with $A \subseteq V_\alpha$.

Proof sketch: let $D$ be the set of the members of $A$ included in no stage. If $D$ is empty, each member $x$ of $A$ has a least $\delta_x$ with $x \subseteq V_{\delta_x}$, and the least ordinal above all these $\delta_x$, which exists by replacement, gives a stage including $A$. If $D$ were nonempty, Foundation would give $B \in D$ with no member in $D$; as $A$ is transitive, every member of $B$ lies in $A \setminus D$, so the same construction gives a stage including $B$, a contradiction.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)

## Proof depends on

- [In ZF without Foundation, the stages of the cumulative hierarchy are transitive and cumulative](stages-of-the-cumulative-hierarchy-are-transitive-and-cumulative.md), for $x \subseteq V_\delta$ with $\delta < \alpha$ giving $x \in V_\alpha$
- In ZF without Foundation: every set of ordinals has a least strict upper bound (by replacement and union), and every nonempty class of ordinals has a least member.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.4, Lemma 11.12 (if $A$ is transitive, then $A \subseteq V_\alpha$ for some $\alpha$), p. 157, proved in ZF⁻ from Foundation with Lemma 11.7 and the least strict upper bound of Definition 10.32. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
