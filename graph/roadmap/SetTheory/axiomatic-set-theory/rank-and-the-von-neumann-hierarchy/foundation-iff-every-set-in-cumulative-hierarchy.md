# Foundation holds if and only if every set lies in the cumulative hierarchy

Work in ZF without Foundation, with the cumulative hierarchy $(V_\alpha)_{\alpha \in \mathrm{On}}$
and the class $V = \bigcup_{\alpha \in \mathrm{On}} V_\alpha$ defined there. Then ZF without
Foundation proves that the axiom of Foundation is equivalent to the sentence
$\forall x\,(x \in V)$, that is, $\forall x\ \exists \alpha \in \mathrm{On}\ (x \in V_\alpha)$.

Proof, in ZF without Foundation. Assume Foundation and let $x$ be a set. Its [transitive closure](../transitive-sets-and-von-neumann-ordinals/transitive-closure-in-zf-without-foundation.md) $\operatorname{trcl}(x)$ is a transitive set including $x$, so [Foundation puts it inside a stage](foundation-puts-transitive-sets-in-a-stage.md): there is an ordinal $\alpha$ with $x \subseteq \operatorname{trcl}(x) \subseteq V_\alpha$, and then $x \in \mathcal{P}(V_\alpha) \subseteq V_{\alpha + 1}$. Conversely, assume every set lies in $V$, and let $x$ be a nonempty set. Choose $y \in x$ of least [rank](rank-in-zf-without-foundation.md). If $z \in y$, then [the rank of $z$ is smaller than the rank of $y$](membership-lowers-rank-in-zf-without-foundation.md), so $z \notin x$; hence $y$ is a member of $x$ with no member in $x$, which is Foundation for $x$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)

## Proof depends on

- [The cumulative hierarchy in ZF](cumulative-hierarchy.md), for the stages and $\mathcal{P}(V_\alpha) \subseteq V_{\alpha+1}$
- [Transitive closure of a set in ZF without Foundation](../transitive-sets-and-von-neumann-ordinals/transitive-closure-in-zf-without-foundation.md), for the implication from Foundation
- [In ZF without Foundation, the stages of the cumulative hierarchy are transitive and cumulative](stages-of-the-cumulative-hierarchy-are-transitive-and-cumulative.md)
- [In ZF without Foundation, Foundation puts every transitive set inside a stage](foundation-puts-transitive-sets-in-a-stage.md), for the implication from Foundation
- [Rank of a set in ZF without Foundation](rank-in-zf-without-foundation.md), for the converse
- [In ZF without Foundation, membership lowers rank](membership-lowers-rank-in-zf-without-foundation.md), for the converse

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Exercise 1.11 (4),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.4, Theorem 11.13 (Regularity: every set is included in some stage, proved in ZF⁻, ZF without Foundation, from Foundation with Proposition 11.11 and Lemma 11.12), p. 157, and §11.6, Proposition 11.22 (ZF⁻ with Regularity proves Foundation, by choosing a member of least rank), p. 161. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
