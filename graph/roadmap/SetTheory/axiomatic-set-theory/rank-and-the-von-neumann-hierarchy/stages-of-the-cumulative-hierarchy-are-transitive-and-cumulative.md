# In ZF without Foundation, the stages of the cumulative hierarchy are transitive and cumulative

Work in ZF without Foundation, with the stages $V_\alpha = \bigcup_{\beta < \alpha} \mathcal{P}(V_\beta)$ of the cumulative hierarchy. ZF without Foundation proves, for all ordinals $\alpha$ and $\gamma$:

1. $V_\alpha$ is transitive: every member of a member of $V_\alpha$ is a member of $V_\alpha$;
2. every subset of a member of $V_\alpha$ is a member of $V_\alpha$;
3. if $\gamma \in \alpha$, then $V_\gamma \in V_\alpha$ and $V_\gamma \subseteq V_\alpha$.

In particular $V_{\alpha + 1} = \mathcal{P}(V_\alpha)$, and $V_\lambda = \bigcup_{\gamma < \lambda} V_\gamma$ for a limit ordinal $\lambda$, so these are the stages defined by $V_0 = \varnothing$, $V_{\alpha+1} = \mathcal{P}(V_\alpha)$ and unions at limits.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)

## Proof depends on

- In ZF without Foundation: transfinite induction on the ordinals, proving the three items simultaneously.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.1, Definition 11.1 (the stages by $V_\varnothing = \varnothing$, $V_{\alpha^+} = \wp(V_\alpha)$ and unions at limits), p. 150, and §11.3, Definition 11.6 (potent sets) and Lemma 11.7 (each stage is transitive and potent, and $\gamma \in \alpha$ gives $V_\gamma \in V_\alpha$), p. 154, by simultaneous transfinite induction in ZF⁻, ZF without Foundation. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
