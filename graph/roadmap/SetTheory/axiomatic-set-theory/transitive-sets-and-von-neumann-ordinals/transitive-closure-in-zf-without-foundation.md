# Transitive closure of a set in ZF without Foundation

Work in ZF without Foundation. For a set $A$, define by recursion on the natural numbers
$\operatorname{cl}_0(A) = A$ and $\operatorname{cl}_{n+1}(A) = \bigcup \operatorname{cl}_n(A)$, and let the
**transitive closure** of $A$ be

$$
\operatorname{trcl}(A) = \bigcup_{n < \omega} \operatorname{cl}_n(A).
$$

ZF without Foundation proves that $\operatorname{trcl}(A)$ exists for every set $A$, that
$A \subseteq \operatorname{trcl}(A)$, and that $\operatorname{trcl}(A)$ is transitive: every member of a
member of $\operatorname{trcl}(A)$ is a member of $\operatorname{trcl}(A)$. Indeed, if $x \in b \in \operatorname{trcl}(A)$, then $b \in \operatorname{cl}_n(A)$ for some $n$, so $x \in \operatorname{cl}_{n+1}(A)$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

- In ZF without Foundation: recursion on the natural numbers, which the replacement schema turns into a function with domain $\omega$, and the union axiom.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.4, Definition 11.10 (the sets $\operatorname{cl}_n(A)$ and the transitive closure) and Proposition 11.11 ($A \subseteq \operatorname{trcl}(A)$ and $\operatorname{trcl}(A)$ is transitive), p. 156, in ZF⁻, ZF without Foundation (Definition 10.25, p. 145). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
