# Knast's characterization of dot-depth one

A regular language of nonempty words has dot-depth at most one exactly when its syntactic semigroup satisfies Knast's identity, so membership in dot-depth one is decidable.

**Theorem (Knast, 1983).** Over a finite alphabet $\Sigma$, languages are subsets of $\Sigma^{+}$ and complements are taken in $\Sigma^{+}$. In Brzozowski's hierarchy, *dot-depth zero* consists of the finite and the cofinite subsets of $\Sigma^{+}$, and *dot-depth at most one* is the Boolean closure of the products $L_1 L_2 \cdots L_r$ ($r \ge 1$) of languages of dot-depth zero. Equivalently, the languages of dot-depth at most one are the finite Boolean combinations of the languages $(u_0 \Sigma^{+} u_1 \Sigma^{+} \cdots \Sigma^{+} u_k) \cap \Sigma^{+}$ with $k \ge 0$ and $u_0, \dots, u_k \in \Sigma^{\ast}$. Using $\Sigma^{+}$ rather than $\Sigma^{\ast}$ in the gaps gives the same Boolean closure: $u \Sigma^{\ast} v = u \Sigma^{+} v \cup \{uv\}$, where $\{uv\}$ is the case $k = 0$, and $u \Sigma^{+} v = \bigcup_{a \in \Sigma} u a \Sigma^{\ast} v$ is a finite union. For a finite semigroup $S$ and $x \in S$ let $x^{\omega}$ be the idempotent power of $x$. A regular language $L \subseteq \Sigma^{+}$ has dot-depth at most one if and only if its syntactic semigroup $S$ satisfies, for all idempotents $e, f \in S$ and all $x, y, u, v \in S$,

$$
(exfy)^{\omega}\, exfve\, (ufve)^{\omega} = (exfy)^{\omega}\, e\, (ufve)^{\omega}.
$$

## Expansion

The variety of finite semigroups defined by Knast's identity corresponds, via Eilenberg's theorem for semigroups, to a variety of languages; one shows it coincides with dot-depth one. That generalized definite and locally testable building blocks satisfy the identity is a direct calculation. For the converse, Knast associates with $S$ a finite category (the kernel of the syntactic morphism relative to idempotents) and proves that the identity implies that the category divides a product of categories recognizing piecewise-testable-like conditions over factors, from which a Boolean combination of languages $u_0\Sigma^{+}u_1\cdots\Sigma^{+}u_k$ is extracted. Straubing's delay theorem and the wreath product principle give the connection with the Straubing–Thérien hierarchy.

Key unstated prerequisites needed before this node is ready for formalization:

- The Brzozowski dot-depth hierarchy of star-free languages
- Eilenberg's variety theorem for semigroups and languages of nonempty words
- Finite categories and Straubing's delay theorem

## Depends on

- [The Straubing–Thérien hierarchy is strict](../varieties-and-algebraic-characterizations/the-straubing-therien-hierarchy-is-infinite.md)
- [Eilenberg's variety theorem](../varieties-and-algebraic-characterizations/eilenberg-s-variety-theorem.md)
- [Syntactic monoid](../syntactic-monoid/syntactic-monoid.md)

## Proof depends on

- [The Straubing–Thérien hierarchy is strict](../varieties-and-algebraic-characterizations/the-straubing-therien-hierarchy-is-infinite.md)
- [Eilenberg's variety theorem](../varieties-and-algebraic-characterizations/eilenberg-s-variety-theorem.md)
- [Syntactic monoid](../syntactic-monoid/syntactic-monoid.md)

## Sources

- R. Knast, "A semigroup characterization of dot-depth one languages", *RAIRO Informatique Théorique* 17 (1983), 321–330, [https://doi.org/10.1051/ita/1983170403211](https://doi.org/10.1051/ita/1983170403211) (main theorem).
