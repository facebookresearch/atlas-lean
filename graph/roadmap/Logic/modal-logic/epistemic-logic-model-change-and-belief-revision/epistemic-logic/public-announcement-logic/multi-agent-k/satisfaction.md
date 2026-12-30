# Satisfaction in the basic modal fragment

Let $A$ be a finite nonempty set of agents and $P$ a nonempty set of propositional letters. In an [epistemic model](../../model.md) $M$, let $W$ be the nonempty set of worlds, $R_a$ the binary relation on $W$ for $a\in A$, and $V(w)$ the set of letters true at $w\in W$. No condition is imposed on the relations.

For the [basic modal fragment](../pal-formulas.md), define truth at a world by recursion. For $p\in P$, $a\in A$ and formulas $F,G$:

$$
\begin{aligned}
M,w\models p &\iff p\in V(w),\\
M,w\models\neg F &\iff M,w\not\models F,\\
M,w\models F\land G &\iff M,w\models F\text{ and }M,w\models G,\\
M,w\models K_a F &\iff \text{for every }v\in W\text{ with }wR_av,\ M,v\models F.
\end{aligned}
$$

The last clause is vacuously true if $w$ has no $R_a$-successor.

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](../pal-formulas.md)
- [Epistemic models](../../model.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, J. Y. Halpern, W. van der Hoek and B. Kooi, [*An Introduction to Logics of Knowledge and Belief*](https://arxiv.org/abs/1503.00806v1), in *Handbook of Epistemic Logic*, College Publications, 2015, Definition 1.1 (p. 7) and Definitions 1.4–1.5 (pp. 10–11).
- J. Y. Halpern and Y. Moses, [*A guide to completeness and complexity for modal logics of knowledge and belief*](https://www.cs.cornell.edu/home/halpern/papers/guide.pdf), *Artificial Intelligence* 54 (1992), authors' version of October 2, 1996, §2.2 (pp. 4–5, satisfaction and the world $t$ in Figure 1 with no successors).
