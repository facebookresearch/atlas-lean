# Finite axiomatizability of S_2 (open problem)

Is Buss's theory $S_2 = \bigcup_{i \ge 1} S^i_2$ finitely axiomatizable? Equivalently, is $I\Delta_0 + \Omega_1$ finitely axiomatizable? Here $S^i_2$ and $T^i_2$ are the theories of [polynomial induction](../bounded-arithmetic-correspondences/buss-s2i.md) and of [ordinary induction](../bounded-arithmetic-correspondences/buss-t2i.md) for $\Sigma^b_i$ formulas, and [$S_2$](../bounded-arithmetic-correspondences/buss-s2.md) is the union of the $S^i_2$.

What frames the question:

- Each $S^i_2$ and each $T^i_2$ with $i \ge 1$ is finitely axiomatizable ([Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md), item 3), so $S_2$ is finitely axiomatizable if and only if the chain $S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq \cdots$ collapses: see [Strictness of the unrelativized bounded arithmetic hierarchy (open problem)](strictness-of-the-bounded-arithmetic-hierarchy-open-problem.md).
- $S_2$ is finitely axiomatizable if and only if $S_2$ proves that the polynomial hierarchy collapses ([Buss–Zambella provable PH collapse and Krajíček's theorem for S^i_2 = T^i_2](buss-zambella-collapse-and-s2i-vs-t2i.md), item 2).
- If $S_2$ is finitely axiomatizable, then the polynomial hierarchy collapses ([Krajíček–Pudlák–Takeuti collapse theorem](krajicek-pudlak-takeuti-collapse-theorem.md), item 2). So a proof that the polynomial hierarchy is infinite would answer the question negatively.
- The relativized theory $S_2(\alpha)$ is not finitely axiomatizable ([Relativized separation of the bounded arithmetic hierarchy](relativized-separation-of-bounded-arithmetic-hierarchy.md), item 3).

**Status (1995).** Buss (1995, Section 1) records the question as open. This page asserts neither answer.

## Remarks

The source's claims beyond the statement above. Buss explains why he does not expect current techniques to show that finite axiomatizability of $S_2$ is equivalent to the collapse of the polynomial hierarchy itself: that collapse is a $\Sigma^0_2$ condition, while finite axiomatizability of $S_2$ is equivalent to the $\Sigma^0_1$ condition that $S_2$ proves the collapse, and, in view of the history of the P versus NP problem, even showing that the collapse is equivalent to some natural $\Sigma^0_1$ condition appears difficult (Buss 1995, Section 1).

## Depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [Buss's theory $S_2$](../bounded-arithmetic-correspondences/buss-s2.md)

## Proof depends on

None.

## Sources

- S. R. Buss, "Relating the bounded arithmetic and polynomial time hierarchies", *Annals of Pure and Applied Logic* 75(1–2):67–77, 1995, [doi:10.1016/0168-0072(94)00057-A](https://doi.org/10.1016/0168-0072(94)00057-A), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf) (Abstract and Section 1: the hierarchy collapses if and only if $S_2$ is finitely axiomatized, which is equivalent to finite axiomatizability of $I\Delta_0 + \Omega_1$, credited there to Parikh and to Wilkie and Paris; finite axiomatizability of $S_2$ is equivalent to $S_2$ proving that the polynomial hierarchy collapses; the discussion of the $\Sigma^0_2$ and $\Sigma^0_1$ conditions).
