# Krajíček–Pudlák–Takeuti collapse theorem

As stated in the sources cited below (not read; unverified): if the bounded arithmetic fragments $T^i_2$ and $S^{i+1}_2$ coincide for some $i \ge 1$ (or $\mathrm{PV}_1 = S^1_2$ for $i = 0$), then $\Sigma^p_{i+2} = \Pi^p_{i+2}$ and the polynomial hierarchy collapses; in particular, if $S_2$ is finitely axiomatizable, then $\mathrm{PH}$ collapses.

Let $i \ge 1$ be an integer (for $i = 0$, take $\mathrm{PV}_1$ in place of $T^0_2$ and $S^1_2(\mathrm{PV})$ in place of $S^1_2$).

**Theorem (Krajíček–Pudlák–Takeuti).**

1. As stated in the sources cited below (not read; unverified): if $T^i_2 = S^{i+1}_2$ (equivalently $T^i_2 \vdash \Sigma^b_{i+1}\text{-}\mathrm{PIND}$), then $\Sigma^p_{i+2} = \Pi^p_{i+2}$; this would collapse the polynomial hierarchy to the $(i+2)$-nd level, $\mathrm{PH} = \Sigma^p_{i+2}$.
2. Because each $S^i_2$ and $T^i_2$ ($i \ge 1$) is finitely axiomatizable and $S_2 = \bigcup_{i \ge 1} T^i_2$, if $S_2$ is finitely axiomatizable, then $T^i_2 = S^{i+1}_2$ for some $i \ge 1$, and therefore the polynomial hierarchy collapses.

## Depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [Buss's theory $S_2$](../bounded-arithmetic-correspondences/buss-s2.md)
- [The bounded formula classes $\Sigma^b_i$](../bounded-arithmetic-correspondences/buss-sigma-b.md)
- [Polynomial induction in bounded arithmetic (PIND)](../bounded-arithmetic-correspondences/buss-pind.md)
- [Bounded quantifier hierarchy and the polynomial hierarchy](bounded-quantifier-hierarchy-and-ph.md)
- [The KPT witnessing theorem](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/bounded-arithmetic-and-witnessing/kpt-witnessing-theorem.md)

## Proof depends on

- [The KPT witnessing theorem](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/bounded-arithmetic-and-witnessing/kpt-witnessing-theorem.md)
- [Buss's conservation theorem for S^{i+1}_2 over T^i_2](buss-conservation-s2-over-t2.md)
- [Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md)

## Sources

- J. Krajíček, P. Pudlák, and G. Takeuti, "Bounded arithmetic and the polynomial hierarchy", *Annals of Pure and Applied Logic* 52(1–2):143–153, 1991, [doi:10.1016/0168-0072(91)90043-L](https://doi.org/10.1016/0168-0072(91)90043-L) (Theorem 1 and Corollary 2: $T^i_2 = S^{i+1}_2 \implies \Sigma^p_{i+2} = \Pi^p_{i+2}$ and collapse of $\mathrm{PH}$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 10.2, Theorem 10.2.4).
