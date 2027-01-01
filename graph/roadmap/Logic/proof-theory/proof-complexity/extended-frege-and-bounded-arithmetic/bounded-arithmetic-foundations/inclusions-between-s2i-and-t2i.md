# Hierarchy inclusions between S^i_2 and T^i_2

Buss's bounded arithmetic fragments form an interleaved ascending chain $S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq T^2_2 \subseteq \dots \subseteq S_2$, where every $T^i_2$ proves $S^i_2$ and every $S^{i+1}_2$ proves $T^i_2$ for $i \ge 1$.

For each integer $i \ge 0$, let $S^i_2 = \mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{PIND}$ and $T^i_2 = \mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{IND}$, and let $S_2 = \bigcup_{i \ge 1} S^i_2$ and $T_2 = \bigcup_{i \ge 1} T^i_2$.

**Theorem (Buss).** For every integer $i \ge 1$:

1. $T^i_2 \vdash S^i_2$ (every theorem of $S^i_2$ is provable in $T^i_2$).
2. $S^{i+1}_2 \vdash T^i_2$ (every theorem of $T^i_2$ is provable in $S^{i+1}_2$).
3. Consequently,

$$
S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq T^2_2 \subseteq \cdots \subseteq S_2 = T_2,
$$

and for every $i \ge 1$, each fragment $S^i_2$ and $T^i_2$ is finitely axiomatizable.

## Depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [Buss's theory $S_2$](../bounded-arithmetic-correspondences/buss-s2.md)
- [Buss's theory $T_2$](../bounded-arithmetic-correspondences/buss-t2.md)
- [Equivalence of PIND and LIND over BASIC](equivalence-of-pind-and-lind.md)

## Proof depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [Buss's theory $S_2$](../bounded-arithmetic-correspondences/buss-s2.md)
- [Buss's theory $T_2$](../bounded-arithmetic-correspondences/buss-t2.md)
- [Equivalence of PIND and LIND over BASIC](equivalence-of-pind-and-lind.md)

## Sources

- S. R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986 (Chapter 2, Theorem 2.7: $S^i_2 \subseteq T^i_2 \subseteq S^{i+1}_2$).
- S. R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf) (Section 2, Theorem 3).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 5.2, Theorem 5.2.6).
