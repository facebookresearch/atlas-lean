# Buss's conservation theorem for S^{i+1}_2 over T^i_2

For every integer $i \ge 1$, the theory $S^{i+1}_2$ is $\forall \exists \Sigma^b_{i+1}$-conservative (in particular $\forall \Sigma^b_{i+1}$-conservative) over $T^i_2$, and consequently $T^i_2$ proves $\Delta^b_{i+1}$-induction.

Let $i \ge 1$ be an integer, and let $\forall \exists \Sigma^b_{i+1}$ denote the class of prenex sentences of the form $\forall \bar{x}\, \exists \bar{y}\, \varphi(\bar{x}, \bar{y})$ where $\varphi \in \Sigma^b_{i+1}$ (with bounded quantifiers inside $\varphi$ and unbounded outer quantifiers $\forall \bar{x}\, \exists \bar{y}$).

**Theorem (Buss).** For every integer $i \ge 1$:

1. $S^{i+1}_2$ is $\forall \exists \Sigma^b_{i+1}$-conservative over $T^i_2$: for every $\Sigma^b_{i+1}$-formula $\varphi(\bar{x}, \bar{y})$, if $S^{i+1}_2 \vdash \forall \bar{x}\, \exists \bar{y}\, \varphi(\bar{x}, \bar{y})$, then $T^i_2 \vdash \forall \bar{x}\, \exists \bar{y}\, \varphi(\bar{x}, \bar{y})$.
2. In particular, $S^{i+1}_2$ is $\forall \Sigma^b_{i+1}$-conservative over $T^i_2$, so $T^i_2$ and $S^{i+1}_2$ have the same $\Sigma^b_{i+1}$-definable functions (namely $\Box^p_{i+1} = \mathrm{FP}^{\Sigma^p_i}$).
3. Moreover, $T^i_2$ proves $\Delta^b_{i+1}\text{-}\mathrm{IND}$ (induction for predicates provably both $\Sigma^b_{i+1}$ and $\Pi^b_{i+1}$ in $T^i_2$), and $S^i_2$ proves strong $\Sigma^b_i$-replacement and $(\Sigma^b_{i+1} \cap \Pi^b_{i+1})\text{-}\mathrm{PIND}$.

## Depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [The bounded formula classes $\Sigma^b_i$](../bounded-arithmetic-correspondences/buss-sigma-b.md)
- [The bounded formula classes $\Pi^b_i$](../bounded-arithmetic-correspondences/buss-pi-b.md)
- [Ordinary induction in bounded arithmetic (IND)](../bounded-arithmetic-correspondences/buss-ind.md)
- [Polynomial induction in bounded arithmetic (PIND)](../bounded-arithmetic-correspondences/buss-pind.md)
- [Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md)

## Proof depends on

- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md)
- [Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md)
- [Parikh's theorem for bounded arithmetic](parikh-theorem-for-bounded-arithmetic.md)

## Sources

- S. R. Buss, "Axiomatizations and conservation results for fragments of bounded arithmetic", in *Logic and Computation*, Contemporary Mathematics 106, AMS, 1990, pp. 57–84, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAaxioms/camera.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAaxioms/camera.pdf) (Abstract and Section 4: $\forall \exists \Sigma^b_{i+1}$-conservativity of $S^{i+1}_2$ over $T^i_2$ and $\Delta^b_{i+1}$-IND in $T^i_2$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 7.2, Theorem 7.2.3).
