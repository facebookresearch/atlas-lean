# Strictness of the unrelativized bounded arithmetic hierarchy (open problem)

Are Buss's theories $S^i_2$ and $T^i_2$ pairwise distinct? Precisely: for which integers $i \ge 1$ does $T^i_2$ prove a sentence that $S^i_2$ does not prove, and for which does $S^{i+1}_2$ prove a sentence that $T^i_2$ does not prove? Here $S^i_2$ and $T^i_2$ are the theories of [polynomial induction](../bounded-arithmetic-correspondences/buss-s2i.md) and of [ordinary induction](../bounded-arithmetic-correspondences/buss-t2i.md) for $\Sigma^b_i$ formulas, in Buss's language without extra predicate symbols.

What frames the question:

- The theories form the chain $T^0_2 \subseteq S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq T^2_2 \subseteq \cdots$, whose union is $S_2 = T_2$: see [Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md) for the chain from $S^1_2$ on, and Buss (1995, Section 1) for the inclusion $T^0_2 \subseteq S^1_2$.
- Each $S^i_2$ and each $T^i_2$ with $i \ge 1$ is finitely axiomatizable ([Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md), item 3), so the chain collapses, that is, one of its theories proves every theorem of $S_2$, if and only if $S_2$ is finitely axiomatizable: see [Finite axiomatizability of S_2 (open problem)](finite-axiomatizability-of-s2-open-problem.md).
- With a new unary predicate symbol $\alpha$, the relativized inclusions $S^i_2(\alpha) \subseteq T^i_2(\alpha) \subseteq S^{i+1}_2(\alpha)$ are strict for every $i \ge 1$ ([Relativized separation of the bounded arithmetic hierarchy](relativized-separation-of-bounded-arithmetic-hierarchy.md)).
- By the [Krajíček–Pudlák–Takeuti collapse theorem](krajicek-pudlak-takeuti-collapse-theorem.md), $T^i_2 = S^{i+1}_2$ for some $i \ge 1$ would give $\Sigma^p_{i+2} = \Pi^p_{i+2}$; so if the polynomial hierarchy does not collapse, then $T^i_2 \ne S^{i+1}_2$ for every $i \ge 1$. Whether $S^i_2 = T^i_2$ has a comparable consequence is [open](does-s2i-equal-t2i-imply-ph-collapse-open-problem.md).
- By [If S^1_2 = T^1_2, every PLS problem has a polynomial-time solution](s21-equals-t21-implies-pls-in-polynomial-time.md), a PLS problem with no polynomial-time solution would separate $S^1_2$ from $T^1_2$.

**Status (1997).** Buss (1995, Section 1) records that, apart from $S^0_2 \ne T^0_2$, it is not known whether these theories are distinct, and Buss (1997, Section 2.3) leaves open whether the inclusions from $S^1_2$ on are proper. This page asserts neither a separation nor a collapse.

## Remarks

The source's claims beyond the statement above. Further directions for partial results: characterizations of the provably total search problems of the higher fragments $T^i_2$, by Skelley and Thapen (2011) (not read; unverified), and forcing constructions over models of bounded arithmetic, in Krajíček's 2011 book (not read; unverified); Krajíček's 1995 book treats hierarchy collapse and separation problems in Chapter 10 (not read; unverified).

## Expansion

A good expansion:

- finds the locators in Skelley and Thapen (2011) and in Krajíček (2011), and the section of Chapter 10 in Krajíček (1995), cited below;
- gives a page to each partial result on the higher fragments $T^i_2$ that these works prove, with its locator.

## Depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [Buss's theory $S_2$](../bounded-arithmetic-correspondences/buss-s2.md)
- [Hierarchy inclusions between S^i_2 and T^i_2](inclusions-between-s2i-and-t2i.md)

## Proof depends on

None.

## Sources

- S. R. Buss, "Relating the bounded arithmetic and polynomial time hierarchies", *Annals of Pure and Applied Logic* 75(1–2):67–77, 1995, [doi:10.1016/0168-0072(94)00057-A](https://doi.org/10.1016/0168-0072(94)00057-A), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf) (Section 1: the chain of inclusions with union $S_2 = T_2$; apart from $S^0_2 \ne T^0_2$ it is not known whether the theories are distinct; $S^i_2$ and $T^i_2$ are finitely axiomatized for $i > 0$, so the hierarchy collapses if and only if $S_2$ is finitely axiomatized; the Krajíček–Pudlák–Takeuti consequence of $T^i_2 = S^{i+1}_2$).
- S. R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2.3, Theorem 3 and the open question that follows it, whether the inclusions $S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq T^2_2 \subseteq \cdots$ are proper).
- A. Skelley and N. Thapen, "The provably total search problems of bounded arithmetic", *Proceedings of the London Mathematical Society* 103(1):106–138, 2011, [doi:10.1112/plms/pdq044](https://doi.org/10.1112/plms/pdq044) (search-problem characterizations for the higher fragments $T^i_2$) (not read; unverified).
- J. Krajíček, *Forcing with Random Variables and Proof Complexity*, Cambridge University Press, 2011 (forcing constructions over models of bounded arithmetic) (not read; unverified).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Chapter 10: hierarchy collapse and separation problems) (not read; unverified).
