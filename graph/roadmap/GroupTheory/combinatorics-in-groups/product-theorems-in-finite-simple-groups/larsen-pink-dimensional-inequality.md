# Larsen–Pink dimensional non-concentration inequality for symmetric subsets

For an algebraic group $\mathbf{G}$ of bounded complexity $M$ and positive dimension over an algebraically closed field and a symmetric subset $A \subseteq \mathbf{G}$, either $\mathbf{G}$ has a bounded-complexity normal subgroup, $A$ lies in a proper subvariety, or $|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}$.

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$ and positive dimension $\dim \mathbf{G} \ge 1$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A = A^{-1}$). Then at least one of the following three alternatives holds:

1. $\mathbf{G}$ contains a proper normal algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension;
2. $A$ is contained in a proper Zariski-closed subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$; or
3. There exists a constant $C = O_M(1)$ (depending only on $M$) such that for every Zariski-closed subvariety $V \subseteq \mathbf{G}$ of complexity at most $M$,

$$|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}.$$

When $A$ is a sufficiently Zariski-dense $K$-approximate subgroup of an almost simple algebraic group $\mathbf{G}$, $|A^C| \le K^{C - 1} |A|$, giving the non-concentration bound $|A \cap V| \le C K^{O_M(1)} |A|^{\dim V / \dim \mathbf{G}}$.

## Depends on

- [Has Algebraic Group Complexity](has-algebraic-group-complexity.md)
- [Has Variety Complexity](has-variety-complexity.md)
- [Is Zariski Closed In](is-zariski-closed-in.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)

## Proof depends on

- [Escape from proper algebraic subvarieties in algebraic groups](escape-from-subvarieties-lemma.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)
- [Product-conjugation phenomenon for varieties](product-conjugation-phenomenon-for-varieties.md)
- [Larsen–Pink inductive step for symmetric subsets](larsen-pink-inductive-step.md)
- Breuillard–Green–Tao (2011, Section 3), Weak Bezout and the slicing lemma, with their proofs in the ultrafilter appendix.
- Breuillard–Green–Tao (2011, Section 4), the iteration of Lemma 4.2 in the proof of Theorem 4.1.
- Breuillard–Green–Tao (2011, Corollary 4.3), for the approximate-subgroup conclusion.

## Expansion

Complete the proof dependencies of Breuillard–Green–Tao (2011, Theorem 4.1) through Lemmas 3.12 and 4.2. The following source steps remain open:

- Section 3's definitions of $O_M(1)$-generic points and essential products, including the exceptional-subvariety, complexity and fibre-dimension properties used in Section 4.
- The ultrafilter-appendix proof of Lemma 3.12, the product-conjugation phenomenon.
- Section 3's Weak Bezout lemma: a zero-dimensional constructible set of complexity at most $M$ is finite of cardinality $O_M(1)$; its ultrafilter-appendix proof is required for the zero-dimensional endpoint.
- Section 3's slicing lemma and its ultrafilter-appendix proof, required for Case 2 of the proof of Lemma 4.2.
- The statement and proof of the composition lemma invoked in Case 1 of the proof of Lemma 4.2, and the source's counting steps in Cases 1, 2a and 2b.
- The middle of Section 4's iteration argument, applying Lemma 4.2 to $A^{4^i}$ for nonnegative integers $i$, and its termination after $O_M(1)$ steps, including the endpoint bounds and the complexity control through the ultrafilter appendix.
- The conventions needed for empty subsets, zero-dimensional subvarieties and product sets in these arguments.

The approximate-subgroup conclusion is Corollary 4.3 and is outside this expansion.

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Theorem 4.1, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
- M. J. Larsen and R. Pink, *Finite subgroups of algebraic groups*, J. Amer. Math. Soc. 24(4) (2011), 1105–1158, Theorem 4.2, [DOI: 10.1090/s0894-0347-2011-00695-4](https://doi.org/10.1090/s0894-0347-2011-00695-4).
- L. Pyber and E. Szabó, *Growth in finite simple groups of Lie type*, J. Amer. Math. Soc. 29(1) (2016), 95–146, Theorem 40, [DOI: 10.1090/s0894-0347-2014-00821-3](https://doi.org/10.1090/s0894-0347-2014-00821-3).
