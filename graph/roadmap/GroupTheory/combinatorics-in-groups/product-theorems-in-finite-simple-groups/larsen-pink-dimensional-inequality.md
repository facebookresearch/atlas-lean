# Larsen–Pink dimensional non-concentration inequality for symmetric subsets

For an algebraic group $\mathbf{G}$ of bounded complexity $M$ and positive dimension over an algebraically closed field and a symmetric subset $A \subseteq \mathbf{G}$, either $\mathbf{G}$ has a bounded-complexity normal subgroup, $A$ lies in a proper subvariety, or $|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}$.

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$ and positive dimension $\dim \mathbf{G} \ge 1$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A = A^{-1}$). Then at least one of the following three alternatives holds:

1. $\mathbf{G}$ contains a proper normal algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension;
2. $A$ is contained in a proper Zariski-closed subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$; or
3. There exists a constant $C = O_M(1)$ (depending only on $M$) such that for every Zariski-closed subvariety $V \subseteq \mathbf{G}$ of complexity at most $M$,

$$|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}.$$

When $A$ is a sufficiently Zariski-dense $K$-approximate subgroup of an almost simple algebraic group $\mathbf{G}$, $|A^C| \le K^{C - 1} |A|$, giving the non-concentration bound $|A \cap V| \le C K^{O_M(1)} |A|^{\dim V / \dim \mathbf{G}}$.

## Depends on

None.

## Proof depends on

- [Escape from proper algebraic subvarieties in algebraic groups](escape-from-subvarieties-lemma.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)

## Expansion

Decompose Breuillard–Green–Tao (2011, Section 4) into: (1) algebraic-geometry complexity bounds (Bézout's theorem) controlling degrees and component counts of intersections and conjugates $g V g^{-1} \cap W$, (2) the product-conjugation phenomenon for varieties (BGT Lemma 3.12), (3) the inductive step (BGT Lemma 4.2) replacing a pair $(V^-, V^+)$ with simpler subvarieties satisfying $|A \cap V^-|\,|A \cap V^+| \le 4 |A^4 \cap \tilde{V}^-|\,|A^4 \cap \tilde{V}^+|$, and (4) termination of the induction in $O_M(1)$ steps yielding $|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}$.

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Theorem 4.1, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
- M. J. Larsen and R. Pink, *Finite subgroups of algebraic groups*, J. Amer. Math. Soc. 24(4) (2011), 1105–1158, Theorem 4.2, [DOI: 10.1090/s0894-0347-2011-00695-4](https://doi.org/10.1090/s0894-0347-2011-00695-4).
- L. Pyber and E. Szabó, *Growth in finite simple groups of Lie type*, J. Amer. Math. Soc. 29(1) (2016), 95–146, Theorem 40, [DOI: 10.1090/s0894-0347-2014-00821-3](https://doi.org/10.1090/s0894-0347-2014-00821-3).
