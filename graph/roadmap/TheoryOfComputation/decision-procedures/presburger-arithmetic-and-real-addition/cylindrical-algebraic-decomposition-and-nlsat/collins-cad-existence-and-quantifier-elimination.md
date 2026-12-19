# Collins's CAD algorithm and quantifier elimination for real closed fields

For every finite polynomial set $P \subset \mathbb{R}[x_1, \dots, x_k]$ of $s$ polynomials of degree at most $d$, Collins's CAD algorithm constructs a $P$-sign-invariant CAD in arithmetic complexity $(s d)^{2^{O(k)}}$ and eliminates quantifiers over real closed fields in doubly-exponential arithmetic complexity.

Let $k \ge 1$ and let $P \subset \mathbb{R}[x_1, \dots, x_k]$ be a finite set of $s = |P|$ polynomials of degree at most $d = \max_{p \in P} \deg(p)$ with coefficients generating an ordered domain $D \subseteq \mathbb{R}$.

**Theorem (Collins; Basu, Section 2.1, Theorem 2.4, and Section 2.2.2).**

1. *Existence and arithmetic complexity of CAD:* There exists a cylindrical algebraic decomposition of $\mathbb{R}^k$ adapted to $P$ (constructed by iterating Collins's projection down to $\mathbb{R}^1$ and lifting sample points whose coordinates belong to a real algebraic extension of the coefficient ring $D$ — in particular, real algebraic numbers over $\mathbb{Q}$ when $P \subset \mathbb{Q}[x_1, \dots, x_k]$ or $\mathbb{Z}[x_1, \dots, x_k]$; Basu, Section 2.2.2; Ábrahám et al. 2021, Section 2.2), computable in arithmetic complexity $(s d)^{2^{O(k)}}$.
2. *Quantifier elimination for real closed fields:* Let $P = \{P_1, \dots, P_s\} \subset \mathbb{R}[X_1, \dots, X_k, Y_1, \dots, Y_\ell]$ be a finite set of polynomials of degree at most $d$ in $k + \ell$ variables, and let $\Phi(Y_1, \dots, Y_\ell) = (Q_\omega X^{[\omega]}) \cdots (Q_1 X^{[1]})\, F(P_1, \dots, P_s)$ be a first-order $(P, \Pi)$-formula with $\ell$ free variables $Y = (Y_1, \dots, Y_\ell)$ and $k = \sum_{j=1}^\omega k_j$ quantified variables partitioned into blocks $X^{[\omega]}, \dots, X^{[1]}$ ($Q_j \in \{\forall, \exists\}$). Choosing a CAD of $\mathbb{R}^{k+\ell}$ adapted to $P$ in which the free coordinates $Y_1, \dots, Y_\ell$ lie at the base (levels $1, \dots, \ell$) and the quantified blocks are projected in reverse prefix order from the innermost block $X^{[1]}$ down to the outermost block $X^{[\omega]}$, the semialgebraic subset of $\mathbb{R}^\ell$ defined by $\Phi(Y)$ is a union of cells of the induced CAD of $\mathbb{R}^\ell$, yielding an effective quantifier-elimination and decision procedure of arithmetic complexity $(s d)^{2^{O(k+\ell)}}$.

## Depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Proof depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)

## Sources

- S. Basu, "Algorithms in real algebraic geometry: a survey", in *Real Algebraic Geometry*, Panoramas et Synthèses 51, SMF, 2017, author's copy [https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf](https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf) (Section 2.1, Section 2.1.2 Theorem 2.4, and Section 2.2.2: $(P, \Pi)$-formulas in $k + \ell$ variables, existence of adapted CAD, $(s d)^{2^{O(k)}}$ / $(s d)^{2^{O(k+\ell)}}$ arithmetic complexity bounds, and sample points algebraic over the coefficient domain $D$).
- E. Ábrahám, J. H. Davenport, M. England, and G. Kremer, "Deciding the consistency of non-linear real arithmetic constraints with a conflict driven search using cylindrical algebraic coverings", *Journal of Logical and Algebraic Methods in Programming* 119:100633, 2021, [doi:10.1016/j.jlamp.2020.100633](https://doi.org/10.1016/j.jlamp.2020.100633), author's copy [https://gereon-kremer.de/static/2021-jlamp-coverings.pdf](https://gereon-kremer.de/static/2021-jlamp-coverings.pdf) (Section 2.2: projection-and-lifting CAD construction over $\mathbb{Q}[x_1, \dots, x_k]$ with real algebraic sample points).
- G. E. Collins, "Quantifier elimination for real closed fields by cylindrical algebraic decomposition", in *Automata Theory and Formal Languages*, LNCS 33, Springer, 1975, pp. 134–183, [doi:10.1007/3-540-07407-4_17](https://doi.org/10.1007/3-540-07407-4_17) (Sections 3–5: CAD algorithm and quantifier elimination).
