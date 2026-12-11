# Collins's CAD algorithm and quantifier elimination for real closed fields

For every finite polynomial set $P \subset \mathbb{R}[x_1, \dots, x_k]$ of $s$ polynomials of degree at most $d$, Collins's CAD algorithm constructs a $P$-sign-invariant CAD in time $(s d)^{2^{O(k)}}$ and eliminates quantifiers over real closed fields in doubly-exponential time.

Let $k \ge 1$ and let $P \subset \mathbb{R}[x_1, \dots, x_k]$ (with coefficients in an ordered domain $D$, such as $\mathbb{Z}$ or $\mathbb{Q}$) be a finite set of $s = |P|$ polynomials of degree at most $d = \max_{p \in P} \deg(p)$.

**Theorem (Collins; Basu, Theorem 2.4).**

1. *Existence and complexity of CAD:* There exists a cylindrical algebraic decomposition of $\mathbb{R}^k$ adapted to $P$ (constructed by iterating Collins's projection down to $\mathbb{R}^1$ and lifting real algebraic sample points from level $1$ to level $k$), computable in arithmetic complexity $(s d)^{2^{O(k)}}$.
2. *Quantifier elimination for real closed fields:* Given a first-order $P$-formula $\Phi(Y_1, \dots, Y_\ell) = (Q_\omega X^{[\omega]}) \cdots (Q_1 X^{[1]})\, F(P_1, \dots, P_s)$ with $k$ quantified variables and $\ell$ free variables, choosing a CAD of $\mathbb{R}^{k+\ell}$ adapted to $P$ in which the free variables $Y_1, \dots, Y_\ell$ come first in the variable ordering, the semialgebraic subset of $\mathbb{R}^\ell$ defined by $\Phi$ is a union of cells of the induced CAD of $\mathbb{R}^\ell$, yielding an effective quantifier-elimination and decision procedure of complexity $(s d)^{2^{O(k+\ell)}}$.

## Depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Proof depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)

## Sources

- S. Basu, "Algorithms in real algebraic geometry: a survey", in *Real Algebraic Geometry*, Panoramas et Synthèses 51, SMF, 2017, author's copy [https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf](https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf) (Section 2.1.2, Theorem 2.4: existence of adapted CAD and $(s d)^{2^{O(k)}}$ / $(s d)^{2^{O(k+\ell)}}$ complexity bounds for CAD and quantifier elimination).
- E. Ábrahám, J. H. Davenport, M. England, and G. Kremer, "Deciding the consistency of non-linear real arithmetic constraints with a conflict driven search using cylindrical algebraic coverings", *Journal of Logical and Algebraic Methods in Programming* 119:100633, 2021, [doi:10.1016/j.jlamp.2020.100633](https://doi.org/10.1016/j.jlamp.2020.100633), author's copy [https://gereon-kremer.de/static/2021-jlamp-coverings.pdf](https://gereon-kremer.de/static/2021-jlamp-coverings.pdf) (Section 2.2: projection-and-lifting CAD construction with real algebraic sample points).
- G. E. Collins, "Quantifier elimination for real closed fields by cylindrical algebraic decomposition", in *Automata Theory and Formal Languages*, LNCS 33, Springer, 1975, pp. 134–183, [doi:10.1007/3-540-07407-4_17](https://doi.org/10.1007/3-540-07407-4_17) (Sections 3–5: CAD algorithm and quantifier elimination).
