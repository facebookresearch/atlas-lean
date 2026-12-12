# Delineability and Collins's projection theorem

If a finite set of integer polynomials $P \subset \mathbb{Z}[x_1, \dots, x_n]$ has sign-invariant Collins projection $\mathrm{Proj}(P) \subset \mathbb{Z}[x_1, \dots, x_{n-1}]$ on a connected region $C \subseteq \mathbb{R}^{n-1}$, then $P$ is delineable on $C$ with continuous non-crossing real root sections.

Let $n \ge 2$ and let $P \subset \mathbb{Z}[x_1, \dots, x_n]$ be a finite set of polynomials viewed in $\mathbb{Z}[x_1, \dots, x_{n-1}][x_n]$. For $f \in \mathbb{Z}[x_1, \dots, x_{n-1}][x_n]$, write $\mathrm{red}^k(f)$ for its $k$-th reductum, $\mathrm{ldcf}(f)$ for its leading coefficient in $x_n$, and $\mathrm{psc}_j(f, g)$ for the $j$-th principal subresultant coefficient with respect to $x_n$.

Collins's projection set $\mathrm{Proj}(P) \subset \mathbb{Z}[x_1, \dots, x_{n-1}]$ consists of all leading coefficients $\mathrm{ldcf}(\mathrm{red}^k(f))$ of reducta of $f \in P$, all principal subresultant coefficients $\mathrm{psc}_j(\mathrm{red}^k(f), \partial_{x_n} \mathrm{red}^k(f))$, and all pairwise principal subresultant coefficients $\mathrm{psc}_j(\mathrm{red}^k(f), \mathrm{red}^\ell(g))$ for distinct $f, g \in P$.

**Theorem (Collins, Theorem 4; Jovanović–de Moura, Section 4.1, Definition 2, Theorem 2, and Lemma 1).** Let $C \subseteq \mathbb{R}^{n-1}$ be a connected region on which every polynomial in $\mathrm{Proj}(P)$ is sign-invariant. Then:

1. For every $f \in P$, either $f(a, x_n)$ vanishes identically on $C$, or both the total number of complex roots (counted with multiplicity) and the number of distinct complex roots of $f(a, x_n)$ are constant over $C$, and the real roots of $f$ over $C$ form finitely many continuous, pairwise disjoint functions $r_1 < r_2 < \dots < r_m : C \to \mathbb{R}$ (*delineability* of $f$ on $C$).
2. For distinct $f, g \in P$, the number of common complex roots of $f(a, x_n)$ and $g(a, x_n)$ is constant over $C$, so the real root sections of $P$ over $C$ are pairwise either identical or disjoint and partition $C \times \mathbb{R}$ into connected $P$-sign-invariant sections and sectors.

## Depends on

- [Cylindrical Algebraic Decomposition (CAD) and sign-invariance](cylindrical-algebraic-decomposition-definition.md)

## Proof depends on

- [Cylindrical Algebraic Decomposition (CAD) and sign-invariance](cylindrical-algebraic-decomposition-definition.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)

## Sources

- D. Jovanović and L. de Moura, "Solving non-linear arithmetic", in *IJCAR 2012*, LNCS 7364, Springer, 2012, pp. 339–354, [doi:10.1007/978-3-642-31365-3_27](https://doi.org/10.1007/978-3-642-31365-3_27), author's copy [https://leodemoura.github.io/files/IJCAR2012.pdf](https://leodemoura.github.io/files/IJCAR2012.pdf) (Section 4.1, Definition 2, Theorem 2, and Lemma 1: delineability and Collins's projection theorem for $P \subset \mathbb{Z}[x_1, \dots, x_n]$).
- G. E. Collins, "Quantifier elimination for real closed fields by cylindrical algebraic decomposition", in *Automata Theory and Formal Languages*, LNCS 33, Springer, 1975, pp. 134–183, [doi:10.1007/3-540-07407-4_17](https://doi.org/10.1007/3-540-07407-4_17) (Theorems 4 and 5: delineability from Collins's projection operator).
