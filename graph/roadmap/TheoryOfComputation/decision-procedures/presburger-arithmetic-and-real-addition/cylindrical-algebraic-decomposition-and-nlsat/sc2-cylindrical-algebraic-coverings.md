# Cylindrical Algebraic Coverings for nonlinear real arithmetic

The $\mathrm{SC}^2$ Cylindrical Algebraic Coverings algorithm (Ábrahám–Davenport–England–Kremer) decides conjunctions of nonlinear polynomial constraints over $\mathbb{R}$ by constructing a conflict-driven finite covering of $\mathbb{R}^n$ from failed sample points using subsets of McCallum's CAD projection.

In the $\mathrm{SC}^2$ (*Satisfiability Checking and Symbolic Computation*) paradigm (Ábrahám et al. 2016), computer algebra projection operators are invoked lazily inside SMT search to build *coverings* rather than complete disjoint decompositions.

Let $P \subset \mathbb{Q}[x_1, \dots, x_n]$ be a finite set of polynomial constraints (a conjunction of $p \bowtie 0$ literals for a $\mathrm{CDCL}(T)$ theory solver). At each partial sample point $s = (s_1, \dots, s_{k-1}) \in \mathbb{R}^{k-1}$, the *Cylindrical Algebraic Coverings* (CAlC) procedure (Ábrahám–Davenport–England–Kremer 2021, Section 4) computes the infeasible intervals in $\mathbb{R}$ for $x_k$ induced by evaluating $P$ at $s$:

- If a feasible value $s_k \in \mathbb{R}$ exists outside all infeasible intervals, recurse to dimension $k + 1$ (returning SAT with sample $(s_1, \dots, s_n)$ when $k = n$);
- If the infeasible intervals cover all of $\mathbb{R}$, select a finite covering pruned of contained intervals $I_1, \dots, I_r$ of $\mathbb{R}$, characterize a generalized infeasible interval for $x_{k-1}$ over $(s_1, \dots, s_{k-2})$ using the boundary-defining polynomials and subsets of McCallum's CAD projection operator, and backtrack.

**Theorem (Ábrahám–Davenport–England–Kremer, Sections 4.3, 4.4.5, and 4.4.6).** Assuming no nullification failure occurs in the McCallum projection steps (as noted in Section 4.4.6, where omitting nullification handling leaves the implementation technically incomplete):

1. *Termination (Section 4.3):* The Cylindrical Algebraic Coverings algorithm terminates on every finite conjunction of polynomial constraints in $\mathbb{Q}[x_1, \dots, x_n]$.
2. *Soundness and completeness (Section 4.4.5):* Every generalized interval preserves unsatisfiability across the lifted cylinder, so the algorithm returns SAT with a real algebraic witness $s \in \mathbb{R}^n$ if and only if the conjunction is satisfiable over $\mathbb{R}$, and otherwise returns UNSAT with a covering of $\mathbb{R}^n$.

## Depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Jovanović–de Moura NLSAT for nonlinear real arithmetic](nlsat-for-nonlinear-real-arithmetic.md)

## Proof depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)

## Sources

- E. Ábrahám, J. H. Davenport, M. England, and G. Kremer, "Deciding the consistency of non-linear real arithmetic constraints with a conflict driven search using cylindrical algebraic coverings", *Journal of Logical and Algebraic Methods in Programming* 119:100633, 2021, [doi:10.1016/j.jlamp.2020.100633](https://doi.org/10.1016/j.jlamp.2020.100633), author's copy [https://gereon-kremer.de/static/2021-jlamp-coverings.pdf](https://gereon-kremer.de/static/2021-jlamp-coverings.pdf) (Section 4: CAlC algorithm and pruned coverings; Section 4.3: termination; Section 4.4.5: correctness of generalisation via subsets of McCallum projection; Section 4.4.6: nullification caveat).
- E. Ábrahám, J. Abbott, B. Becker, A. M. Bigatti, M. Brain, B. Buchberger, A. Cimatti, J. H. Davenport, M. England, P. Fontaine, S. Forrest, A. Griggio, D. Kroening, W. M. Seiler, and T. Sturm, "$\mathrm{SC}^2$: Satisfiability Checking meets Symbolic Computation", in *CICM 2016*, LNCS 9791, Springer, 2016, pp. 28–43, [doi:10.1007/978-3-319-42547-4_3](https://doi.org/10.1007/978-3-319-42547-4_3) (Sections 1 and 4: the $\mathrm{SC}^2$ program).
