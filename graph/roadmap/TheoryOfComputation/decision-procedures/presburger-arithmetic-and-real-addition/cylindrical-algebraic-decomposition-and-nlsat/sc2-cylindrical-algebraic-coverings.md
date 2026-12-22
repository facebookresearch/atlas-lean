# Cylindrical Algebraic Coverings for nonlinear real arithmetic

The Cylindrical Algebraic Coverings (CAlC) algorithm of Ábrahám, Davenport, England, and Kremer (2021) decides conjunctions of nonlinear polynomial constraints over $\mathbb{R}$ (assuming no McCallum nullification failure) by internally constructing conflict-driven coverings of failed sample points using subsets of McCallum's CAD projection and returning either a satisfying real point or an infeasible constraint subset.

Let $C$ be a finite global set of polynomial constraints over $\mathbb{R}^n$ (conjunction of $p \bowtie 0$ literals with $p \in \mathbb{Q}[x_1, \dots, x_n]$). Following Ábrahám, Davenport, England, and Kremer (2021, Section 4, Algorithms 1–2 and Section 4.3), the Cylindrical Algebraic Coverings procedure separates its internal recursive covering search from its caller interface:

- *Internal recursive procedure `get_unsat_cover(s)` (Algorithm 2):* Given a partial sample $s = (s_1, \dots, s_{i-1}) \in \mathbb{R}^{i-1}$ falsifying no constraint in the first $i - 1$ variables (starting at the root with $s = ()$ and $i = 1$), compute an initial set $\mathcal{I}$ of infeasible intervals in $\mathbb{R}$ for $x_i$ via `get_unsat_intervals(s)` (Algorithm 3). While $\bigcup_{I \in \mathcal{I}} I \ne \mathbb{R}$, pick a point $s_i \in \mathbb{R} \setminus \bigcup_{I \in \mathcal{I}} I$ using an unspecified sampling subroutine `sample_outside`($\mathcal{I}$):
  - if $i = n$, return $(\mathrm{SAT}, (s_1, \dots, s_n))$;
  - otherwise recurse on $(s_1, \dots, s_i)$; if the recursive call returns $(\mathrm{SAT}, S)$, return $(\mathrm{SAT}, S)$, and if it returns $(\mathrm{UNSAT}, O)$ (an unsatisfiable covering of $(s_1, \dots, s_i) \times \mathbb{R}$), prune contained intervals, construct a characterization polynomial set using subsets of McCallum's CAD projection (Algorithm 4), derive a generalized infeasible interval around $s_i$ (Algorithm 5), and add it to $\mathcal{I}$.
  When $\bigcup_{I \in \mathcal{I}} I = \mathbb{R}$, return $(\mathrm{UNSAT}, \mathcal{I})$ (at the root $i = 1$, this terminates without backtracking to a lower variable).
- *Caller interface `user_call()` (Algorithm 1):* Calls `get_unsat_cover(())`; if the flag is $\mathrm{SAT}$, it returns $(\mathrm{SAT}, S)$ with a satisfying real point $S \in \mathbb{R}^n$, and if the flag is $\mathrm{UNSAT}$, it extracts from the internal covering $\mathcal{I}$ and returns $(\mathrm{UNSAT}, C')$ with an unsatisfiable subset $C' \subseteq C$.

**Theorem (Ábrahám–Davenport–England–Kremer 2021, Sections 4.3, 4.4.5, and 4.4.6).** Assuming no nullification failure occurs in the McCallum projection steps (Section 4.4.6, where omitting nullification handling leaves the implementation technically incomplete):

1. *Termination (Section 4.3):* `get_unsat_cover(())` and `user_call()` terminate on every finite set $C$ of polynomial constraints in $\mathbb{Q}[x_1, \dots, x_n]$.
2. *Soundness and completeness (Sections 4.1, 4.3, and 4.4.5):* Every generalized interval preserves unsatisfiability across the lifted cylinder, so `user_call()` returns $(\mathrm{SAT}, S)$ for a satisfying point $S \in \mathbb{R}^n$ if and only if $C$ is satisfiable over $\mathbb{R}$, and otherwise returns $(\mathrm{UNSAT}, C')$ with an unsatisfiable subset $C' \subseteq C$ derived from the internal covering of $\mathbb{R}^n$.

## Depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Jovanović–de Moura NLSAT for nonlinear real arithmetic](nlsat-for-nonlinear-real-arithmetic.md)

## Proof depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Thom's lemma and real algebraic root encoding](thom-lemma-and-real-algebraic-isolation.md)

## Sources

- E. Ábrahám, J. H. Davenport, M. England, and G. Kremer, "Deciding the consistency of non-linear real arithmetic constraints with a conflict driven search using cylindrical algebraic coverings", *Journal of Logical and Algebraic Methods in Programming* 119:100633, 2021, [doi:10.1016/j.jlamp.2020.100633](https://doi.org/10.1016/j.jlamp.2020.100633), author's copy [https://gereon-kremer.de/static/2021-jlamp-coverings.pdf](https://gereon-kremer.de/static/2021-jlamp-coverings.pdf) (Section 4, Algorithms 1–2: `user_call` and `get_unsat_cover` interfaces; Section 4.3: unspecified sampling and termination; Section 4.4.5: correctness of generalization via subsets of McCallum projection; Section 4.4.6: nullification caveat).
