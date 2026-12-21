# CDCL implication graph

The implication graph of a CDCL assignment trail $M$ records each decided and unit-propagated literal as a vertex, with directed edges from the negations of the falsified literals of each antecedent clause to the propagated literal or the conflict node $\kappa$.

Let $F$ be a finite CNF formula and let $M = (\ell_1, \dots, \ell_t)$ be a consistent partial assignment trail in a CDCL state $M \parallel F$ where each literal $\ell_r$ is annotated either as a *decision literal* at decision level $\mathrm{dl}(\ell_r) \in \{1, \dots, k\}$ or as a *propagated literal* with an antecedent (reason) clause $C_r \in F$ containing $\ell_r$ whose remaining literals $C_r \setminus \{\ell_r\}$ are all falsified strictly earlier in $M$ (so $\mathrm{dl}(\ell_r) = \max(\{0\} \cup \{\mathrm{dl}(\bar{u}) : u \in C_r \setminus \{\ell_r\}\})$).

**Definition (Marques-Silva–Sakallah; Zhang–Madigan–Moskewicz–Malik).** The *implication graph* $G(M, F) = (V, E)$ associated with $M$ (and, upon conflict on a falsified clause $C_{\mathrm{conf}} \in F$, a distinguished conflict vertex $\kappa$) is the directed acyclic graph defined by:

- *Vertices:* $V = \{\ell_1, \dots, \ell_t\}$ (or $V = \{\ell_1, \dots, \ell_t, \kappa\}$ when a conflict clause $C_{\mathrm{conf}} \in F$ is falsified by $M$).
- *Edges:* For each propagated literal $\ell_r \in M$ with antecedent clause $C_r \in F$, include the directed edge $(\bar{u}, \ell_r) \in E$ for every $u \in C_r \setminus \{\ell_r\}$; when a conflict occurs on $C_{\mathrm{conf}}$, include the directed edge $(\bar{u}, \kappa) \in E$ for every $u \in C_{\mathrm{conf}}$.

Every decision literal has in-degree $0$ (source vertex), and because every edge $(\bar{u}, \ell_r)$ goes strictly forward along the trail order (index of $\bar{u}$ is strictly less than $r$), $G(M, F)$ is always a finite DAG.

## Depends on

- [Abstract DPLL with learning](../../../../propositional-logic/sat-solving/dpll-conflict-driven-clause-learning-and-solver-states/abstract-dpll-with-learning.md)
- [Conflict clauses and asserting clauses](../../../../propositional-logic/sat-solving/dpll-conflict-driven-clause-learning-and-solver-states/conflict-clauses-and-asserting-clauses.md)

## Proof depends on

- [Abstract DPLL with learning](../../../../propositional-logic/sat-solving/dpll-conflict-driven-clause-learning-and-solver-states/abstract-dpll-with-learning.md)

## Sources

- J. P. Marques-Silva and K. A. Sakallah, "GRASP: a search algorithm for propositional satisfiability", *IEEE Transactions on Computers* 48(5):506–521, 1999, [doi:10.1109/12.769433](https://doi.org/10.1109/12.769433) (Section 3.1: implication graphs and conflict analysis).
- L. Zhang, C. F. Madigan, M. H. Moskewicz, and S. Malik, "Efficient conflict driven learning in a Boolean satisfiability solver", in *ICCAD 2001*, IEEE, 2001, pp. 279–285, [doi:10.1109/ICCAD.2001.968634](https://doi.org/10.1109/ICCAD.2001.968634) (Section 2: implication graphs and conflict cuts).
- A. Biere, M. Heule, H. van Maaren, and T. Walsh (eds.), *Handbook of Satisfiability* (2nd ed.), Frontiers in Artificial Intelligence and Applications 336, IOS Press, 2021, [doi:10.3233/FAIA336](https://doi.org/10.3233/FAIA336) (Chapter 4, Section 4.4: implication graphs).
