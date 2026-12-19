# The 2+2-SAT problem

Let $\mathcal P$ be a set of propositional variables and let $\{0, 1\}$ be the set of two propositional truth constants (also written $\{\mathit{false}, \mathit{true}\}$). A *positive literal* is an element of $\mathcal P \cup \{0, 1\}$, and a *negative literal* is the negation $\neg q$ of an element $q \in \mathcal P \cup \{0, 1\}$. A *2+2 clause* (or *2+2-literal clause*) is a disjunction of four literals, two positive and two negative:

$$p_1 \vee p_2 \vee \neg n_1 \vee \neg n_2$$

where each of $p_1, p_2, n_1, n_2$ belongs to $\mathcal P \cup \{0, 1\}$ (not necessarily distinct). A *2+2 formula* (or *2+2-CNF formula*) is a finite conjunction of 2+2 clauses.

A *truth assignment* is a map $\delta : \mathcal P \cup \{0, 1\} \to \{0, 1\}$ with $\delta(0) = 0$ and $\delta(1) = 1$. It evaluates a negative literal $\neg q$ to $0$ if $\delta(q) = 1$ and to $1$ if $\delta(q) = 0$; it evaluates a 2+2 clause $C$ to $1$ if at least one of its four literals evaluates to $1$ and to $0$ otherwise; and it evaluates a 2+2 formula $\varphi$ to $1$ if every clause of $\varphi$ evaluates to $1$ (vacuously holding for the empty conjunction of zero clauses) and to $0$ otherwise. A 2+2 formula is *satisfiable* if some truth assignment evaluates it to $1$, and *unsatisfiable* otherwise.

The *2+2-SAT* problem asks, given a 2+2 formula $\varphi$, whether $\varphi$ is satisfiable.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, p. 16 (2+2 clause, 2+2 formula and 2+2-SAT).
- A. A. Krisnadhi, *Data Complexity of Instance Checking in The $\mathcal{EL}$ Family of Description Logics*, Master's Thesis, Technische Universität Dresden, March 9, 2007 (<https://lat.inf.tu-dresden.de/research/theses/2007/Kri-Mas-07.pdf>): Section 3.1, pp. 16–17 (Definition 3.1 and the preceding definitions of literals, 2+2-literal clauses, 2+2-CNF formulas, truth assignments and satisfiability).
- F. M. Donini, "Complexity of Reasoning", Chapter 3 in F. Baader, D. Calvanese, D. L. McGuinness, D. Nardi and P. F. Patel-Schneider (eds.), *The Description Logic Handbook: Theory, Implementation, and Applications*, Cambridge University Press, 2003 (not read; unverified); read in the draft chapter PDF hosted at <https://www.inf.unibz.it/~franconi/dl/course/dlhb/dlhb-03.pdf> (numbered pp. 101–141): Section 3.7, p. 136 (Definition 3.40 and the immediately following paragraph).
- A. Schaerf, "On the complexity of the instance checking problem in concept languages with existential quantification", *Journal of Intelligent Information Systems* 2(3), pp. 265–278, 1993, doi:10.1007/BF00962071 (not read; unverified), credited in Lutz and Wolter (2017), p. 16, as introducing 2+2-SAT.
