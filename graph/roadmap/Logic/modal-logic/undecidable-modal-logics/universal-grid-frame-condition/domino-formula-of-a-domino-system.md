# The domino formula of a domino system

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../elementary-modal-logics/square-torus-domino-tiling.md): a finite set $D$ of pieces and relations $D_H, D_V \subseteq D \times D$ of admissible horizontal and vertical adjacencies. Take a propositional letter $P_d$ for each $d \in D$, distinct from one another and from the $45$ letters $P_{ij}$, $A_{ij}$ and $E^k_{ij}$ of the [modal grid formula τ](modal-grid-formula-tau.md), and write $i^+ = (i + 1) \bmod 3$ and $j^+ = (j + 1) \bmod 3$. Put

$$
\lambda_0 := \bigwedge_{0 \le i, j \le 2} \Big(P_{ij} \to \bigvee_{d \in D} \big(P_d \wedge \bigwedge_{d' \in D,\ d' \ne d} \neg P_{d'}\big)\Big),
$$

so that a world satisfying some $P_{ij}$ satisfies exactly one letter $P_d$, and, for $i, j \in \{0, 1, 2\}$,

$$
\lambda^H_{ij} := \bigwedge_{d \in D} \Big((P_d \wedge P_{ij}) \to \Box\big(P_{i^+j} \to \bigvee_{d' :\ (d, d') \in D_H} P_{d'}\big)\Big),
$$

$$
\lambda^V_{ij} := \bigwedge_{d \in D} \Big((P_d \wedge P_{ij}) \to \Box\big(P_{ij^+} \to \bigvee_{d' :\ (d, d') \in D_V} P_{d'}\big)\Big).
$$

The *domino formula* of $\mathcal D$ is

$$
\lambda^{\mathcal D} := \lambda_0 \wedge \bigwedge_{0 \le i, j \le 2} \big(\lambda^H_{ij} \wedge \lambda^V_{ij}\big).
$$

An empty disjunction is $\bot$ and an empty conjunction is $\neg\bot$; $\neg$, $\wedge$ and $\vee$ are the abbreviations of the linked syntax. The page assumes that $\lambda_0$ is the formula displayed above, and it assumes the conventions for empty disjunctions and conjunctions.

## Remarks

The source describes $\lambda_0$ in words only: "For every $d \in D$ we use a fresh propositional letter $P_d$. Formula $\lambda_0$ says that each world satisfying some $P_{ij}$ contains a domino piece, $\lambda^H_{ij}$ and $\lambda^V_{ij}$ say that pairs of elements satisfying horizontal and vertical adjacency relations respect $D_H$ and $D_V$, respectively." (Michaliszyn, Otop and Witkowski, p. 146). For the same words, the journal paper of Michaliszyn, Otop and Kieroński writes "$\lambda_0 = \bigwedge_{0 \le i, j \le 2} (P_{ij} \to \dot\bigvee_{d \in D} Q_d)$", where "$\dot\bigvee_{0 \le i, j \le 2} P_{ij}$ means that exactly one of $P_{00}, \ldots, P_{22}$ is satisfied" (Section 3.1, p. 1:7). The page adds the reading of $\lambda_0$ as "exactly one piece" and the conventions for empty disjunctions and conjunctions.

## Depends on

- [Domino systems on square tori](../elementary-modal-logics/square-torus-domino-tiling.md)
- [The modal grid formula τ](modal-grid-formula-tau.md)
- [Modal formulas](../../kripke-semantics/formula.md)
- [Negation of modal formulas](../../kripke-semantics/neg.md)
- [Conjunction](../../kripke-semantics/and.md)
- [Disjunction of modal formulas](../../kripke-semantics/or.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2.1, p. 144, Definition 3 (domino systems); Section 3, p. 146, the formulas $\lambda^{\mathcal D}$, $\lambda^H_{ij}$ and $\lambda^V_{ij}$ and the description of $\lambda_0$.
- J. Michaliszyn, J. Otop and E. Kieroński, "On the Decidability of Elementary Modal Logics", *ACM Transactions on Computational Logic* 17(1), 2015, <https://doi.org/10.1145/2817825>; read in the authors' copy, whose pages are numbered 1:1–1:45: Section 3.1, p. 1:7, the formula $\lambda_0$ of the same encoding with "exactly one".
