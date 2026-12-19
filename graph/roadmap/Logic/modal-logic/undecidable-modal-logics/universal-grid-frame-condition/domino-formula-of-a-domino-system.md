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

The source's claims beyond the statement above. Michaliszyn, Otop and Witkowski take a fresh letter $P_d$ for each $d \in D$ and describe $\lambda_0$ in words only, as requiring a domino piece at every world where some $P_{ij}$ holds, and $\lambda^H_{ij}$ and $\lambda^V_{ij}$ as saying that two elements that are neighbors in the horizontal or the vertical direction carry a pair of pieces allowed by $D_H$ or by $D_V$ (p. 146). The journal paper of Michaliszyn, Otop and Kieroński describes $\lambda_0$ in nearly the same words and writes it as the conjunction, over $0 \le i, j \le 2$, of the implications from $P_{ij}$ to the dotted disjunction of its letters $Q_d$, $d \in D$, where a dotted disjunction says that exactly one of its disjuncts holds (Section 3.1, p. 1:7). The page adds the reading of $\lambda_0$ as exactly one piece and the conventions for empty disjunctions and conjunctions.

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
- J. Michaliszyn, J. Otop and E. Kieroński, "On the Decidability of Elementary Modal Logics", *ACM Transactions on Computational Logic* 17(1), 2015, <https://doi.org/10.1145/2817825>; read in the authors' copy, whose pages are numbered 1:1–1:45: Section 3.1, p. 1:7, the formula $\lambda_0$ of the same encoding, with exactly one piece.
