# Consistency of SSCC TBoxes is undecidable

**Theorem (Baader, Borgwardt, De Bortoli and Koopmann).** Consistency of $\mathcal{SSCC}$ TBoxes is undecidable, even for the TBoxes whose numerical constraints contain no transitive role and no integer constant other than $0$ and $1$.

Here $\mathcal{SSCC}$ is the extension of [ALCSCC](the-description-logic-alcscc.md) by transitivity axioms. An $\mathcal{SSCC}$ TBox $\mathcal T$ is a finite set of concept inclusions $C \sqsubseteq D$ between $\mathcal{ALCSCC}$ concepts and of transitivity axioms $\mathrm{trans}(r)$ with $r$ a role name; a role name $r$ is *transitive* in $\mathcal T$ if $\mathrm{trans}(r) \in \mathcal T$. A model of $\mathcal T$ is a finitely branching interpretation $\mathcal I$ with $C^{\mathcal I} \subseteq D^{\mathcal I}$ for every inclusion $C \sqsubseteq D$ in $\mathcal T$ and $r^{\mathcal I}$ transitive for every $\mathrm{trans}(r) \in \mathcal T$, and $\mathcal T$ is *consistent* if it has a model. A numerical constraint is a constraint $e = e'$, $e < e'$ or $n \mid e$ of QFBAPA occurring in a successor restriction of $\mathcal T$, where $e, e'$ are Presburger expressions $n_0 + n_1 t_1 + \cdots + n_k t_k$ with each $t_i$ a cardinality $|s_i|$ of a set term; its integer constants are the numbers $n_0, \ldots, n_k$ of its expressions and the divisor $n$, and it contains a role name $r$ if $r$ occurs in it.

The page assumes that concept names and role names are taken from two fixed countably infinite sets, $\{A_0, A_1, \ldots\}$ and $\{r_0, r_1, \ldots\}$, and that TBoxes are coded by natural numbers through a coding computable in both directions: the code of a TBox is computable from the TBox, and from a number one can compute whether it codes a TBox and, if it does, the TBox. Undecidable means that the predicate "$\mathcal T$ is consistent" is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), on the set of all $\mathcal{SSCC}$ TBoxes and on its subset of TBoxes whose numerical constraints contain no transitive role and no integer constant other than $0$ and $1$.

## Remarks

The source states: "Theorem 6. Consistency in $\mathcal{SSCC}$ is undecidable, even if numerical constraints contain no transitive roles and no constants other than 0 or 1." (p. 691), after "By adapting the reduction [20] from the tiling problem, which is known to be undecidable [12], we obtain the following." (p. 691), where [20] is I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3), 2000, pp. 239–263, and [12] is R. Berger, "The undecidability of the domino problem" (1966). It takes "at most countable, disjoint sets $N_C$, $N_R$ and $N_I$ of concept-, role- and individual names" (p. 680). The page adds the countably infinite sets of names and the coding. It also reads "contain" as occurrence of the role name in the constraint and "constants" as the numbers $n_0, \ldots, n_k$ of the constraint's Presburger expressions $n_0 + n_1 t_1 + \cdots + n_k t_k$ and its divisor $n$ (pp. 679–680), the syntactic reading of the thesis: "In the above reduction, transitive roles do not explicitly occur within number restrictions." (thesis, p. 130).

The source's claims beyond the statement above. "It is possible to regain decidability by disallowing transitive roles within number restrictions, even in the presence of inverse roles [20]. Another restriction that leads to decidability is to replace number restrictions with role functionality axioms; in this case, decidability holds even if one additionally allows nominals and inverse roles [16]. In the DL $\mathcal{SSCC}$ that extends $\mathcal{ALCSCC}$ with transitivity axioms, consistency is undecidable even under all syntactic constraints mentioned above." (p. 691), where [16] is V. Gutiérrez-Basulto, Y. A. Ibáñez-García and J. C. Jung, "Number restrictions on transitive roles in description logics with nominals" (AAAI 2017).

## Depends on

- [The description logic ALCSCC](the-description-logic-alcscc.md)
- [Set Term](set-term.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A quadrant tiling instance has a solution iff its SSCC TBox is consistent](quadrant-tiling-iff-sscc-tbox-consistent.md)
- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics", in *Automated Deduction – CADE 30*, Lecture Notes in Artificial Intelligence 15943, Springer, 2025, pp. 676–695, <https://doi.org/10.1007/978-3-031-99984-0_35> (open access, CC BY 4.0): §6, paragraph "Transitive Roles" and Theorem 6, p. 691; §2, pp. 679–680 (QFBAPA); §3, pp. 680–682 (concepts, finitely branching interpretations, TBoxes, models and consistency).
- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, Theorem 9.26, p. 130, the same statement, proved there by Lemma 9.25; §3.1, p. 33 (QFBAPA).
- The extended version of the first source, arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint, states the theorem on p. 16 and gives the reduction in Appendix C.2, pp. 28–30.
