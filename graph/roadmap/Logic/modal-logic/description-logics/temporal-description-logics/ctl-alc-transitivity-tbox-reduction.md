# A general TBox can simulate a transitive rigid role

Fix $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF},\mathsf{AG}}$ or $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF}^{<},\mathsf{AG}^{<}}$. From any concept $C$ of that fragment with at most one rigid role $r$ and no other roles, one can effectively construct a concept $C^{\mathrm{tr}}$ and a finite general TBox $\mathcal T_C$ in the same fragment, with no new role names. The input is satisfiable at the root with $r$ transitive at every time node if and only if $C^{\mathrm{tr}}$ is satisfiable with respect to $\mathcal T_C$ at the root with $r$ still rigid, but without requiring its interpretation to be transitive.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics and root satisfiability](ctl-dl-tbox.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

The construction is the temporal adaptation of a technique of Tobies. In the source's negation-normal-form presentation, introduce a fresh concept name $X_D$ for each relevant universal restriction $\forall r.D$ and require globally

$$
X_D\equiv\forall r.D^{\mathrm{tr}},\qquad X_D\sqsubseteq\forall r.X_D .
$$

Here the equivalence stands for the two opposite inclusions. The propagation inclusion carries the restriction along $r$-edges. In the forward direction the proof interprets $X_D$ by the restriction $\forall r.D$ in the transitive-role model. In the reverse direction it closes the same rigid relation transitively and uses the inclusions to preserve the truth of the translated subexpressions. A further expansion should separate and prove the two translation-preservation statements, with the normal-form closure and temporal cases. The related product-model construction in Appendix A, Lemma 15, gives the preservation inductions for the two-modal presentation used in the proof of Theorem 2.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 3–4 (§3, proof of Theorem 2: both variants, the one-role input, the axioms for $\mathcal T_C$ and the satisfiability equivalence); pp. 11–13 (Appendix A, Lemma 15 and the proof of Theorem 2, the corresponding product-model argument).
- S. Tobies, *Complexity Results and Practical Algorithms for Logics in Knowledge Representation*, accepted doctoral dissertation, RWTH Aachen, 2001, [arXiv copy, cs/0106031v1](https://arxiv.org/pdf/cs/0106031v1), printed pp. 115–120 (§6.2.2, especially Definition 6.22 and Lemma 6.23, for the original non-temporal technique).
