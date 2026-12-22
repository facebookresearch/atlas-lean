# A general TBox can simulate a transitive rigid role

Fix $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF},\mathsf{AG}}$ or $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF}^{<},\mathsf{AG}^{<}}$. From any concept $C$ of that fragment with at most one rigid role $r$ and no other roles, one can effectively construct a concept $C^{\mathrm{tr}}$ and a finite general TBox $\mathcal T_C$ in the same fragment, with no new role names. The input is satisfiable at the root with $r$ transitive at every time node if and only if $C^{\mathrm{tr}}$ is satisfiable with respect to $\mathcal T_C$ at the root with $r$ still rigid, but without requiring its interpretation to be transitive.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics and root satisfiability](ctl-dl-tbox.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on


- [The temporal translation and TBox for a transitive rigid role](ctl-alc-transitivity-translation.md)
- [Interpreting fresh names by role restrictions preserves concept extensions](ctl-alc-transitivity-forward-preservation.md)
- [The fresh-name expansion satisfies the global translation TBox](ctl-alc-transitivity-expansion-models-tbox.md)
- [Closing the rigid role recovers the translated concept extensions](ctl-alc-transitivity-closure-preservation.md)

## Expansion

The [temporal translation](ctl-alc-transitivity-translation.md) adapts Tobies's construction. Its normal-form closure supplies the fresh-name index for each universal restriction and for the dual of each existential restriction. The TBox defines each fresh name by two opposite inclusions and adds a propagation inclusion along the rigid role.

The [forward preservation lemma](ctl-alc-transitivity-forward-preservation.md) identifies all extensions in this closure when fresh names are assigned the original universal-restriction extensions at every time node. The [global TBox lemma](ctl-alc-transitivity-expansion-models-tbox.md) verifies both defining inclusions using those equalities and verifies propagation using transitivity. The [reverse preservation lemma](ctl-alc-transitivity-closure-preservation.md) identifies the translated and original extensions after replacing the common rigid relation by its positive-length transitive closure. The propagation inclusion along finite role paths gives one direction of the universal case, and the defining inclusions together with the original edges give the other. In each induction, the dual of the existential filler is in the closure and is smaller than the restriction; the temporal cases use the same time tree and quantify over descendants, including the current node in the non-strict fragment and excluding it in the strict fragment.

The remaining prerequisite is an effective, extension-preserving conversion of arbitrary input concepts to the stated negation normal form within each fragment, with an effective fresh-name choice for the subsequent translation. After that preprocessing, the pointwise equalities at the root and the global TBox check give the two satisfiability directions. Appendix A, Lemma 15, Claims 1 and 2, gives the parallel preservation inductions for the two-modal product-model presentation used in the proof of Theorem 2; those claims concern a different translation and are not needed as premises of the temporal lemmas.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 3–4 (§3, proof of Theorem 2: both variants, the one-role input, the axioms for $\mathcal T_C$ and the satisfiability equivalence); pp. 11–13 (Appendix A, Lemma 15 and the proof of Theorem 2, the corresponding product-model argument).
- S. Tobies, *Complexity Results and Practical Algorithms for Logics in Knowledge Representation*, accepted doctoral dissertation, RWTH Aachen, 2001, [arXiv copy, cs/0106031v1](https://arxiv.org/pdf/cs/0106031v1), printed pp. 115–120 (§6.2.2, especially Definition 6.22 and Lemma 6.23, for the original non-temporal technique).
