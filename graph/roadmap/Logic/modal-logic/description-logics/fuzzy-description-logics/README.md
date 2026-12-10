# Fuzzy description logics

Fuzzy description logics with residuated implication, and the undecidability of ontology consistency with respect to witnessed, weakly witnessed, quasi-witnessed, strongly witnessed and finite models.

- [Is ALE](is-ale.md)
- [Continuous TNorm](continuous-tnorm.md)
- [Grade](grade.md)
- [Fuzzy Interpretation](fuzzy-interpretation.md)
- [Ontology](ontology.md)
- [Semantics](semantics-3.md)
- [Fuzzy ALE](fuzzy-ale.md)
- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)
- [When the residuum of a continuous t-norm equals 1, and its values for first argument 0 or 1](residuum-order-and-constants.md)
- [A t-norm that q-starts with the product t-norm is rescaled multiplication on the interval from 0 to q](product-start-on-initial-segment.md)
- [Minimum and maximum from a continuous t-norm and its residuum](min-max-from-t-norm.md)
- [Propagation axioms copy a concept's value along role edges of degree 1](propagation-axioms.md)
- [Conjunction powers under a t-norm that q-starts with the product t-norm](conjunction-powers.md)
- [The ontology and the extended ontology of a Post correspondence instance](pcp-ontology.md)
- [The tree interpretation of a Post correspondence instance is a witnessed model of its ontology](pcp-tree-model.md)
- [Every witnessed model of the ontology of a Post correspondence instance contains its tree interpretation](witnessed-models-contain-tree.md)
- [A Post correspondence instance is solvable if and only if its extended ontology has no witnessed model](pcp-solution-iff-witnessed-inconsistent.md)
- [Witnessed consistency of ∗-ALE ontologies is undecidable for t-norms that q-start with the product t-norm for a rational q](witnessed-consistency-undecidable.md)
- [Weakly witnessed and quasi-witnessed consistency of ∗-ALE ontologies are undecidable for t-norms that q-start with the product t-norm for a rational q](weakly-and-quasi-witnessed-consistency-undecidable.md)
- [The branch ontology of a Post correspondence instance](pcp-branch-ontology.md)
- [A Post correspondence instance is solvable if and only if its branch ontology has a strongly witnessed model](pcp-solution-iff-strongly-witnessed-consistent.md)
- [The branch ontology of a Post correspondence instance has a strongly witnessed model if and only if it has a finite model](branch-ontology-finite-models.md)
- [Strongly witnessed and finite-model consistency of ∗-ALE ontologies are undecidable for t-norms that q-start with the product t-norm for a rational q](strongly-witnessed-and-finite-consistency-undecidable.md)

Baader and Peñaloza reduce the Post correspondence problem to these consistency problems. A word over the alphabet $\{1, \ldots, s\}$ is read as a number $w$ in base $s + 1$ and encoded by the truth degree $q \cdot 2^{-w}$. Up to $q$, a t-norm that $q$-starts with the product t-norm acts as rescaled multiplication and its residuum as rescaled division, so that general concept inclusions can force a node encoding a pair of words to have a successor encoding their concatenations with a pair of the instance. For witnessed, weakly witnessed and quasi-witnessed models the ontology describes the whole search tree, and a solution makes it inconsistent; for strongly witnessed and finite models it describes a single branch, and a solution makes it consistent.

The source leaves open whether consistency with respect to all models is undecidable for these t-norms, and whether the results extend to continuous t-norms that do not $q$-start with the product t-norm for a rational $q$.

## Sources

F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 2 (Lemmas 1 and 3, Definition 2), Section 3 (the logic $*$-ALE, witnessed models and the abbreviations), Section 4 (Definition 4, Lemma 5, Theorem 6, Corollaries 7 and 8), Section 5 (Theorem 9, Corollary 10) and Section 6 (the open problems, p. 15).
