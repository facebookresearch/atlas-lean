# A Post correspondence instance is solvable if and only if its branch ontology has a strongly witnessed model

Let $q \in (0, 1]$ be rational, let $\otimes$ be a t-norm that $q$-starts with the product t-norm, interpreting conjunction in $*$-ALE, with implication interpreted by its residuum, and let $\mathcal{P} = ((v_1, w_1), \ldots, (v_m, w_m))$ be an instance of the Post correspondence problem over $\Sigma = \{1, \ldots, s\}$, $s > 1$, in which no pair has both words empty, with the ontology $\mathcal{O}^s_{\mathcal{P}}$. Then $\mathcal{P}$ has a solution if and only if $\mathcal{O}^s_{\mathcal{P}}$ is strongly witnessed consistent, that is, has a strongly witnessed model.

## Remarks

The source states: "Theorem 9. The instance $\mathcal{P}$ of the PCP has a solution iff the ontology $\mathcal{O}^s_{\mathcal{P}}$ is strongly witnessed consistent." (p. 13), after assuming "w.l.o.g. that there is no pair $v_i, w_i$ where both words are empty" (p. 9), which its proof uses: "since, for every $i$, $1 \le i \le m$, either $v_i \neq 0$ or $w_i \neq 0$" (p. 14).

## Depends on

- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [The branch ontology of a Post correspondence instance](pcp-branch-ontology.md)

## Proof depends on

- [Propagation axioms copy a concept's value along role edges of degree 1](propagation-axioms.md)
- [Conjunction powers under a t-norm that q-starts with the product t-norm](conjunction-powers.md)
- [A t-norm that q-starts with the product t-norm is rescaled multiplication on the interval from 0 to q](product-start-on-initial-segment.md)
- [When the residuum of a continuous t-norm equals 1, and its values for first argument 0 or 1](residuum-order-and-constants.md)
- [Minimum and maximum from a continuous t-norm and its residuum](min-max-from-t-norm.md)

## Sources

- F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 5, Theorem 9 and its proof (pp. 13–14).
