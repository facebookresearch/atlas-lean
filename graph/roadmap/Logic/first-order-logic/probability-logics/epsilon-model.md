# ε-models

Let $\mathcal L$ be a first-order language with a countable signature, possibly with equality, and let $\epsilon \in [0, 1]$. An *$\epsilon$-model* for $\mathcal L$ is a pair $(\mathcal M, \mathcal D)$ of an $\mathcal L$-structure $\mathcal M$ with universe $M$ and a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) $\mathcal D$ on $M$, defined on a [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) $\operatorname{dom} \mathcal D$ of subsets of $M$, such that:

1. for every $\mathcal L$-formula $\phi(x_1, \ldots, x_n)$ and all $a_1, \ldots, a_{n-1} \in M$, the set $\{a_n \in M : (\mathcal M, \mathcal D) \models_\epsilon \phi(a_1, \ldots, a_n)\}$ is $\mathcal D$-measurable, where $\models_\epsilon$ is [$\epsilon$E-truth](epsilon-truth.md);
2. every $n$-ary relation of $\mathcal M$, including equality if $\mathcal L$ has it, is $\mathcal D^n$-measurable, where $\mathcal D^n$ is the $n$-fold product of $\mathcal D$, and every $n$-ary function of $\mathcal M$ is [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) as a map from $(M^n, \mathcal D^n)$ to $(M, \mathcal D)$; in particular the constants of $\mathcal M$ are $\mathcal D$-measurable.

The source first calls such a pair an $\epsilon$E-model, notes that the same pairs are the $\epsilon$-models of its dual logic, and then uses the name $\epsilon$-model for both.

## Remarks

The source's claims beyond the statement above. In Section 2.2 (p. 10) the source defines $\epsilon$F-models by putting $\epsilon$F-truth in place of $\epsilon$E-truth in condition 1, observes that the set defined there through $\epsilon$F-truth is the complement of the set that the negated formula defines through $\epsilon$E-truth, concludes that a pair is an $\epsilon$E-model exactly when it is an $\epsilon$F-model, and from then on calls such pairs $\epsilon$-models.

## Depends on

- [ε-truth in a structure with a probability measure](epsilon-truth.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Product σ-algebra from coordinate projections](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Sources

- G. Yang, "Computability of validity and satisfiability in probability logics over finite and countable models", *Journal of Applied Non-Classical Logics* 25(4), pp. 324–372, 2015, doi:[10.1080/11663081.2016.1139967](https://doi.org/10.1080/11663081.2016.1139967). The published version was not read; read in arXiv:1410.3059v2 ([arXiv](https://arxiv.org/abs/1410.3059v2)), the latest arXiv version, whose numbering and page numbers are given: Definition 2.1.2, p. 7, and the remark on $\epsilon$F-models in Section 2.2, p. 10.
