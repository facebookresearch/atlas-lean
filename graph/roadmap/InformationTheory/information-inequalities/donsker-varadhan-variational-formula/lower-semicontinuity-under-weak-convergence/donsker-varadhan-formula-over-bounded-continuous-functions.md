# Donsker–Varadhan formula over bounded continuous functions on a Polish space

Let $X$ be a topological space with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), and let $P$ and $Q$ be [probability measures](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $X$. The page assumes that $X$ is Polish: a [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) topological space whose topology is induced by a complete metric. Write $\mathrm{KL}(P \,\|\, Q)$ for the [Kullback–Leibler divergence](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) of $P$ from $Q$ and $\log$ for the natural logarithm. Then

$$\mathrm{KL}(P \,\|\, Q) = \sup_{f} \Bigl( \int_X f \, dP - \log \int_X e^{f} \, dQ \Bigr)$$

in $[0, \infty]$, the supremum being over all bounded continuous functions $f \colon X \to \mathbb{R}$.

## Remarks

Polyanskiy and Wu state the formula for probability measures on a normal topological space, for example a metric space, with its Borel σ-algebra (Theorem 4.6, equation (4.12), p. 72). Their proof approximates simple functions by bounded continuous ones through compact sets inside and open sets around the sets where a simple function is constant, which, they note, exist for finite measures on Polish spaces (pp. 72–73). The page adds the assumption that $X$ is Polish. The source takes $\log$ and $\exp$ to a common base (p. 1); the page takes base $e$.

## Depends on

- [Kullback–Leibler divergence](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)

## Proof depends on

- [Donsker–Varadhan variational formula](../kl-div-eq-i-sup.md)
- [Uniform measurable simple-function approximation](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/exists-simple-func-norm-sub-lt.md)
- [Finite measures on Polish spaces are inner regular](../../../../MeasureTheory/measures/regular-measures/inner-regularity-of-finite-measures-on-polish-spaces/inner-regular-compact-closed-of-finite.md)
- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, read in the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, whose theorem and equation numbers match the printed book: Section 4.3, Theorem 4.6, (4.12), p. 72, with its proof on pp. 72–73; general conventions, p. 1.
