# Lower semicontinuity of the Kullback–Leibler divergence

Let $X$ be a separable metric space with its Borel σ-algebra. If probability measures $\mu_n \to \mu$ and $\nu_n \to \nu$ weakly on $X$, that is $\int g\, d\mu_n \to \int g\, d\mu$ and $\int g\, d\nu_n \to \int g\, d\nu$ for every bounded continuous $g\colon X \to \mathbb{R}$, then

$$\mathrm{KL}(\mu \,\|\, \nu) \le \liminf_{n \to \infty} \mathrm{KL}(\mu_n \,\|\, \nu_n)$$

in $[0, \infty]$. For example, $X$ may be the path space $C([0, T]; \mathbb{R}^d)$ with the uniform norm.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Kullback–Leibler divergence](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Donsker–Varadhan variational formula](../kl-div-eq-i-sup.md)
- [Donsker–Varadhan formula over bounded continuous functions on a Polish space](donsker-varadhan-formula-over-bounded-continuous-functions.md)
- [Lower semicontinuity of the Kullback–Leibler divergence on a Polish space](lower-semicontinuity-on-a-polish-space.md)

## Expansion

[Lower semicontinuity of the Kullback–Leibler divergence on a Polish space](lower-semicontinuity-on-a-polish-space.md) states the inequality when $X$ is a Polish space, and [Donsker–Varadhan formula over bounded continuous functions on a Polish space](donsker-varadhan-formula-over-bounded-continuous-functions.md) states the variational formula it is derived from, for Polish $X$. A good expansion adds, from a source that proves it, the step from Polish spaces to separable metric spaces, such as the variational formula over bounded continuous functions for probability measures on a separable metric space. Leads:

1. Y. Polyanskiy and Y. Wu state that formula for a normal topological space, for example a metric space (Theorem 4.6, (4.12), p. 72); their proof takes compact sets inside the sets it approximates (pp. 72–73).
2. P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 1.1, on approximating Borel sets from inside by closed sets and from outside by open sets in a metric space.
3. L. Ambrosio, N. Gigli and G. Savaré, Lemma 9.4.3, cited below.

## Sources

- L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of Probability Measures*, Lectures in Mathematics ETH Zürich, Birkhäuser, 2005, Lemma 9.4.3, which states the result on a separable Hilbert space. The separable metric form above, which covers the uniform-norm path space, is not quoted from the book. The lemma is cited for this step in the proof of Theorem 10 (Appendix B.2) of S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023. <https://par.nsf.gov/servlets/purl/10502932>
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, read in the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 4.5, Theorem 4.9, (4.19), p. 78, which states the inequality for a metric space with its Borel σ-algebra and derives it from Theorem 4.6, (4.12), p. 72.
