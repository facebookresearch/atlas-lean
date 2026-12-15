# Lower semicontinuity of the Kullback–Leibler divergence on a Polish space

Let $X$ be a Polish space, that is, a [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) topological space whose topology is induced by a complete metric, with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md). Let $P$, $Q$ and $P_n$, $Q_n$ for $n \ge 1$ be [probability measures](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $X$ such that $P_n \to P$ and $Q_n \to Q$ [weakly](weak-convergence-of-probability-measures.md), that is, $\int f \, dP_n \to \int f \, dP$ and $\int f \, dQ_n \to \int f \, dQ$ for every bounded continuous $f \colon X \to \mathbb{R}$. Then the [Kullback–Leibler divergence](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) satisfies

$$\mathrm{KL}(P \,\|\, Q) \le \liminf_{n \to \infty} \mathrm{KL}(P_n \,\|\, Q_n)$$

in $[0, \infty]$.

## Remarks

The source states: "Theorem 19. Suppose that $\mathcal{X}$ is a Polish space. Then for any order $\alpha \in (0, \infty]$, $D_\alpha(P\|Q)$ is a lower semi-continuous function of the pair $(P, Q)$ in the weak topology." Its proof opens: "Let $P_1, P_2, \ldots$ and $Q_1, Q_2, \ldots$ be sequences of distributions that weakly converge to $P$ and $Q$, respectively. We need to show that $\liminf_{n \to \infty} D_\alpha(P_n\|Q_n) \ge D_\alpha(P\|Q)$. (36)" (van Erven and Harremoës, Section III.D, p. 12). The page states the order $\alpha = 1$: "$D_1(P\|Q) = D(P\|Q)$. (17)" (Theorem 5, p. 6), where $D(P\|Q)$ is "the Kullback-Leibler divergence of $P$ from $Q$, which is defined as $D(P\|Q) = \int p \ln \frac{p}{q} \, \mathrm{d}\mu$" (p. 6). Polyanskiy and Wu state the inequality for a metric space with its Borel σ-algebra and derive it from their Theorem 4.6, equation (4.12) (Theorem 4.9 and its proof, p. 78); against that statement the page adds the assumption that $X$ is Polish.

## Depends on

- [Kullback–Leibler divergence](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Weak convergence of probability measures on a Polish space](weak-convergence-of-probability-measures.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Donsker–Varadhan formula over bounded continuous functions on a Polish space](donsker-varadhan-formula-over-bounded-continuous-functions.md)

## Sources

- T. van Erven and P. Harremoës, "Rényi divergence and Kullback–Leibler divergence", *IEEE Transactions on Information Theory* 60 (2014) 3797–3820, read in arXiv:1206.2459v2 (24 April 2014), <https://arxiv.org/abs/1206.2459v2>: Section II.C, Theorem 5, (17), p. 6; Section III.D, Theorem 19 and its proof, (36), p. 12.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, read in the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 4.5, Theorem 4.9, (4.19), and its proof, p. 78.
