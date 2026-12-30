# Well-posed martingale problems give strong Markov families

Let $E$ be a Polish space and $A$ a set of pairs of bounded Borel functions on $E$. Let $\mathcal G=\{(f_k,g_k)\}\subseteq A$ be a countable set of pairs of $A$ such that every $f_k$ is continuous and every pair of $A$ is the bounded-pointwise limit of a sequence in $\mathcal G$. So $\mathcal G$ is a [countable bounded-pointwise core](countable-bounded-pointwise-graph-core-for-marti.md) for $A$ that is contained in $A$. Suppose that for every $x\in E$ the $(A,\delta_x)$ [martingale problem](martingale-problems-generic-definition.md) has exactly one solution law $\mathbb P_x$ on $C([0,\infty),E)$, and that $x\mapsto\mathbb P_x(\Gamma)$ is measurable for every Borel set $\Gamma$ of path space. Let $Y$ be the coordinate process with its natural filtration $(\mathcal F_t)$. Then $(\mathbb P_x)_{x\in E}$ is a strong Markov family: for every $x$, every $\mathbb P_x$-almost surely finite $(\mathcal F_t)$-stopping time $\tau$ and every Borel set $\Gamma$ of path space,

$$\mathbb P_x\bigl((Y_{\tau+t})_{t\ge0}\in\Gamma\bigm|\mathcal F_\tau\bigr)=\mathbb P_{Y_\tau}(\Gamma)\qquad\mathbb P_x\text{-a.s.}$$

For a core that is not contained in $A$ the conclusion can fail; see [the example](a-core-outside-the-graph-without-the-strong-markov-property.md).

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)

## Proof depends on

- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)
- [Existence of measure-valued regular conditional distributions given a sub-σ-algebra](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution-2.md), for the law of the shifted path given $\mathcal F_\tau$
- [Optional stopping theorem in continuous time](../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

First find the place of the theorem in the two cited books, and compare its assumptions on $A$ with those made here. A good expansion gives a page to the step that the conditional law of the shifted path given $\mathcal F_\tau$ solves the martingale problem started at $Y_\tau$.

## Related topics

- [Regular conditional laws of a martingale-problem solution at a stopping time](regular-conditional-laws-of-a-martingale-problem.md)
- [Strong Markov property of the Wright–Fisher diffusion with selection](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/README.md)

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren 233, Springer (1979), <https://books.google.com/books?id=vKC1BwAAQBAJ> (not read; unverified), for the strong Markov property from well-posedness.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (not read; unverified), for martingale problems and the Markov property.
- The form given here and its proof are derived here.
