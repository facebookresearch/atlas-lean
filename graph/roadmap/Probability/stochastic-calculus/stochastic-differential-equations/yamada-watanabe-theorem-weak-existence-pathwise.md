# Yamada–Watanabe theorem: weak existence and pathwise uniqueness

For the one-dimensional equation $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ with Borel coefficients, with [weak solutions and pathwise uniqueness](gluing-two-weak-solutions-over-a-common-initial.md) as defined there, suppose that pathwise uniqueness holds and that a weak solution exists with initial law $\mu$. Then:

1. uniqueness in law holds: any two weak solutions with $X_0\sim\mu$, on possibly different filtered spaces, have the same law of $(X_0,B,X)$, in particular of $X$;
2. there is a measurable map $F:\mathbb R\times W\to W$, [causal modulo the law of $(X_0,B)$](causal-nonanticipating-version-of-the-strong-sol.md), such that on every filtered probability space satisfying the usual conditions with an $\mathcal F_0$-measurable $\xi\sim\mu$ and an $(\mathcal F_t)$-Brownian motion $B$, the process $F(\xi,B)$ is a strong solution with initial value $\xi$, and every weak solution there with the same $\xi$ and $B$ is indistinguishable from it.

## Depends on

- [Weak solutions, path space and pathwise uniqueness](gluing-two-weak-solutions-over-a-common-initial.md)
- [Strong solutions as functions of the initial value and Brownian motion](strong-solution-as-a-function-of-the-inputs.md)
- [Causality modulo the input law and the usual conditions](causal-nonanticipating-version-of-the-strong-sol.md)
- [Filtrations and adapted processes](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Standard Brownian motion in dimension one](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Independent increments with respect to a filtration](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/bm-indep-increments.md)

## Proof depends on

- [Wiener law on the space of continuous real paths](wiener-law-on-continuous-real-paths.md)
- [Evaluations generate the Borel σ-algebra on a continuous function space](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Independence of the centered future path from the present](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/indep-bm-centered-shift.md)
- [Independence of σ-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Regular conditional distribution in kernel form](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Existence of regular conditional distributions](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Gluing two weak solutions over a common initial value and Brownian motion](gluing-two-weak-solutions-over-a-common-initial.md)
- [Pathwise equality under gluing gives a measurable strong-solution functional](pathwise-equality-under-gluing-gives-a-measurabl.md)
- [Measurable maps preserve equality in distribution](measurable-maps-preserve-equality-in-distribution.md)
- [Causal version of the strong-solution functional](causal-nonanticipating-version-of-the-strong-sol.md)

## Related result

- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)

## Sources

- M. Barczy, Z. Li and G. Pap, *Yamada–Watanabe results for stochastic differential equations with jumps*, International Journal of Stochastic Analysis 2015, Article 460472. Version read: [arXiv:1312.4485v3](https://arxiv.org/abs/1312.4485v3), Brownian case of (1.1) on p. 2; Definition 3.1, Remark 3.4 and Definition 3.5, pp. 6–9; §4, pp. 11–16, especially (4.7)–(4.8); Lemma 5.3, Remark 5.4, Corollary 5.5 and Theorem 5.6 with proof, pp. 21–29. The paper assumes the usual conditions in its definition of a weak solution.
- T. G. Kurtz, *Weak and strong solutions of general stochastic models*, Electronic Communications in Probability 19 (2014), no. 58, 1–16. Version read: [arXiv:1305.6747v2](https://arxiv.org/abs/1305.6747v2), §1, Itô inputs and outputs, Definition 1.2 and following paragraph, Definition 1.4 and Theorem 1.5 with proof, pp. 2–4; §2, Definition 2.1, Definition 2.9, Lemmas 2.10–2.12 and Proposition 2.13, pp. 5, 7–9.
- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, main theorem (not read; unverified).
- N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed., North-Holland, 1989, <https://books.google.com/books?id=QZbOBQAAQBAJ>, textbook exposition (topic) (not read; unverified).
- Wikipedia contributors, *Yamada–Watanabe theorem*, <https://en.wikipedia.org/wiki/Yamada%E2%80%93Watanabe_theorem>, section "Theorem" (not read; unverified).
