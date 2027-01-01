# Gap preservation for independent set games

Let $\mathcal G=(Q,A,\pi,V)$ be a [synchronous nonlocal game](game-graph-of-a-synchronous-game.md) with nonempty finite question and answer sets and uniform question distribution. Write $t=|Q|$; the uniform distribution is

$$
\pi(q,q')=\frac{1}{t^2}\qquad(q,q'\in Q).
$$

The integer $t$ is positive. Write $\omega^*(\mathcal G)$ for the [entangled value](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md) of $\mathcal G$.

Let $\overline{\mathcal G}=(X(\mathcal G),t)$ be the [$t$-independent set game](independent-set-games.md) for the [game graph](game-graph-of-a-synchronous-game.md) $X(\mathcal G)$, with its diagonally weighted question distribution. There is a universal constant $\xi>0$, independent of $\mathcal G$, $t$ and $\varepsilon$, such that

$$
\omega^*(\mathcal G)=1
\quad\Longrightarrow\quad
\omega^*(\overline{\mathcal G})=1,
$$

and, for every $\varepsilon>0$,

$$
\omega^*(\mathcal G)<1-\varepsilon
\quad\Longrightarrow\quad
\omega^*(\overline{\mathcal G})
<
1-\xi\,\frac{\varepsilon^8}{t^4}.
$$

The equality $\omega^*=1$ refers to the supremum and does not assert that a strategy attains it. For the density-matrix formulation, see [Entangled game value and parallel repetition](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/two-player-quantum-parallel-repetition/entangled-game-value-and-repetition.md).

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Game graph of a synchronous game](game-graph-of-a-synchronous-game.md)
- [Independent set games](independent-set-games.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)

## Proof depends on

- [Stability of approximate projection-valued measurements](stability-of-approximate-projection-valued-measurements.md)
- [Synchronous correlations have tracial representations](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/tracial-representation-of-synchronous-correlations.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Diagonally dominant question distributions](diagonally-dominant-question-distributions.md)
- [Synchronous quantum strategies and value](synchronous-quantum-value.md)

## Expansion

- Prove that if a synchronous game with a [$C$-diagonally dominant question distribution](diagonally-dominant-question-distributions.md) has $\omega^*\ge 1-\varepsilon$, then its [synchronous quantum value](synchronous-quantum-value.md) $\omega_s^*$ is at least $1-O((\varepsilon/C)^{1/4})$ (used without proof in Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, Theorem 2.4, citing A. Marrakchi and M. de la Salle, “Almost synchronous correlations and Tomita–Takesaki theory”, 2023).
- Prove that there is a universal constant $\zeta>0$ such that, for every synchronous game $\mathcal G$ with uniform question distribution and $t=|Q|$ questions and every sufficiently small $\varepsilon>0$, $\omega^*_s(\mathcal G)<1-\varepsilon$ implies $\omega^*_s(\overline{\mathcal G})<1-\zeta\varepsilon^2/t$ (Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, Lemma 5.1).
- Prove that $\omega^*(\mathcal G)=1$ implies $\omega^*(\overline{\mathcal G})=1$ (stated without proof in Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, Remark 3.2).

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 1, Theorem A; Section 2.2 (quantum value); Section 2.3 (uniform question distribution); Definition 2.6 (the diagonally weighted question distribution); Definition 2.7 (game graph); Section 5, proof of Theorem A.
- A. Marrakchi and M. de la Salle, *Almost synchronous correlations and Tomita–Takesaki theory*, preprint, arXiv:2307.08129, 2023, <https://arxiv.org/abs/2307.08129>.
- arXiv:2505.05253v2 (2025), read; published as L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, FOCS 2025, pp. 1074–1090.
