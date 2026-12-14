# Gap preservation for independent set games

Let $\mathcal G=(Q,A,\pi,V)$ be a synchronous nonlocal game with nonempty finite question and answer sets and uniform question distribution. Thus the two players share the finite question set $Q$ and answer set $A$, and $V(q,q;a,a')=1$ if and only if $a=a'$. Write $t=|Q|$; the uniform distribution is

$$
\pi(q,q')=\frac{1}{t^2}\qquad(q,q'\in Q).
$$

The integer $t$ is positive. Write $\omega^*(\mathcal G)$ for the quantum value, the supremum of winning probabilities over finite-dimensional entangled strategies.

Let $\overline{\mathcal G}=(X(\mathcal G),t)$ be the $t$-independent set game for the game graph $X(\mathcal G)$, with its diagonally weighted question distribution. There is a universal constant $\xi>0$, independent of $\mathcal G$, $t$ and $\varepsilon$, such that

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

The equality $\omega^*=1$ refers to the supremum and does not assert that a strategy attains it.

## Remarks

The source's claims beyond the statement above.

> Indeed, the gap $\mathcal O(\frac{\varepsilon^8}{t_x^{4}})$ depends on the number of questions $t_x$ of the games $\mathcal G_x$ which could increase with $|x|$.

— Mančinska, Spaas, Spirig and Vernooij, Section 1, immediately after Theorem A.

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Game graph of a synchronous game](game-graph-of-a-synchronous-game.md)
- [Independent set games](independent-set-games.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)

## Proof depends on

- [Game graph of a synchronous game](game-graph-of-a-synchronous-game.md)
- [Stability of approximate projection-valued measurements](stability-of-approximate-projection-valued-measurements.md)
- [Synchronous correlations have tracial representations](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/tracial-representation-of-synchronous-correlations.md)
- The theorem of Mančinska, Roberson and Varvitsiotis on the game graph in the perfect regime (the source's Theorem 3.1), for the first implication.
- The rounding theorem of Marrakchi and de la Salle for diagonally dominant synchronous games (the source's Theorem 2.4) and the source's Lemma 5.1, for the second implication.

## Expansion

1. State and source, as their own pages, the steps of the source's proof of Theorem A: the perfect-regime theorem of Mančinska, Roberson and Varvitsiotis (the source's Theorem 3.1), the rounding theorem of Marrakchi and de la Salle for diagonally dominant synchronous games (the source's Theorem 2.4), and the source's Lemma 5.1 on the synchronous value of $(X(\mathcal G),t)$.

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 1, Theorem A and the discussion immediately after it; Section 2.2 (quantum value); Section 2.3 (uniform question distribution); Definition 2.6 (the diagonally weighted question distribution); Definition 2.7 (game graph); Section 5, proof of Theorem A (the choice of $\overline{\mathcal G}$ and the universal constant).
