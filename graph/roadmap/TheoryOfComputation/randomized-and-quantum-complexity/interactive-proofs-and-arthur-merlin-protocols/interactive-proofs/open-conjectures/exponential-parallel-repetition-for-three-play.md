# Exponential decay under parallel repetition of three-player games

Raz's parallel repetition theorem gives exponential decay of the value of repeated two-player one-round games with value below $1$. The open question asks whether the same holds for three players: does $\operatorname{val}(G^{\otimes n})\le 2^{-cn}$ hold for some $c=c(G)>0$ and every $n$?

A three-player one-round game $G = (X_1, X_2, X_3, A_1, A_2, A_3, \mu, V)$ consists of finite nonempty question sets $X_j$ and answer sets $A_j$, a probability distribution $\mu$ on $X_1 \times X_2 \times X_3$, and a predicate $V : (X_1 \times X_2 \times X_3) \times (A_1 \times A_2 \times A_3) \to \{0,1\}$. The referee samples $(x_1, x_2, x_3) \sim \mu$ and sends $x_j$ to player $j$, who answers $a_j(x_j)$ using a map $a_j : X_j \to A_j$; the players win if $V(x, a_1(x_1), a_2(x_2), a_3(x_3)) = 1$. The value $\operatorname{val}(G)$ is the largest winning probability over all such triples of maps (shared randomness does not increase it). The $n$-fold parallel repetition $G^{\otimes n}$ samples $n$ independent question triples from $\mu$, sends player $j$ its $n$ questions, receives a vector in $A_j^n$ from each player, and declares a win if and only if $V$ holds in every coordinate; each player's answer in one coordinate may depend on all of its $n$ questions.

**Conjecture.** For every three-player game $G$ with $\operatorname{val}(G) < 1$ there is $c = c(G) > 0$ such that for every $n \ge 1$,

$$
\operatorname{val}\bigl(G^{\otimes n}\bigr) \le 2^{-cn}.
$$

Boundary cases: if $\operatorname{val}(G) = 1$ then $\operatorname{val}(G^{\otimes n}) = 1$ for every $n$, so the hypothesis $\operatorname{val}(G) < 1$ cannot be dropped. Since $\operatorname{val}(G^{\otimes n}) \le \operatorname{val}(G) < 1$ for every $n \ge 1$, an estimate $\operatorname{val}(G^{\otimes n}) \le C\,2^{-c'n}$ for large $n$ gives the stated form with a smaller $c$. The analogous statement for two players is Raz's theorem.

## Depends on

- [Two-prover one-round games](../../../../computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Parallel repetition of a two-prover game](../../../../computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/parallel-repetition-of-a-game.md)

## Proof depends on

None.

## What would settle it

A proof of exponential decay for every three-player game with value below $1$ settles it positively. A single three-player game with $\operatorname{val}(G) < 1$ whose repeated values satisfy $\operatorname{val}(G^{\otimes n}) \ge 2^{-o(n)}$ along a subsequence refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Verbitsky showed, through the density Hales–Jewett theorem, that $\operatorname{val}(G^{\otimes n}) \to 0$, with an extremely slow rate. Dinur, Harsha, Venkat and Yuen proved exponential decay for games with a connectivity (expansion) property and singled out the GHZ game as a game outside its reach. Exponential decay is now known for the GHZ game (Braverman, Khot and Minzer), and an unrefereed 2024 preprint of Bhangale, Braverman, Khot, Liu and Minzer claims it for three-player XOR games whose question distribution admits no Abelian embedding into $(\mathbb{Z}, +)$. Girish, Holmgren, Mittal, Raz and Zhan proved a parallel repetition theorem for all three-player games over a binary alphabet, an ECCC technical report of Bhangale, Braverman, Khot, Liu, Minzer and Mittal (unrefereed in the version cited) claims iterated-logarithm decay for all three-player games whose question distribution is pairwise connected, and an ECCC technical report of Lovett, Liu and Mittal (unrefereed in the version cited) claims $\exp(-n^{c})$ decay for games with the support of the GHZ game.

## Sources

- I. Dinur, P. Harsha, R. Venkat and H. Yuen, "Multiplayer parallel repetition for expander games", ITCS 2017; [arXiv:1610.08349v2](https://arxiv.org/abs/1610.08349v2), which states the three-or-more-player question as open.
- O. Verbitsky, "Towards the parallel repetition conjecture", *Theoretical Computer Science* (1996).
- M. Braverman, S. Khot and D. Minzer, "Parallel repetition for the GHZ game: exponential decay", FOCS 2023; arXiv:2211.13741v1.
- U. Girish, J. Holmgren, K. Mittal, R. Raz and W. Zhan, "Parallel repetition for all 3-player games over binary alphabet", STOC 2022; [arXiv:2202.06826](https://arxiv.org/abs/2202.06826).
- A. Bhangale, M. Braverman, S. Khot, Y. P. Liu and D. Minzer, "Parallel repetition for 3-player XOR games", preprint, arXiv:2408.09352. The source is an unrefereed preprint.
- A. Bhangale, M. Braverman, S. Khot, Y. P. Liu, D. Minzer and K. Mittal, "An analytical approach to parallel repetition via CSP inverse theorems", ECCC TR25-173, [https://eccc.weizmann.ac.il/report/2025/173/](https://eccc.weizmann.ac.il/report/2025/173/). The source is an unrefereed technical report.
- S. Lovett, Y. P. Liu and K. Mittal, "Improved parallel repetition for GHZ-supported games via spreadness", ECCC TR26-019, [https://eccc.weizmann.ac.il/report/2026/019](https://eccc.weizmann.ac.il/report/2026/019). The source is an unrefereed technical report.
