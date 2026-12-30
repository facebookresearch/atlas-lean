# Achieving the ideal rate pair with entanglement is undecidable for game channels

No algorithm decides, given a linear system over $\mathbb{F}_2$, whether senders sharing finite-dimensional entanglement can reach the ideal rate pair $(\log m, \log n)$ on the multiple access channel built from the system's nonlocal game.

**Theorem (Leditzky, Alhejji, Levin and Smith).** Let $Ax = b$ be an $m \times n$ linear system over $\mathbb{F}_2$, and let $V_i = \{j \in [n] : A_{ij} \neq 0\}$ be the variables of equation $i$. Its *linear system game* $G_{\mathrm{LS}}$ is the promise-free [nonlocal game](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md) with question sets $\mathcal{X}_1 = [m]$ and $\mathcal{X}_2 = [n]$, answer sets $\mathcal{Y}_1 = \mathbb{F}_2^n$ and $\mathcal{Y}_2 = \mathbb{F}_2$, and winning set

$$
W = \Bigl\{ (i, j, y, z) : \textstyle\sum_{k \in V_i} y_k = b_i \text{ and } \bigl(j \notin V_i \text{ or } z = y_j\bigr) \Bigr\}.
$$

Let $N_{G_{\mathrm{LS}}}$ be the [multiple access channel of this game](multiple-access-channel-of-a-nonlocal-game.md). It is undecidable to determine, given $A$ and $b$, whether the rate pair $(\log m, \log n)$ belongs to the [entanglement-assisted achievable rate region](entanglement-assisted-rate-region-of-a-multiple-access-channel.md) $\mathcal{C}^{(1)}_{\mathrm{EA}}(N_{G_{\mathrm{LS}}})$ (Proposition 8 of the source).

Every question pair is asked: Alice receives an equation $i$ and answers a full assignment $y$ satisfying it, Bob receives a variable $j$ and answers a bit, and they win automatically when $x_j$ does not occur in equation $i$.

## Depends on

- [Multiple access channel of a nonlocal game](multiple-access-channel-of-a-nonlocal-game.md)
- [Entanglement-assisted rate region of a multiple access channel](entanglement-assisted-rate-region-of-a-multiple-access-channel.md)
- [Two-player nonlocal games: classical and entangled values](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Perfect play of linear system games in the quantum-approximate and finite-dimensional models is undecidable](../../quantum-foundations/tsirelson-problem-and-connes-embedding/perfect-play-in-c-qa-and-c-q-is-undecidable.md) (cited in the proof of Proposition 8 as Corollary 1.3 of Slofstra's paper)
- [Sum-rate bound for a game channel from the uniform winning probability](sum-rate-bound-from-the-winning-probability.md) (Proposition 3, cited in the proof of Proposition 8)

## Expansion

A good expansion adds pages for two steps that the source uses in the proof of Proposition 8: that if $mn\ge2$ and $G_{\mathrm{LS}}$ has no perfect strategy of local dimension $d$, then $(\log m,\log n)$ lies outside the $d$-entanglement-assisted region $\mathcal{C}^{(1)}_{\mathrm{EA},d}(N_{G_{\mathrm{LS}}})$; and that, for systems with no equation $0=1$, this game and the Cleve–Mittal [linear constraint system game](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/linear-constraint-system-games.md) of the same system, in which Alice answers only the variables of her equation and every pair $(i,j)$ with $j\in V_i$ is asked, have perfect finite-dimensional strategies for the same systems.

## Remarks

The source's claims beyond the statement above. For the particular linear system game of Slofstra and Vidick, coding strategies with maximally entangled states of growing local dimension reach rate pairs converging to $(\log m, \log n)$; the pair lies in the closure of $\mathcal{C}^{(1)}_{\mathrm{EA}}(N_{G_{\mathrm{SV}}})$ (Proposition 6 and Corollary 7).

## Sources

- F. Leditzky, M. A. Alhejji, J. Levin and G. Smith, "Playing games with multiple access channels", *Nature Communications* 11, article 1497, 2020, doi:[10.1038/s41467-020-15240-w](https://doi.org/10.1038/s41467-020-15240-w) (not read; unverified); read in arXiv:1909.02479v2, whose numbering is used here: Proposition 8 and its proof (Appendix D), the definition of linear system games at the start of Appendix D, Proposition 3 (sum rate bound), and Proposition 6 and Corollary 7 (the game of Slofstra and Vidick).
- W. Slofstra, "The set of quantum correlations is not closed", *Forum of Mathematics, Pi* 7, e1, 2019, doi:[10.1017/fmp.2018.3](https://doi.org/10.1017/fmp.2018.3); read in the open-access journal version: Corollary 4.
