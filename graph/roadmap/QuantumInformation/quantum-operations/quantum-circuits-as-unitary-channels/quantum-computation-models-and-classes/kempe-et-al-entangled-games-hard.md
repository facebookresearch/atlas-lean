# Kempe–Kobayashi–Matsumoto–Toner–Vidick: entangled games are NP-hard to approximate

Kempe, Kobayashi, Matsumoto, Toner and Vidick showed that approximating the entangled value of three-player one-round games to within an inverse-polynomial additive error is NP-hard, by immunizing classical games against entangled provers.

**Theorem (Kempe–Kobayashi–Matsumoto–Toner–Vidick, 2011).** Given the description of a three-player one-round game $G$ (question distribution and predicate, listed explicitly), deciding whether its entangled value $\omega^{\ast}(G)$ equals $1$ or is at most $1 - 1/p(|G|)$, for a suitable polynomial $p$, is NP-hard. Equivalently, $\mathrm{NP} \subseteq \mathrm{MIP}^{\ast}(3, 1)$ with perfect completeness and inverse-polynomial soundness gap.

## Expansion

Starting from an NP-hard family of classical games (for instance from 3-colourability), the construction adds an extra player and consistency checks so that any entangled strategy with high value can be rounded to a classical strategy with comparable value: the extended game forces each prover's answers to be determined by measurements that nearly commute with those of the others, and a careful rounding argument converts near-optimal entangled strategies into near-optimal classical ones, losing only an inverse-polynomial factor.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonlocal games, entangled strategies and the entangled value.
- NP-hardness of approximating classical game values to inverse-polynomial precision.
- The extended-game consistency checks and the rounding of near-commuting measurement strategies.

## Depends on

- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [The class MIP* of languages with entangled two-prover proofs](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-provers-and-the-halting-problem/the-class-mip-star.md)

## Proof depends on

- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [The class MIP* of languages with entangled two-prover proofs](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-provers-and-the-halting-problem/the-class-mip-star.md)

## Sources

- J. Kempe, H. Kobayashi, K. Matsumoto, B. Toner and T. Vidick, “Entangled Games Are Hard to Approximate”, *SIAM Journal on Computing* 40(3) (2011), 848–877, [doi:10.1137/090751293](https://doi.org/10.1137/090751293) (main theorems, stated in Section 1).
