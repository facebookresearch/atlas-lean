# The domino game problem on $\mathbb{Z}^d$ is in $\Sigma^0_1$

For every $d > 0$, the set of subshift-of-finite-type presentations for which the first player wins the two-player
domino game on $\mathbb{Z}^d$ is recursively enumerable: a win of $A$ is witnessed on a finite box.

**Proposition.** Let $d > 0$, and code SFT presentations $(\mathcal{A}, \mathcal{F})$ on $\mathbb{Z}^d$ by natural numbers in a
standard computable way. The [domino game problem](the-two-player-domino-game.md) $\mathrm{dgame}(\mathbb{Z}^d)$, the set of
codes of presentations $(\mathcal{A}, \mathcal{F})$ for which $A$ has a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$, is
in $\Sigma^0_1$, the class [$\Sigma_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) of the linked page: there is a computable predicate $Q$ on
$\mathbb{N}$ such that a code $x$ lies in $\mathrm{dgame}(\mathbb{Z}^d)$ if and only if $Q(\langle x, n \rangle)$ holds for some
$n \in \mathbb{N}$.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [A player has a winning strategy in the domino game exactly when the game is winning for that player](winning-strategies-and-winning-positions.md)
- [Player $B$ wins the domino game on $\mathbb{Z}^d$ exactly when $B$ wins on every finite box](b-wins-on-the-lattice-iff-b-wins-on-every-box.md)

## Proof

By the [lemma on finite boxes](b-wins-on-the-lattice-iff-b-wins-on-every-box.md) and the
[equivalence of strategies and winning positions](winning-strategies-and-winning-positions.md), $A$ has a winning strategy on
$\mathbb{Z}^d$ if and only if the starting position is winning for $A$ on some box $\Lambda_n = \{-n, \dots, n\}^d$. The game on $\Lambda_n$ has finitely
many positions, so whether its starting position is winning for $A$ is computable from $(\mathcal{A}, \mathcal{F})$ and $n$,
by computing the least set of positions closed under the rules that define winning positions.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Section 2.2 (the classes $\Sigma^0_1$ and $\Pi^0_1$ and the coding of inputs) and Proposition 1 in Section 3.1 (Membership), with the numbering of that version.
