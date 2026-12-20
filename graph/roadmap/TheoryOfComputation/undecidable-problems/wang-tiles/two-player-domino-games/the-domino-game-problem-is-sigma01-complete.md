# Deciding the winner of the two-player domino game is $\Sigma^0_1$-complete in dimension at least 2

For every $d \ge 2$, deciding whether the first player has a winning strategy in the two-player domino game on
$\mathbb{Z}^d$, given the alphabet and the forbidden patterns, is $\Sigma^0_1$-complete, and in particular undecidable.

**Theorem.** Let $d \ge 2$, and code SFT presentations $(\mathcal{A}, \mathcal{F})$ on $\mathbb{Z}^d$ by natural numbers in a
standard computable way. The [domino game problem](the-two-player-domino-game.md) $\mathrm{dgame}(\mathbb{Z}^d)$, which asks
whether $A$ has a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$, is $\Sigma^0_1$-complete under many-one
reductions, where $\Sigma^0_1$ is the class [$\Sigma_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) of
the linked page: it is in $\Sigma_1$, and every predicate $P$ on $\mathbb{N}$ in $\Sigma_1$
[many-one reduces](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to it, by a
computable $f$ with $P(x)$ if and only if $f(x) \in \mathrm{dgame}(\mathbb{Z}^d)$. In particular $\mathrm{dgame}(\mathbb{Z}^d)$ is
not [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of a subshift of finite type reduces to the domino game](emptiness-reduces-to-the-domino-game.md)
- [Emptiness of subshifts of finite type is $\Sigma^0_1$-complete in dimension at least 2](../emptiness-of-sfts-is-sigma01-complete.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

This page is still to expand: its hardness half rests on pages of this folder, but its membership half needs a page
that the graph does not have yet.

- *Hardness.* Every predicate in $\Sigma_1$ many-one reduces to $\mathrm{DP}(\mathbb{Z}^d)$, the set of presentations of
  empty subshifts of finite type on $\mathbb{Z}^d$, by the
  [$\Sigma^0_1$-completeness of emptiness](../emptiness-of-sfts-is-sigma01-complete.md), and $\mathrm{DP}(\mathbb{Z}^d)$
  many-one reduces to $\mathrm{dgame}(\mathbb{Z}^d)$ by the [reduction to the domino game](emptiness-reduces-to-the-domino-game.md);
  composing the two computable maps gives the reduction. The halting predicate is recursively enumerable, hence in
  $\Sigma_1$, so it reduces to $\mathrm{dgame}(\mathbb{Z}^d)$, and a decision procedure for $\mathrm{dgame}(\mathbb{Z}^d)$ would
  decide halting, which is impossible.
- *Membership.* The source derives $\mathrm{dgame}(\mathbb{Z}^d) \in \Sigma^0_1$ (its Proposition 1) from its Lemma 1: $B$ wins
  $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ exactly when $B$ wins $\Gamma(\mathcal{A}, \mathcal{F}, \{-n, \dots, n\}^d)$ for every
  $n \ge 1$; given that, a win of $A$ is found by searching the finite games on the boxes. The published proof of
  Lemma 1 does not close: its converse direction needs every position winning for $B$ on a smaller box to stay winning
  for $B$ on a larger one. A good expansion gives Lemma 1 and Proposition 1 pages of their own, resting on a source
  whose argument proves Lemma 1 in both directions.

## Remarks

The source's claims beyond the statement above. Section 6 (Remarks and open questions), under "Complexity for
$d = 1$": "Conjecture 2. The Domino game problem is decidable on $\mathbb{Z}$."

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Theorem 1 of Section 3 (Complexity of the Domino game problem), proved by Propositions 1 (membership) and 2 (hardness), Section 2.2 for the classes and reductions, and Conjecture 2 in Section 6, with the numbering of that version.
