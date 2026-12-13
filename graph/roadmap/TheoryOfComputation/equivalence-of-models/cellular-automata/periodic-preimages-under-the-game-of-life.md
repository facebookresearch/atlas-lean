# Whether a periodic configuration has a periodic preimage under the Game of Life is Σ⁰₁-complete

For the Game of Life, it is $\Sigma^0_1$-complete whether a given doubly periodic configuration has a doubly periodic preimage, and undecidable even for periodic configurations that are promised to have some preimage.

Let $g$ be the global map on $\{0,1\}^{\mathbb{Z}^2}$ of the Game of Life, the two-dimensional [cellular automaton](cellular-automata-on-z-d.md) with the Moore neighborhood in which a live cell survives with two or three live neighbors and a dead cell becomes live with exactly three. A configuration is *periodic* (totally periodic in the source) if it is invariant under translation by $(m, 0)$ and $(0, n)$ for some positive integers $m, n$, as for [periodic configurations](finite-periodic-and-garden-of-eden-configurations.md); a periodic configuration is given by a period block. A *periodic $g$-preimage* of $x$ is a periodic configuration $y$ with $g(y) = x$. A set is *$\Sigma^0_1$-complete* if it lies in the [arithmetical class $\Sigma_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) and every set in $\Sigma_1$ many-one reduces to it; since $\Sigma_1$ is the class of recursively enumerable sets, this is [m-completeness for the recursively enumerable sets](../../computability/halting-problem-and-rice-s-theorem/many-one-complete.md).

**Theorem (Salo and Törmä).**

1. Given a periodic configuration $x \in \{0,1\}^{\mathbb{Z}^2}$ that has a $g$-preimage, it is undecidable whether $x$ has a periodic $g$-preimage.
2. Given a periodic configuration $x$, it is $\Sigma^0_1$-complete whether $x$ has a periodic $g$-preimage.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [m-complete for the recursively enumerable sets](../../computability/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every subshift of finite type is a split factor of the preimages of a periodic Game of Life configuration](split-factors-of-game-of-life-preimages.md)
- [The periodic domino problem is undecidable on tile sets that tile the plane](periodic-domino-problem-is-undecidable.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Expansion

Given a two-dimensional subshift of finite type $Y$, the [split-factor theorem](split-factors-of-game-of-life-preimages.md) computes an $m \times n$-periodic configuration $x$, a block map $h$ from the preimage set $g^{-1}(x)$, under translations by $m\mathbb{Z} \times n\mathbb{Z}$, onto $Y$, and a block-map section $\chi$ of $h$. If $Y$ is nonempty, $x$ has a $g$-preimage. A periodic point of $Y$ is sent by $\chi$ to a periodic preimage of $x$, and a periodic preimage of $x$ is sent by $h$ to a periodic point of $Y$; so $x$ has a periodic preimage exactly when $Y$ has a periodic point. Hence $Y \mapsto x$ reduces the question whether a nonempty subshift of finite type has a totally periodic point to the question of claim 1. For the lower bound of claim 2 the source uses that this question is $\Sigma^0_1$-hard, citing Theorem 5 of Jeandel's "The periodic domino problem revisited". The upper bound holds because the set of periodic configurations with a periodic preimage is recursively enumerable: search through the periodic configurations $y$ and check $g(y) = x$ on a common period block.

Weak universality alone would not suffice: the section is what transports periodic points.

This page becomes ready once:

- The undecidability of whether a nonempty two-dimensional subshift of finite type has a totally periodic point, with a source that settles it (Salo and Törmä state it in the proof of Theorem 9, citing Jeandel's Theorem 5); for instance, the reduction of the [periodic domino page](periodic-domino-problem-is-undecidable.md) applied to the subshift of finite type of the tilings of $\tau_M$, with a settled statement that the totally periodic points of that subshift are the periodic tilings (proof prerequisite; not yet stated)
- The $\Sigma^0_1$-hardness of the same question, with a source that settles it; for instance, that reduction together with a settled statement that halting of a Turing machine on the empty input is complete for the recursively enumerable sets under many-one reductions (proof prerequisite; not yet stated)

## Remarks

The source's claims beyond the statement above. Theorem 2: "There exists a totally periodic configuration $x \in \{0,1\}^{\mathbb{Z}^2}$ with periods $6210 \times 37800$ that has a $g$-preimage, but no periodic preimage." (Section 6, p. 20.) "We note that Theorem 9 does not follow directly from weak universality, since we cannot prove the existence of a totally periodic preimage without the section." (Section 8, after the proof of Theorem 9, p. 26.)

## Sources

- V. Salo and I. Törmä, "Structure and computability of preimages in the Game of Life", *Theoretical Computer Science* 1042, 2025, article 115237, doi:10.1016/j.tcs.2025.115237; read in arXiv:2308.10198v2: Theorem 9 of the section "Corollaries" with its proof and the remark after it on weak universality, and Theorem 2 with its proof in the section on the Jeandel–Rao tile set.
