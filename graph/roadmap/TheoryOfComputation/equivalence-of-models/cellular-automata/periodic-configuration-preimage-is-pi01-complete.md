# Whether a periodic configuration has a preimage under the Game of Life is Π⁰₁-complete

No algorithm decides whether a given doubly periodic configuration of the Game of Life has a preimage, that is, whether it is not a Garden of Eden; the problem is $\Pi^0_1$-complete.

Let $g : \{0,1\}^{\mathbb{Z}^2} \to \{0,1\}^{\mathbb{Z}^2}$ be the global map of the Game of Life, the two-dimensional [cellular automaton](cellular-automata-on-z-d.md) with the Moore neighborhood in which a live cell survives with two or three live neighbors and a dead cell becomes live with exactly three. A configuration $x$ is *periodic* (in the sense of [periodic configurations](finite-periodic-and-garden-of-eden-configurations.md); the source says totally periodic) if there are positive integers $m, n$ with $x_{(i+m, j)} = x_{(i, j+n)} = x_{(i,j)}$ for all $(i, j)$, and it is given by its $m \times n$ period block. A *$g$-preimage* of $x$ is a configuration $y \in \{0,1\}^{\mathbb{Z}^2}$, not necessarily periodic, with $g(y) = x$.

**Theorem (Salo and Törmä).** It is undecidable, and specifically $\Pi^0_1$-complete, whether a given periodic configuration $x \in \{0,1\}^{\mathbb{Z}^2}$ has a $g$-preimage. Here $x$ is given by its periods $m, n$ and its $m \times n$ period block, coded by a natural number in a fixed computable way, and completeness is under many-one (computable) reductions, as the source describes completeness in its section "Universality".

Membership in $\Pi^0_1$ is the usual compactness argument: $x$ has a preimage exactly when every finite window of $x$ has a locally consistent preimage pattern, and each window is checked by finite search. For hardness, the source computes from a subshift of finite type $Y$ the periodic configuration $x$ of [the split-factor theorem](life-preimages-factor-onto-every-sft.md), which has a $g$-preimage exactly when $Y$ is nonempty, and cites Berger for the undecidability of nonemptiness; the $\Pi^0_1$-hardness then rests on the $\Pi^0_1$-completeness of [nonemptiness of subshifts of finite type](sft-nonemptiness-is-pi01-complete.md).

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every subshift of finite type is a split factor of the preimages of a periodic Game of Life configuration](life-preimages-factor-onto-every-sft.md)
- [Nonemptiness of two-dimensional subshifts of finite type is Π⁰₁-complete](sft-nonemptiness-is-pi01-complete.md)

## Sources

- V. Salo and I. Törmä, "Structure and computability of preimages in the Game of Life", *Theoretical Computer Science* 1042, 2025, article 115237, doi:10.1016/j.tcs.2025.115237; read in arXiv:2308.10198v2: the definitions of the section "Definitions", the description of completeness in the section "Universality" (before Lemma 3), and Theorem 7 and Theorem 8 of the section "Corollaries" with their proofs.
