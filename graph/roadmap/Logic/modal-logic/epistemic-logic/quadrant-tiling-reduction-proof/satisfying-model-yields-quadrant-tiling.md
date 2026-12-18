# A model of the reduction formula yields a quadrant tiling

Let $\Gamma$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) and $L \in \{\mathrm{APAL}, \mathrm{GAL}, \mathrm{CAL}\}$. Let $M$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $w$ be a world of $M$ at which the [reduction formula](checkerboard-forcing-formulas.md) $\Phi^L_\Gamma = T_\Gamma \wedge CB_L \wedge \heartsuit$ holds in $L$. Then there is a map $\lambda : \mathbb N^2 \to \Gamma$ such that, for all $(i, j)$:
- the up colour of $\lambda(i, j)$ is the down colour of $\lambda(i, j+1)$;
- the right colour of $\lambda(i, j)$ is the left colour of $\lambda(i+1, j)$.

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [APAL checkerboard forcing](apal-checkerboard-forcing.md)
- [GAL checkerboard forcing](gal-checkerboard-forcing.md)
- [CAL checkerboard forcing](cal-checkerboard-forcing.md)
- [Bounded bisimilarity preserves shallow formulas](../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

The source proves this through its Corollary 6.1, which restates the three forcing lemmas at every centre $w' \sim_e w$. The steps below use only what those lemmas state; in the GAL case, part 2 gives the existential form of the GAL lemma.

- **Finite triangles.** For each $n$, define a map $\tau_n$ from $P_n = \{(i, j) : i + j \le n\}$ to centres in $w$'s edge class, by induction on $i + j$, with $\tau_n(0, 0) = w$.
  - Each value $\tau_n(i+1, j)$ is $9(n - i - j)$-bisimilar to a world in the right-hand neighbour square of $\tau_n(i, j)$.
  - Likewise $\tau_n(i, j+1)$ for the upper neighbour.
  - On the edges of the triangle this uses part 1 of the forcing lemmas. Inside it, the right–up–left–down closure of part 2 makes the right and upper neighbours of a square meet.
- **Reading tiles.** Let $\lambda_n(i, j)$ be the tile that the square agent knows at $\tau_n(i, j)$, given by the conjunct $\mathrm{tile}_\Gamma$ of $T_\Gamma$. The conjunct $\mathrm{match}$ of $T_\Gamma$ and depth-$1$ bisimilarity make the colours of neighbouring tiles match, so $\lambda_n$ is a valid tiling of $P_n$.
- **Limit.** Enumerate $\mathbb N^2$. Choosing at each point a tile that infinitely many of the remaining $\lambda_n$ use there gives a valid tiling of $\mathbb N^2$, as in König's lemma.

## Expansion

The source's derivation of Corollary 6.1 from the three forcing lemmas is not written out in two places, and an expansion supplies both.

- **GAL, part 2.** The source states Corollary 6.1(2) in universal form for all three logics and cites Lemma 5.3 for GAL, whose part 2 gives only an existential form. The construction of $\tau_n$ (pp. 35–36, steps (c)–(d)) uses only a chain ending in such a world, which the existential form supplies. An expansion checks this step.
- **The forcing formula at nearby centres.** Applying the forcing lemmas at a centre $w' \sim_e w$ needs $CB_L$ to hold at $w'$.
  - For $CB_{apa} = K_eK_s(\dots)$ this follows from the edge agent's relation being an equivalence.
  - For $CB_{ga}$ and $CB_{ca}$, which begin with $K_sK_eK_s$, the source only remarks for GAL that the formula is known by the edge agent (p. 34). An expansion derives $CB_L$ at $w'$ from the hypotheses, or adapts the formula.

## Remarks

The limit step is the quadrant analogue of the [compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md), which treats the plane.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2):
  - §6, Corollary 6.1 and its proof, p. 34;
  - Lemma 6.2 and its proof, pp. 34–37 (Figure 6, p. 36; the limit argument, pp. 36–37);
  - Lemma 5.3(2), p. 28;
  - Definition 3.1, p. 12 (the quadrant tiling problem).
