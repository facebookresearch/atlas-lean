# A model of the reduction formula yields a quadrant tiling

Let $\Gamma$ be a finite set of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) and $L \in \{\mathrm{APAL}, \mathrm{GAL}, \mathrm{CAL}\}$. Let $M$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $w$ be a world of $M$ at which the [reduction formula](checkerboard-forcing-formulas.md) $\Phi^L_\Gamma = T_\Gamma \wedge CB_L \wedge \heartsuit$ holds in $L$. Then there is a map $\lambda : \mathbb N^2 \to \Gamma$ such that, for all $(i, j)$:
- the up colour of $\lambda(i, j)$ is the down colour of $\lambda(i, j+1)$;
- the right colour of $\lambda(i, j)$ is the left colour of $\lambda(i+1, j)$.

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [APAL checkerboard forcing](apal-checkerboard-forcing.md)
- [GAL checkerboard forcing](gal-checkerboard-forcing.md)
- [CAL checkerboard forcing](cal-checkerboard-forcing.md)
- [Epistemic formula for the local checkerboard structure](checkerboard-local-formula.md)
- [Bounded bisimilarity of worlds](../../../bisimulation/bounded-bisimilarity.md)
- [Bounded bisimilarity preserves shallow formulas](../../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

The source proves this through its Corollary 6.1, which restates the three forcing lemmas at every centre $w' \sim_e w$. The steps below use only what those lemmas state here; for GAL and CAL parts 1 and 2 give the existence of one suitable world, not a claim about every centre. The lemmas can be applied at every centre in $w$'s edge class, because each formula $CB_L$ begins with $K_e$.

- **Finite triangles.** For each $n$, define a map $\tau_n$ from $P_n = \{(i, j) : i + j \le n\}$ to centres in $w$'s edge class, row by row, with $\tau_n(0, 0) = w$.
  - Each value $\tau_n(i+1, j)$ is $9(n - i - j)$-bisimilar to a world in a right-hand neighbour square of $\tau_n(i, j)$.
  - Likewise $\tau_n(i, j+1)$ for an upper neighbour.
  - These neighbour squares exist by the conjuncts $r \to \hat K_e \ell$ and $u \to \hat K_e d$ of the [local checkerboard formula](checkerboard-local-formula.md).
  - The construction gives at least these depths. Let $k_j = 9n + 3(n - j)$. Neighbours within row $j$ are matched to depth $k_j$, and a neighbour in row $j + 1$ above one in row $j$ to depth $k_{j+1} = k_j - 3$.
- **Copying a step.** Let $z$ and $z'$ be $(k+3)$-bisimilar, and let a step through two facing sides lead from $z$ to a world $z_1$ of the next square. Then a step in the same direction leads from $z'$ to a world that is $k$-bisimilar to $z_1$, because each of the three moves $\sim_s$, $\sim_e$ and $\sim_s$ costs one level.
- **The rows.** Choose the bottom row from left to right, each centre by part 1 of the forcing lemmas at the one before it. Choose each further row, which has one square less, from right to left. Its last centre comes from part 1 at the centre below it. For the others let $x = \tau_n(i, j)$, $b = \tau_n(i+1, j)$ and $c = \tau_n(i+1, j+1)$ be chosen, and let $m = k_{j+1}$. Then $y = \tau_n(i, j+1)$ is found with the right–up–left–down closure of part 2:
  1. A right-hand neighbour square $Q$ of $x$ has a world that is $(m+3)$-bisimilar to $b$. Copy the step from $b$ up to a world that is $m$-bisimilar to $c$, now starting from this world of $Q$. This gives an upper neighbour square $R$ of $Q$ with a world that is $m$-bisimilar to $c$.
  2. The left side of $Q$ faces a right side, that of $x$'s square. By the clause $E_1$ of $\mathrm{local}$ every left side in $R$ then faces a right side too, and $R$ has a left side, because $c$'s square has one and $m \ge 1$. Let $P$ be a square whose right side faces it. By part 3, $P$ has a world that is $(m+3)$-bisimilar to a centre $y$ in $w$'s edge class, so it also has a lower side.
  3. By part 2 at $x$, the lower side of $P$ faces the upper side of a square that has a world $(m+3)$-bisimilar to $x$.
  4. Copy two more steps: the one from this last square up to $P$, now starting from $x$, and the one from $P$ to the right into $R$, now starting from $y$. So $y$ is $m$-bisimilar to a world in an upper neighbour square of $x$, and $c$ is $m$-bisimilar to a world in a right-hand neighbour square of $y$.
- **Reading tiles.** Let $\lambda_n(i, j)$ be the tile that the square agent knows at $\tau_n(i, j)$, given by the conjunct $\mathrm{tile}_\Gamma$ of $T_\Gamma$. The conjunct $\mathrm{match}$ of $T_\Gamma$ and depth-$1$ bisimilarity make the colours of neighbouring tiles match, so $\lambda_n$ is a valid tiling of $P_n$.
- **Limit.** Enumerate $\mathbb N^2$. Choosing at each point a tile that infinitely many of the remaining $\lambda_n$ use there gives a valid tiling of $\mathbb N^2$, as in König's lemma.

## Expansion

The source's derivation of Corollary 6.1 from the three forcing lemmas is not written out in two places, and its construction of $\tau_n$ takes another order. The steps above settle these points as follows.

- **GAL and CAL, part 2.** The source states Corollary 6.1(2) in universal form for all three logics and cites Lemma 5.3 for GAL, whose part 2 gives only an existential form. The [CAL lemma](cal-checkerboard-forcing.md) has the same form here. The construction of $\tau_n$ (pp. 35–36, steps (c)–(d)) uses only a chain ending in such a world, which the existential form supplies: above, only step 3 uses part 2, and it needs one such chain.
- **The forcing formula at nearby centres.** Applying the forcing lemmas at a centre $w' \sim_e w$ needs $CB_L$ to hold at $w'$.
  - All three formulas begin with $K_e$ here, so this follows from the edge agent's relation being an equivalence.
  - In the source $CB_{ga}$ and $CB_{ca}$ begin with $K_sK_eK_s$, and it only remarks for GAL that the formula is known by the edge agent (p. 34). For CAL this prefix does not suffice; see the remarks on the [forcing formulas](checkerboard-forcing-formulas.md).
- **The order of the construction.** The source chooses $\tau_n$ by induction on $i + j$, with $\tau_n(i+1, j)$ matched in a square to the left of $\tau_n(i, j)$ (pp. 35–36). But a square need not have a left neighbour, as the square $(0, 0)$ of the [checkerboard model](../wang-tiling-checkerboard-model.md) shows. Right-hand and upper neighbours exist for every square that is reached here, but part 2 does not say that a right-hand and an upper neighbour of the same square that were chosen independently have a common neighbour. This is why the rows are built from right to left.

## Remarks

The limit step is the quadrant analogue of the [compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md), which treats the plane.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2):
  - §6, Corollary 6.1 and its proof, p. 34;
  - Lemma 6.2 and its proof, pp. 34–37 (Figure 6, p. 36; the limit argument, pp. 36–37);
  - Lemma 5.3(2), p. 28;
  - Definition 3.1, p. 12 (the quadrant tiling problem).
