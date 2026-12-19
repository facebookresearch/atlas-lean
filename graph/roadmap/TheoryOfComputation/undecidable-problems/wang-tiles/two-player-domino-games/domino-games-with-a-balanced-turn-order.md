# Deciding the winner of a domino game with a balanced turn order

For a balanced turn order in which the first player moves with frequency $f_A$, deciding the winner of the
non-alternating domino game on $\mathbb{Z}^d$ is at least as hard as the emptiness of subshifts of finite type, and so
undecidable for $d \ge 2$, when $0 < f_A \le 1/2$; for $f_A = 0$ and for $f_A > 1/2$ it is decidable.

**Theorem.** Let $d > 0$, let $s \in \{A, B\}^{\mathbb{N}}$ be a [balanced](non-alternating-domino-games.md) turn order, and let
$f_A(s)$ be the [frequency](non-alternating-domino-games.md) of $A$ in $s$, which the source asserts exists for every
balanced word (its Proposition 5, quoted on the page of definitions).

1. If $0 < f_A(s) \le 1/2$, then the
   [domino problem](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md)
   $\mathrm{DP}(\mathbb{Z}^d)$ of $\mathbb{Z}^d$ with its standard generators, the set of presentations of empty subshifts of
   finite type (which the source calls $\mathrm{codomino}(\mathbb{Z}^d)$),
   [many-one reduces](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the
   [non-alternating domino game problem](non-alternating-domino-games.md) $\mathrm{nadgame}_s(\mathbb{Z}^d)$. Consequently,
   for $d \ge 2$, $\mathrm{nadgame}_s(\mathbb{Z}^d)$ is not
   [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).
2. If $f_A(s) = 0$ or $f_A(s) > 1/2$, then $\mathrm{nadgame}_s(\mathbb{Z}^d)$ is decidable.

The word $s$ is fixed: in the second case, for each such $s$ some algorithm decides, given an SFT presentation
$(\mathcal{A}, \mathcal{F})$ on $\mathbb{Z}^d$, whether $A$ has a winning strategy in $\Gamma_s(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$.

## Depends on

- [Non-alternating domino games and balanced turn orders](non-alternating-domino-games.md)
- [Domino problem of a finitely generated group](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of a subshift of finite type reduces to the domino game](emptiness-reduces-to-the-domino-game.md)
- [Emptiness of subshifts of finite type is $\Sigma^0_1$-complete in dimension at least 2](../emptiness-of-sfts-is-sigma01-complete.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Finite topological spaces are compact](../../../../Topology/compactness/finite-topological-space-compact.md)

## Informally uses

- [Whether the first player can win the domino game within $T$ moves is decidable](winning-within-t-moves-is-decidable.md)

## Expansion

This page is still to expand: the source argues case by case, and each case rests on a construction that has no page
yet.

- If $f_A(s) = 0$, then $A$ occurs at most once in $s$, so $A$ can win only within a bounded number of moves; the
  source's Proposition 4 decides this for every turn order of the form $wB^\omega$, by the method of the
  [bounded-time theorem](winning-within-t-moves-is-decidable.md).
- If $f_A(s) > 1/2$, then $AA$ occurs in $s$ with bounded gaps, and $A$ builds, cell by cell, isolated copies of a
  pattern of $\mathcal{F}$ that $B$ cannot all disturb; so $A$ wins exactly when $\mathcal{F}$ is nonempty, which is decidable.
- If $1/3 < f_A(s) \le 1/2$, the [reduction for alternating play](emptiness-reduces-to-the-domino-game.md) still works.
  When the subshift is nonempty, $B$ plays as in alternating play on each turn that comes right after a turn of $A$
  and passes otherwise; when it is empty, $A$ forces isolated areas in which $B$ has played at most as often as $A$
  and, playing only $\blacksquare$, makes them uniquely interpreted.
- If $0 < f_A(s) \le 1/3$, a variant of the reduction works in which the letters lie in $\mathcal{A}^9 \cup \{\blacksquare\}$ and a
  cell is interpreted by the majority letter among the components that the cells within distance $4$ of it along the
  direction $(1, 0, \dots, 0)$, itself included, assign to it; $B$ can play the majority of these cells around every
  cell, and $A$ wins by compactness when the subshift is empty.
- Turn orders with a single occurrence of $AA$, and those with $0 < f_A(s) \le 1/3$ and a single occurrence of $ABA$, use
  larger neighbourhoods; for the first of these the version of the source read gives only a proof sketch, and in both
  it checks local strategies by computer enumeration.

For $d \ge 2$, $\mathrm{DP}(\mathbb{Z}^d)$ is not decidable, by its
[$\Sigma^0_1$-completeness](../emptiness-of-sfts-is-sigma01-complete.md), where $\Sigma^0_1$ is the class $\Sigma_1$ of the
linked computability pages, and the undecidability of halting, so neither is $\mathrm{nadgame}_s(\mathbb{Z}^d)$.

A good expansion also gives the existence of $f_A(s)$ for every balanced $s$ a page of its own, on a source that proves
it (the source refers to M. Lothaire, *Algebraic Combinatorics on Words*, Chapter 2), and gives each construction a page
of its own: the source's Proposition 4 for turn orders $wB^\omega$; the
strategy by which $A$ builds isolated copies of a forbidden pattern when $f_A(s) > 1/2$; the reduction for
$1/3 < f_A(s) \le 1/2$; its variant with letters in $\mathcal{A}^9 \cup \{\blacksquare\}$ for $0 < f_A(s) \le 1/3$; and the
two cases with a single occurrence of $AA$ or of $ABA$, the first of which needs a settled source for its proof.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Theorem 3 and its proof case by case, with Proposition 4, in Section 5 (Non-alternating play), with the numbering of that version; that version gives the case of a single occurrence of $AA$ as a proof sketch.
