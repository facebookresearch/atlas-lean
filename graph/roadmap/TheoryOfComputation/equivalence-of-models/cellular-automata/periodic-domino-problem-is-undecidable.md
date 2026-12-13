# The periodic domino problem is undecidable on tile sets that tile the plane

From a Turing machine one can compute a set of Wang tiles that always tiles the plane, and tiles it periodically exactly when the machine halts on the empty input. So the periodic domino problem is undecidable.

Following the source, a *Wang tile* over a finite set $Q$ of colors is a map $t : \{N, S, E, W\} \to Q$, and a *tile set* is a finite set $\tau$ of Wang tiles, as in [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md). A *tiling* by $\tau$ is a map $c : \mathbb{Z}^2 \to \tau$, written $(i, j) \mapsto c_{i,j}$, with $c_{i,j}(N) = c_{i,j+1}(S)$ and $c_{i,j}(E) = c_{i+1,j}(W)$ for all $i, j \in \mathbb{Z}$. A tiling is *periodic* if some integer $p \ge 1$ satisfies $c_{i,j} = c_{i+p,j} = c_{i,j+p}$ for all $i, j$. The *periodic domino problem* asks, given a tile set, whether it admits a periodic tiling. A Turing machine has a single tape, a start state and a final state, which is its only halting state; it *halts on the empty input* when its run from the start state on the blank tape reaches the final state, that is, when it [halts](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md) on the empty word.

**Theorem (Jeandel).** There is an algorithm that, given a Turing machine $M$, computes a tile set $\tau_M$ such that

1. $\tau_M$ admits a tiling, and
2. $\tau_M$ admits a periodic tiling if and only if $M$ halts on the empty input.

Hence the periodic domino problem is undecidable (Theorem 4).

## Depends on

- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Halting of a single-tape machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Aperiodic tile sets exist](../../undecidable-problems/wang-tiles/aperiodic-tile-sets-exist.md)

## Proof outline

The proof starts from any aperiodic tile set $\tau$, one that admits a tiling but no periodic tiling. Its tiles are called white, and black tiles are added whose north and south edges are black and whose east and west edges carry any color that a white tile has on its east or west edge. A tile set has a horizontally periodic tiling, one with $c_{i,j} = c_{i+p,j}$ for some $p \ge 1$, exactly when it has a periodic one, since two of the at most $|\tau|^p$ rows of period $p$ coincide (Lemma 3 of the source). A horizontally periodic tiling by the white and black tiles consists of white and black columns, and has a black column because $\tau$ is aperiodic.

A second layer, made from a letter-to-letter transducer drawn as Wang tiles, moves one marker a cell to the right on each row and sends it back when it meets a black column. Between two black columns this cuts the tiling into squares bounded by gray rows, and for every $n \ge 3$ there is a periodic tiling whose black columns are $n$ apart. A third layer, made from a transducer that maps each configuration of $M$ to the next one, runs $M$ inside each square, starting from the initial configuration on the empty input on the bottom gray row and requiring the final state on the top one. So a horizontally periodic tiling by $\tau_M$ makes $M$ halt, and if $M$ halts after $n \ge 2$ steps there is a tiling of horizontal period $n + 1$. Every $\tau_M$ tiles the plane: a tiling by $\tau$ with no black column, completed by one tile on each of the other layers that tiles the plane periodically.

## Remarks

The source's claims beyond the statement above. "There exists an algorithm that given a Turing Machine $M$ produces a tileset $\tau_M$ so that – If $M$ does not halt on the empty input, $\tau_M$ is an aperiodic tileset – If $M$ halts on state $q_0$, $\tau_M$ admits a periodic tiling – If $M$ halts on state $q_1$, there is no tiling by $\tau_M$" (Section 3, Theorem 5, credited to [GK72]). "The two following statements are equivalent: (i) there exists an aperiodic tileset (ii) the periodic domino problem is undecidable." (Section 3.) Salo and Törmä, proof of Theorem 9: "Given a nonempty SFT, it is $\Sigma^0_1$-hard, in particular undecidable, whether it contains a totally periodic point".

## Sources

- E. Jeandel, "The periodic domino problem revisited", *Theoretical Computer Science* 411 (2010), no. 44–46, 4010–4016, doi:[10.1016/j.tcs.2010.08.017](https://doi.org/10.1016/j.tcs.2010.08.017); read in the [author's accepted version](https://members.loria.fr/EJeandel/publis/undec.pdf): Section 1 (Wang tiles, tilings, periodic tilings, Problem 2 and Lemma 3), Theorem 4 with its proof in Section 2, the remark in Section 3 that $\tau_M$ always tiles the plane, and Theorem 5.
- V. Salo and I. Törmä, "Structure and computability of preimages in the Game of Life", *Theoretical Computer Science* 1042, 2025, article 115237, doi:10.1016/j.tcs.2025.115237; read in arXiv:2308.10198v2: the proof of Theorem 9 in the section "Corollaries", quoted above.
