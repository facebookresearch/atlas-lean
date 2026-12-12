# The periodic domino problem is Σ⁰₁-hard on tile sets that tile the plane

From a Turing machine one can compute a set of Wang tiles that always tiles the plane, and tiles it periodically exactly when the machine halts on the empty input. So whether a nonempty two-dimensional subshift of finite type has a periodic point is $\Sigma^0_1$-hard, and in particular undecidable.

Following the source, a *Wang tile* over a finite set $Q$ of colors is a map $t : \{N, S, E, W\} \to Q$, and a *tile set* is a finite set $\tau$ of Wang tiles, as in [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md). A *tiling* by $\tau$ is a map $c : \mathbb{Z}^2 \to \tau$, written $(i, j) \mapsto c_{i,j}$, with $c_{i,j}(N) = c_{i,j+1}(S)$ and $c_{i,j}(E) = c_{i+1,j}(W)$ for all $i, j \in \mathbb{Z}$. A tiling is *periodic* if some integer $p \ge 1$ satisfies $c_{i,j} = c_{i+p,j} = c_{i,j+p}$ for all $i, j$. The *periodic domino problem* asks, given a tile set, whether it admits a periodic tiling. A Turing machine has a single tape, a start state and a final state, which is its only halting state; it *halts on the empty input* when its run from the start state on the blank tape reaches the final state, that is, when it [halts](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md) on the empty word.

**Theorem (Jeandel).** There is an algorithm that, given a Turing machine $M$, computes a tile set $\tau_M$ such that

1. $\tau_M$ admits a tiling, and
2. $\tau_M$ admits a periodic tiling if and only if $M$ halts on the empty input.

Hence the periodic domino problem is undecidable, also when restricted to tile sets that admit a tiling, and the halting problem on the empty input many-one reduces to that restriction by $M \mapsto \tau_M$.

Salo and Törmä use the theorem in the following form. A tile set $\tau$ defines the [subshift of finite type](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md) $X_\tau \subseteq \tau^{\mathbb{Z}^2}$ of its tilings, whose forbidden patterns are the horizontally and the vertically adjacent pairs of tiles whose shared edges have different colors. A point of a subshift of $C^{\mathbb{Z}^2}$ is *totally periodic* if it is invariant under translation by $(m, 0)$ and by $(0, n)$ for some positive integers $m, n$; the totally periodic points of $X_\tau$ are the periodic tilings by $\tau$ (take $p = mn$). Then: given a nonempty two-dimensional subshift of finite type, by its alphabet and its finite set of forbidden patterns, it is $\Sigma^0_1$-hard, in particular undecidable, whether it contains a totally periodic point. Here $\Sigma^0_1$-hard means that for every set $A \subseteq \mathbb{N}$ in the [arithmetical class $\Sigma_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) there is a computable map $k \mapsto Y_k$ to nonempty subshifts of finite type with $k \in A$ if and only if $Y_k$ has a totally periodic point. This follows from the reduction $M \mapsto \tau_M$ because the halting problem, whether a Turing machine halts on the empty input, is complete under many-one reductions for the recursively enumerable sets, which are the sets in $\Sigma_1$ (Hellouin de Menibus, Lutfalla and Vanier).

## Depends on

- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Halting of a single-tape machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Subshifts of finite type, sofic and effective subshifts](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Aperiodic tile sets exist](../../undecidable-problems/wang-tiles/aperiodic-tile-sets-exist.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Expansion

The proof starts from any aperiodic tile set $\tau$, one that admits a tiling but no periodic tiling. Its tiles are called white, and black tiles are added whose north and south edges are black and whose east and west edges carry any color that a white tile has on its east or west edge. A tile set has a horizontally periodic tiling, one with $c_{i,j} = c_{i+p,j}$ for some $p \ge 1$, exactly when it has a periodic one, since two of the at most $|\tau|^p$ rows of period $p$ coincide (Lemma 3 of the source). A horizontally periodic tiling by the white and black tiles consists of white and black columns, and has a black column because $\tau$ is aperiodic.

A second layer, made from a letter-to-letter transducer drawn as Wang tiles, moves one marker a cell to the right on each row and sends it back when it meets a black column. Between two black columns this cuts the tiling into squares bounded by gray rows, and for every $n \ge 3$ there is a periodic tiling whose black columns are $n$ apart. A third layer, made from a transducer that maps each configuration of $M$ to the next one, runs $M$ inside each square, starting from the initial configuration on the empty input on the bottom gray row and requiring the final state on the top one. So a horizontally periodic tiling by $\tau_M$ makes $M$ halt, and if $M$ halts after $n \ge 2$ steps there is a tiling of horizontal period $n + 1$. Every $\tau_M$ tiles the plane: a tiling by $\tau$ with no black column, completed by one tile on each of the other layers that tiles the plane periodically.

Every set in $\Sigma_1$ is recursively enumerable, and so it many-one reduces to the halting problem on the empty input, which is complete for the recursively enumerable sets; composing that reduction with $M \mapsto \tau_M$ gives the hardness for nonempty subshifts of finite type.

## Remarks

The source's claims beyond the statement above. Theorem 5, credited to Gurevich and Koryakov: "There exists an algorithm that given a Turing Machine $M$ produces a tileset $\tau_M$ so that – If $M$ does not halt on the empty input, $\tau_M$ is an aperiodic tileset – If $M$ halts on state $q_0$, $\tau_M$ admits a periodic tiling – If $M$ halts on state $q_1$, there is no tiling by $\tau_M$". The source gives the main idea of its proof and leaves the details to the reader. Section 3: "The two following statements are equivalent: (i) there exists an aperiodic tileset (ii) the periodic domino problem is undecidable."

## Sources

- E. Jeandel, "The periodic domino problem revisited", *Theoretical Computer Science* 411 (2010), no. 44–46, 4010–4016, doi:[10.1016/j.tcs.2010.08.017](https://doi.org/10.1016/j.tcs.2010.08.017); read in the [author's accepted version](https://members.loria.fr/EJeandel/publis/undec.pdf): Section 1 (Wang tiles, tilings, periodic tilings, Problem 2 and Lemma 3), Theorem 4 with its proof in Section 2, the remark in Section 3 that $\tau_M$ always tiles the plane, and Theorem 5.
- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067 (2026), article 115756, doi:[10.1016/j.tcs.2026.115756](https://doi.org/10.1016/j.tcs.2026.115756); read in the open-access copy hal-04693345v2: Section 2.1 (Computability), which states that the halting problem, whether a Turing machine halts on an empty input tape, is recursively enumerable and complete for the recursively enumerable problems under many-one reductions, that is, $\Sigma^0_1$-complete.
- V. Salo and I. Törmä, "Structure and computability of preimages in the Game of Life", *Theoretical Computer Science* 1042, 2025, article 115237, doi:10.1016/j.tcs.2025.115237; read in arXiv:2308.10198v2: the definitions of subshifts of finite type and Wang tile sets in the section "Definitions", and the proof of Theorem 9 in the section "Corollaries", which states the $\Sigma^0_1$-hardness for nonempty subshifts of finite type and cites Jeandel's Theorem 5 for it. The statement above takes the same hardness from Jeandel's proof of Theorem 4, his remark that $\tau_M$ always tiles the plane, and the completeness of the halting problem on the empty input stated by Hellouin de Menibus, Lutfalla and Vanier.
