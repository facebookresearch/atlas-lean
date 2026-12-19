# Nonemptiness of two-dimensional subshifts of finite type is Π⁰₁-complete

Whether a two-dimensional subshift of finite type, given by its alphabet and its finite set of forbidden patterns, has a configuration is $\Pi^0_1$-complete.

**Theorem.** For an integer $k \ge 1$ and a finite family $\mathcal{F}$ of patterns over the alphabet $\{0, \dots, k-1\}$ with finite domains in $\mathbb{Z}^2$, let $X_{\mathcal{F}} \subseteq \{0, \dots, k-1\}^{\mathbb{Z}^2}$ be the [subshift of finite type](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md) of the configurations in which no pattern of $\mathcal{F}$ appears. Fix a computable injective coding of the pairs $(k, \mathcal{F})$ by natural numbers whose set of codes is decidable. Then the set of codes of pairs with $X_{\mathcal{F}}$ nonempty is $\Pi^0_1$-complete, and the set of codes of pairs with $X_{\mathcal{F}}$ empty is $\Sigma^0_1$-complete, under many-one reductions: a set $C \subseteq \mathbb{N}$ is complete for one of these classes if $C$ lies in the class and, for every set $B$ of the class, there is a total computable $f : \mathbb{N} \to \mathbb{N}$ with $x \in B \iff f(x) \in C$ for all $x \in \mathbb{N}$.

The source states both forms; it cites Berger's thesis for the $\Sigma^0_1$-completeness of emptiness.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [The tiling problem is undecidable](../../undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Every recognizable predicate many-one reduces to the halting set](../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

Membership is the compactness argument of [the tiling problem](../../undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md): $X_{\mathcal{F}}$ is empty exactly when some finite square admits no pattern avoiding $\mathcal{F}$, and each square is checked by finite search, so emptiness is recursively enumerable. Hardness needs more than the undecidability that the linked tiling page states: a complete expansion links a page for the computable many-one reduction from the halting problem to emptiness, which maps a Turing machine to a tile set or subshift of finite type that is empty exactly when the machine halts (Berger's construction, and Robinson's simplified one, as on the tiling page). With the reduction of every recognizable predicate to the halting set, that reduction makes emptiness $\Sigma^0_1$-hard, and nonemptiness, its complement, $\Pi^0_1$-hard.

## Sources

- E. Jeandel and P. Vanier, "Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type", in *30th International Symposium on Theoretical Aspects of Computer Science (STACS 2013)*, Leibniz International Proceedings in Informatics 20, 2013, pp. 490–501, doi:[10.4230/LIPIcs.STACS.2013.490](https://doi.org/10.4230/LIPIcs.STACS.2013.490): the introduction, before Section 1 ("the emptyness problem which is $\Sigma^0_1$-complete", citing Berger) and the proof of Theorem 9 ("knowing whether a SFT is not empty, which is $\Pi^0_1$-complete"), in the numbering of the published version.
