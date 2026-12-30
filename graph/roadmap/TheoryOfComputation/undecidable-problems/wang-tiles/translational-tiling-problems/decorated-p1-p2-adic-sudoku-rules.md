# Decorated p₁ × p₂-adic Sudoku rules

For two distinct primes $p_1, p_2$, the decorated Sudoku rule of a domino set superposes the $p_1$-adic and $p_2$-adic Sudoku rules with a third digit that records, at the points of low valuation, the pips of a small domino function.

Let $p_1 \ne p_2$ be primes and let $R = (W, R_1, R_2)$ be a *domino set*: a nonempty finite set $W$ of *pips* with sets $R_1, R_2 \subseteq W \times W$ of allowed horizontal and vertical pairs, that is, a [quadrant tiling instance](../quadrant-tiling/quadrant-tiling-problem.md) $(W, R_1, R_2)$ with nonempty tile set $W$. For $t_1, t_2 \in \{0, 1\}$, an *$R$-domino function* on the rectangle $\{0, \dots, t_1\} \times \{0, \dots, t_2\}$ is a map $T$ from that rectangle to $W$ with $(T(s_1, s_2), T(s_1 + 1, s_2)) \in R_1$ and $(T(s_1, s_2), T(s_1, s_2 + 1)) \in R_2$ whenever both points of the pair lie in the rectangle.

The *decorated $p_1 \times p_2$-adic Sudoku rule* $S^R$ is the [Sudoku rule](sudoku-puzzles.md) of width $N = p_1^2 p_2^2$ with digit set $\Sigma = (\mathbb{Z}/p_1\mathbb{Z})^\times \times (\mathbb{Z}/p_2\mathbb{Z})^\times \times W$ consisting of all functions $g = (g_1, g_2, w) \colon \{0, \dots, N - 1\} \to \Sigma$ for which there are

- a [one-variable affine form](affine-forms-modulo-a-prime.md) $n \mapsto an + b$ that is non-degenerate modulo $p_1$ and modulo $p_2$, and
- an $R$-domino function $T$ on $\{0, \dots, t_1\} \times \{0, \dots, t_2\}$, where for $l = 1, 2$ one sets $t_l = 1$ if $\nu_{p_l}(a) = 0$ and $t_l = 0$ otherwise,

such that for every $n \in \{0, \dots, N - 1\}$:

- $g_l(n) = f_{p_l}(an + b)$ for each $l \in \{1, 2\}$ with $\nu_{p_l}(an + b) \le t_l$;
- $w(n) = T(\nu_{p_1}(an + b), \nu_{p_2}(an + b))$ whenever $\nu_{p_1}(an + b) \le t_1$ and $\nu_{p_2}(an + b) \le t_2$.

Here $f_p$ and $\nu_p$ are the [last nonzero digit and the $p$-valuation](p-adic-last-digit-and-valuation.md). An $S^R$-Sudoku solution is written $F = (F_1, F_2, w)$, with $F_l$ taking values in $(\mathbb{Z}/p_l\mathbb{Z})^\times$ and $w$ in $W$.

## Depends on

- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)
- [The quadrant tiling problem](../quadrant-tiling/quadrant-tiling-problem.md)
- [Affine forms modulo a prime](affine-forms-modulo-a-prime.md)
- [The p-adic last nonzero digit and valuation](p-adic-last-digit-and-valuation.md)

## Proof depends on

None.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Definition 5.1 (p. 28), with domino sets, rectangles and domino functions from Definitions 2.1 and 2.2 (pp. 7–8), in the numbering of that version. The source fixes two distinct primes larger than $48$ for all of Section 5 (p. 27), a bound the definition does not use, and lets $n$ run over $1, \dots, N$ in its conditions; the page uses the index set $0, \dots, N - 1$ of the functions $g$.
