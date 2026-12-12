# The fixed-height domino problem with unbounded linear excess is undecidable

Fix an integer $m\ge2$ and a computable unbounded function $f\colon\mathbb N\to\mathbb N$. There is no algorithm which, given a positive integer $n$ and a set

$$
P\subseteq\{0,1\}^{D_{n,m}},\qquad |P|\le nm+f(n)n,
$$

decides whether $V(P)$ is empty. The height $m$ and the function $f$ are fixed outside the input; $n$ and $P$ are the input. The pattern-count bound is non-strict.

## Depends on

- [Subshifts from allowed rectangular patterns](allowed-rectangular-pattern-subshifts.md)

## Proof depends on

- [Wang tiles recode into few binary rectangular patterns](wang-tiles-recode-into-few-binary-rectangular-patterns.md)
- [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. “Corollary 10 naturally raises the question whether the additive term $f(n)n$ can be replaced by some constant, or can at least $f(n)$ in it be replaced by a constant” (Section 7, paragraph beginning with that sentence). At the non-strict baseline $|P|\le nm$, [nonemptiness is decidable](nonemptiness-is-decidable-for-at-most-nm-patterns.md); the source leaves positive constant excess, including a fixed positive coefficient of $n$, open.

## Sources

- J. Kari and E. Moutot, "Decidability and periodicity of low complexity tilings", *Theory of Computing Systems* 67(1):125–148, 2023 (online 2021), doi:10.1007/s00224-021-10063-8; read in arXiv:1904.01267v2: Corollary 10 and its proof in Section 3, and the open-bound discussion in Section 7.
