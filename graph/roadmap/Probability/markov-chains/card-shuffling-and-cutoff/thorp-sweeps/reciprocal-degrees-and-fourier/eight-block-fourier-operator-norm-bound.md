# Eight-block Fourier operator-norm bound

Let $d\ge 3$ be an integer, and fix any identification of the $2^d$ binary cube positions with $[8]\times[2^{d-3}]$. Write $G$ for the symmetric group of the positions and $H_i$ for the subgroup permuting the fiber at the $i$th first coordinate and fixing every point outside that fiber. Let $\nu:G\to\mathbb R$ be nonnegative with $\sum_{g\in G}\nu(g)=1$ and assume that

$$
\sum_{h\in H_i}\nu(gh)\le \frac{4|H_i|}{|G|}\qquad(i\in[8],\ g\in G).
$$

For every irreducible unitary representation $\rho$ of $G$ on a finite-dimensional complex Hilbert space of dimension $D$,

$$
\left\|\sum_{g\in G}\nu(g)\rho(g)\right\|_{\mathrm{op}}\le \sqrt{32C_1}\,D^{-5/16},
\qquad C_1=\sup_{n\ge 1}\sum_{\lambda\vdash n}D_\lambda^{-1}.
$$

Here $D_\lambda$ is the dimension of the tabloid Specht module, the span of the translates of the column-alternating base row tabloid for $\lambda$ under $S_n$. The Fourier sum is unnormalized and the cap is on each left coset $gH_i$.

## Remarks

Pointers to the OpenAI formalization: [Claimed statement: `ThorpFirstReciprocal` challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpFirstReciprocal.lean#L205-L226) and [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md); [Claimed statement: the second conjunct of `OAI.Thorp.Current.first_reciprocal_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstMain.lean#L13-L33), supplied by [`OAI.Thorp.Current.eight_block_fourier_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstFourier.lean#L95-L115). The source states this for every positive multiple of 8; this page states the case $n = 2^d$, $d \ge 3$.

The source proves the bound by a direct argument rather than by the route of the proof outline below (Proposition 6.1, pp. 10–11): it restricts $\rho$ to $H_1\times\cdots\times H_8$, splits $V_\rho$ into eight $H$-invariant summands $E_a$ whose $H_a$-types all have degree at most $D^{1/8}$, bounds $\dim W_a\le C_1D^{3/8}$ for the $H_a$-orbit span $W_a$ of a vector of $E_a$, applies the coset cap to the projection onto $\rho(g)W_a$ through Schur's lemma to get $|\langle z,\hat\nu(\rho)u_a\rangle|^2\le 4C_1D^{-5/8}\lVert u_a\rVert^2\lVert z\rVert^2$, and then sums over the eight summands after taking square roots, using $\sum_a\lVert u_a\rVert\le\sqrt8\lVert u\rVert$; the constant $\sqrt{32C_1}$ is $\sqrt4\cdot\sqrt8$ from those last two steps.

The source is an unrefereed preprint.

## Depends on

- [Complementary permutation coset caps](../complementary-permutation-coset-caps.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)

## Proof depends on

- [Squared operator-norm bound from complementary coset caps](../operator-norm-bound-from-complementary-coset-caps.md)
- [Complex Specht modules and their character degrees](specht-polytabloid-character-degrees.md)
- [Uniform bound on reciprocal Specht degree sums](uniform-reciprocal-specht-degree-bound.md)

## Proof outline

This route is derived here; the source proves the bound differently, as the Remarks record.

The eight fibers of the identification with $[8]\times[2^{d-3}]$ partition the positions into $b=8$ nonempty blocks, with $H_i$ the block subgroup of the $i$th fiber, so the hypothesis is the left-coset cap with $B=4$: since $[G:H_i]=|G|/|H_i|$, the displayed bound $4|H_i|/|G|$ is $B/[G:H_i]$. The squared bound for complementary coset caps, specialized at $b=8$, $B=4$ and $u=1$, gives

$$
\left\|\sum_{g}\nu(g)\rho(g)\right\|_{\mathrm{op}}^2\le 8\cdot 4\cdot C(1)\,D^{-1+3/8}=32\,C(1)\,D^{-5/8},
$$

and taking square roots gives the stated bound with $\sqrt{32C(1)}$ and the exponent $-5/16$. Its constant $C(1)=\sup_{n\ge1}\sum_\lambda d_\lambda^{-1}$ indexes the complex irreducibles of $S_n$ by the isotypic components of the left regular representation, taking $d_\lambda$ to be the dimension of one simple summand; identifying those indices with the partitions of $n$ and their degrees with the tabloid Specht degrees $D_\lambda$ turns $C(1)$ into $C_1$, which is finite by the uniform bound on reciprocal Specht degree sums.

## Sources

- [Accompanying manuscript: Optimal-order mixing of the Thorp shuffle](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026/paper.pdf), September 26, 2026, Proposition 6.1, equation (6.3) (p. 10). The source is an unrefereed preprint. The proof outline above is derived here and is not the source's own argument, which the Remarks record; the source's proof occupies pp. 10–11.
- [Comparator and kernel record for `ThorpFirstReciprocal`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L15262)
