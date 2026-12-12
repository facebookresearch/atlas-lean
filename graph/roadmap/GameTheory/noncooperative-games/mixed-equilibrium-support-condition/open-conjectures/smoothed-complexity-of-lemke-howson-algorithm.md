# Smoothed polynomial running time of Lemke–Howson pivoting

Does the Lemke–Howson method run in smoothed polynomial time: is the expected number of pivots on a bimatrix game whose payoffs are independently perturbed by Gaussian noise of magnitude $\sigma$ bounded by a polynomial in the game size and $1/\sigma$? A positive answer implies $\mathsf{PPAD}\subseteq\mathsf{RP}$.

Let $A,B\in[-1,1]^{n\times n}$, let $\sigma\in(0,1]$, and let $G,H$ be $n\times n$ matrices with independent standard Gaussian entries. Set $\tilde A=A+\sigma G$ and $\tilde B=B+\sigma H$; with probability $1$ the game $(\tilde A,\tilde B)$ is nondegenerate. For a label $\ell\in[2n]$, let $T_\ell(\tilde A,\tilde B)$ be the number of pivots that the Lemke–Howson method, started at the artificial equilibrium with label $\ell$ dropped, performs before reaching a Nash equilibrium.

The question asks whether there is a polynomial $p$ such that

$$
\mathbb{E}_{G,H}\bigl[T_{\ell}(A+\sigma G,\,B+\sigma H)\bigr]\le p(n,1/\sigma)
$$

for all $n$, all $A,B\in[-1,1]^{n\times n}$, all $\sigma\in(0,1]$ and all labels $\ell$ (or for some fixed rule choosing $\ell$). The worst case over $A,B$ is taken outside the expectation, as in smoothed analysis.

## What would settle it

A proof of the displayed polynomial bound settles it positively. A family of games and noise levels with superpolynomial expected pivot counts settles it negatively; by the conditional result below, such a family exists unless $\mathsf{PPAD}\subseteq\mathsf{RP}$, but an unconditional construction is not known.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Savani and von Stengel construct games on which Lemke–Howson takes exponentially many pivots from every starting label. Chen, Deng and Teng prove that no algorithm computes Nash equilibria of bimatrix games in smoothed polynomial time unless $\mathsf{PPAD}\subseteq\mathsf{RP}$, with noise of magnitude polynomially small in $n$; Boodaghians, Brakensiek, Hopkins and Rubinstein extend PPAD-hardness, under randomized reductions, to noise of constant magnitude. Either result means that a positive answer for Lemke–Howson would put PPAD in randomized polynomial time.

## Depends on

- [Lemke–Howson graph of two labelled polyhedra](../../bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/lemke-howson-graph-of-two-labelled-polyhedra.md)
- [Nash equilibrium of a bimatrix game](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md)

## Proof depends on

None.

## Background

- [Degree structure of the Lemke–Howson graph](../../bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/degree-structure-of-the-lemke-howson-graph.md)
- [Computing a Nash equilibrium of a two-player game is PPAD-complete](../../nash-s-theorem/complexity-of-nash-equilibria-ppad-and-cls/two-player-nash-ppad-complete.md)

## Sources

- Xi Chen, Xiaotie Deng and Shang-Hua Teng, "Settling the Complexity of Computing Two-Player Nash Equilibria", *Journal of the ACM* 56(3) (2009), https://doi.org/10.1145/1516512.1516516.
- Shant Boodaghians, Joshua Brakensiek, Samuel B. Hopkins and Aviad Rubinstein, "Smoothed Complexity of 2-player Nash Equilibria", *FOCS 2020*, https://doi.org/10.1109/FOCS46700.2020.00034.
- Rahul Savani and Bernhard von Stengel, "Hard-to-Solve Bimatrix Games", *Econometrica* 74(2) (2006), https://doi.org/10.1111/j.1468-0262.2006.00667.x.
- Daniel A. Spielman and Shang-Hua Teng, "Smoothed Analysis of Algorithms and Heuristics: Progress and Open Questions", in *Foundations of Computational Mathematics, Santander 2005*, London Mathematical Society Lecture Note Series 331, Cambridge University Press, 2006 (poses the smoothed complexity of Lemke–Howson).
