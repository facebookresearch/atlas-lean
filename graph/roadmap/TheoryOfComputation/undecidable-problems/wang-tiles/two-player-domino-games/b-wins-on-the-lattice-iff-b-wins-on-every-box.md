# Player $B$ wins the domino game on $\mathbb{Z}^d$ exactly when $B$ wins on every finite box

Whether the second player wins the two-player domino game on the whole lattice is decided by the games on the finite
boxes $\{-n, \dots, n\}^d$: $B$ wins on $\mathbb{Z}^d$ exactly when $B$ wins on all of them.

**Lemma.** Let $d > 0$, let $(\mathcal{A}, \mathcal{F})$ be an SFT presentation on $\mathbb{Z}^d$, and let
$\Lambda_n = \{-n, \dots, n\}^d$. Then $B$ wins the [domino game](the-two-player-domino-game.md)
$\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ if and only if $B$ wins $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for every $n \ge 1$.
Equivalently, $A$ has a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ if and only if $A$ has a winning
strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for some $n \ge 1$.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)

## Proof depends on

None.

## Proof

If $B$ has a winning strategy on $\mathbb{Z}^d$, then $B$ wins on $\Lambda_n$ by applying it and passing whenever it names
a cell outside $\Lambda_n$. Conversely, if $B$ wins each finite game $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$, then $B$ has a
strategy $S_n$ there that keeps every position winning for $B$ once it is. Since the set of moves
$\mathbb{Z}^d \times \mathcal{A}$ is not compact, add the pass as a point at infinity, and let $B$ apply a limit strategy
$S_\infty$ of the $S_n$: on each pattern $p$, $S_\infty(p) = (i, a)$ only if $S_n(p) = (i, a)$ for infinitely many $n$, and
$S_\infty(p)$ is a pass only if $S_n(p)$ is a pass for infinitely many $n$ or the moves $S_n(p)$ are arbitrarily far from
$0$. In a finite beginning of a play in which $B$ applies $S_\infty$, $A$ has played only in some box $\Lambda_n$; each
move of $B$ agrees with some $S_k$, $k \ge n$, once moves outside $\Lambda_n$ are read as passes, so every position
reached is winning for $B$ in $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ and none is final.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Lemma 1 and its proof in Section 3.1 (Membership), with the numbering of that version.
