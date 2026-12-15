# Player $B$ wins the domino game on $\mathbb{Z}^d$ exactly when $B$ wins on every finite box

Whether the second player wins the two-player domino game on the whole lattice is decided by the games on the finite
boxes $\{-n, \dots, n\}^d$: $B$ wins on $\mathbb{Z}^d$ exactly when $B$ wins on all of them.

**Lemma.** Let $d > 0$, let $(\mathcal{A}, \mathcal{F})$ be an SFT presentation on $\mathbb{Z}^d$, and let
$\Lambda_n = \{-n, \dots, n\}^d$. Then $B$ wins the [domino game](the-two-player-domino-game.md)
$\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ if and only if $B$ wins $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for every $n \ge 1$.
Equivalently, since a player has a [winning strategy](winning-strategies-and-winning-positions.md) exactly when the game
is winning for that player, $A$ has a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ if and only if $A$ has
a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for some $n \ge 1$.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [A player has a winning strategy in the domino game exactly when the game is winning for that player](winning-strategies-and-winning-positions.md)

## Proof depends on

- [A player has a winning strategy in the domino game exactly when the game is winning for that player](winning-strategies-and-winning-positions.md)

## Proof

The argument uses winning positions only. The positions winning for $A$ in $\Gamma(\mathcal{A}, \mathcal{F}, E)$ are built in
stages indexed by ordinals: stage $0$ holds the final positions, and a position enters at the first stage at which its
defining condition holds of the earlier stages. Two facts follow by induction on the stage.

1. *A win of $A$ inside a box survives anything placed outside it.* If $(p, \rho)$ is winning for $A$ in
   $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$, then for every $E \supseteq \Lambda_n$ (a larger box, or $\mathbb{Z}^d$) and
   every finite pattern $q$ with support in $E \setminus \Lambda_n$, the position $(p \cup q, \rho)$ is winning for $A$ in
   $\Gamma(\mathcal{A}, \mathcal{F}, E)$. A final position stays final, since its forbidden pattern stays in place; a
   move of $A$ inside $\Lambda_n$ stays legal; a move of $B$ inside $\Lambda_n$ leads to a position covered by the
   induction; and a move of $B$ outside $\Lambda_n$ adds a tile to $q$ while leaving the box position that a pass would
   leave, which is winning for $A$ at an earlier stage.
2. *A win of $A$ on $\mathbb{Z}^d$ is a win on some box.* If $(p, \rho)$ is winning for $A$ in
   $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$, then it is winning for $A$ in $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for
   some $n$ with $\Lambda_n$ containing the support of $p$. For a final position any such $n$ works, and for a position of
   $A$ the box of the position its winning move leads to works. For a position $(p, B)$, the pass leads to $(p, A)$,
   which by induction is winning for $A$ in some $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_{n_0})$; only finitely many moves of
   $B$ use a cell of $\Lambda_{n_0}$, and by induction each leads to a position winning for $A$ in some box
   $\Lambda_{n_m}$. Let $n$ be the largest of $n_0$ and the $n_m$. In $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$, a move of $B$
   inside $\Lambda_{n_0}$ leads to a position that fact 1, with $q$ empty, makes winning for $A$ there, and the pass and
   every move of $B$ outside $\Lambda_{n_0}$ lead to positions that fact 1, applied to $(p, A)$ in $\Lambda_{n_0}$, makes
   winning for $A$ there. So $(p, B)$ is winning for $A$ in $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$.

If $A$ wins on $\mathbb{Z}^d$, fact 2 at the starting position gives a box on which $A$ wins; if $A$ wins on a box
$\Lambda_n$, fact 1 with $q$ empty and $E = \mathbb{Z}^d$ gives that $A$ wins on $\mathbb{Z}^d$. Since $B$ wins exactly when
$A$ does not, this is the lemma; the equivalent form for strategies follows from the
[equivalence of strategies and winning positions](winning-strategies-and-winning-positions.md). The source proves the
converse direction through a limit of strongly winning strategies on the boxes; the induction on stages above replaces
that limit.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Lemma 1 and its proof in Section 3.1 (Membership), with the numbering of that version.
