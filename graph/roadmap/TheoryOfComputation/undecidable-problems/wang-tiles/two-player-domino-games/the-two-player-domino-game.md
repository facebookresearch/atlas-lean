# The two-player domino game

In the two-player domino game on a set $E \subseteq \mathbb{Z}^d$, two players take turns either colouring an uncoloured cell
of $E$ or passing; the first player wins as soon as a forbidden pattern appears, and the second wins if this never happens.

**Definitions.** Fix $d > 0$, a finite alphabet $\mathcal{A}$ and a finite set $\mathcal{F}$ of finite patterns over $\mathcal{A}$ on
$\mathbb{Z}^d$, so that $(\mathcal{A}, \mathcal{F})$ presents the
[subshift of finite type](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
$X_{\mathcal{F}} \subseteq \mathcal{A}^{\mathbb{Z}^d}$. A pattern $p$ is a map from a set $\operatorname{supp} p \subseteq \mathbb{Z}^d$, its
support, to $\mathcal{A}$; a pattern $q$ *appears* in a pattern $p$ if there is $i \in \mathbb{Z}^d$ with
$i + \operatorname{supp} q \subseteq \operatorname{supp} p$ and $p_{i+j} = q_j$ for every $j \in \operatorname{supp} q$. For $n \ge 1$ write
$\Lambda_n = \{-n, \dots, n\}^d$.

Let $E \subseteq \mathbb{Z}^d$. The *domino game* $\Gamma(\mathcal{A}, \mathcal{F}, E)$ is played by two players, $A$ and $B$.

- A *position* is a pair $(p, \rho)$ of a pattern $p$ with finite support contained in $E$ and the player
  $\rho \in \{A, B\}$ who is to move.
- In a position $(p, \rho)$ the player $\rho$ makes a *move*: either a *pass*, which leaves $p$ unchanged, or a pair
  $(i, a)$ of an uncoloured cell $i \in E \setminus \operatorname{supp} p$ and a letter $a \in \mathcal{A}$, which extends $p$ by
  $p_i = a$. Then the other player is to move.
- The game starts from the position $(\emptyset, A)$: no cell is coloured and $A$ moves first.
- A position $(p, \rho)$ is *final* if some pattern of $\mathcal{F}$ appears in $p$. The game ends at the first final
  position, and then $A$ wins. If no final position ever occurs, $B$ wins: when $E$ is finite, the game also ends, won
  by $B$, once every cell of $E$ is coloured, and when $E$ is infinite, $B$ wins exactly when the game never ends.

If $\mathcal{F}$ contains the empty pattern, the starting position is already final; if $\mathcal{F}$ is empty, no position is
final and $B$ wins.

*Winning positions* are defined inductively: the positions *winning for $A$* form the least set of positions that
contains every final position, every position $(p, A)$ from which some move of $A$ leads into the set, and every
position $(p, B)$ from which every move of $B$ leads into the set. Every other position is *winning for $B$*. The game
is *winning* for $A$, or $A$ *wins* it, if $(\emptyset, A)$ is winning for $A$; otherwise it is winning for $B$, or $B$
wins it.

A *strategy* for a player assigns a legal move to each position in which that player is to move. The player
*applies* it in a play if each of their moves is the one it assigns, and it is a *winning strategy* if the player wins
every play in which they apply it. That a player has a winning strategy exactly when the game is winning for that
player is [a lemma of its own](winning-strategies-and-winning-positions.md).

The *domino game problem* on $E$, $\mathrm{dgame}(E)$, asks, given an SFT presentation $(\mathcal{A}, \mathcal{F})$ on
$\mathbb{Z}^d$, whether $A$ has a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, E)$.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Section 2.1 (patterns and subshifts of finite type), Section 2.3 (the domino game), Section 2.4 (winning positions and strategies) and Definition 1 (the domino game problem), with the numbering of that version.
