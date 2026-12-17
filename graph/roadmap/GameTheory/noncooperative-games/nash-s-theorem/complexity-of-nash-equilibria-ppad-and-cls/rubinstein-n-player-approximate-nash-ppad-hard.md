# Rubinstein: constant-approximate Nash equilibria of degree-3 polymatrix games are PPAD-complete

There is a constant $\varepsilon > 0$ such that finding an $\varepsilon$-approximate Nash equilibrium of a bipartite polymatrix game of maximum degree $3$ in which every player has two actions is PPAD-complete; such games are also graphical games of degree $3$, so these games have no approximation scheme unless PPAD is in P.

**Theorem (Rubinstein, 2018).** A *polymatrix game* is given by an undirected graph on the players and, for every edge $\{i, j\}$, a two-player game between $i$ and $j$; each player chooses one action, used in all its edge games, and its utility is the sum of its payoffs in the edge games on its incident edges. Every polymatrix game is a graphical game in which a player's utility depends only on its own action and those of its neighbours, but a graphical game whose utilities are not sums of pairwise terms need not be polymatrix. Utilities are normalized to $[0, 1]$. For a mixed profile $x$, player $i$'s strategy $x_i$ is an *$\varepsilon$-best mixed response* if $\mathbb E_{a \sim x}[u_i(a)] \ge \max_{x'_i} \mathbb E_{a \sim (x'_i, x_{-i})}[u_i(a)] - \varepsilon$; $x$ is an *$\varepsilon$-approximate Nash equilibrium* ($\varepsilon$-ANE) if every $x_i$ is, and an *$\varepsilon$-well-supported Nash equilibrium* ($\varepsilon$-WSNE) if every action in the support of every $x_i$ is an $\varepsilon$-best pure response to $x_{-i}$. Every $\varepsilon$-WSNE is an $\varepsilon$-ANE.

1. (Theorem 1.) There is a constant $\varepsilon > 0$ such that, given a bipartite polymatrix game of maximum degree $3$ in which every player has two actions, finding an $\varepsilon$-ANE is PPAD-complete. Consequently finding an $\varepsilon$-WSNE of such games is PPAD-hard for the same $\varepsilon$, and both problems remain PPAD-hard for the larger class of graphical games of degree $3$ with two actions per player.
2. (Theorem 2.) There is a constant $\varepsilon > 0$ such that the $\varepsilon$-generalized-circuit problem of Chen, Deng and Teng is PPAD-complete.

The two equilibrium notions require different constants: the proof first obtains a constant $\varepsilon_0$ for which the well-supported problem on these games is PPAD-hard and then converts approximate equilibria to well-supported ones by Lemma 5, which turns an $\varepsilon$-ANE of a graphical game with payoffs in $[0, 1]$ and incoming degree $d_{in}$ into a $\sqrt\varepsilon\,(\sqrt\varepsilon + 1 + 4 d_{in})$-WSNE in polynomial time. In particular, unless $\mathrm{PPAD} \subseteq \mathrm P$, there is no polynomial-time approximation scheme for Nash equilibria of degree-$3$ polymatrix games with two actions per player.

## Expansion

The proof starts from End of the Line on $\{0, 1\}^n$. By Theorem 3 (essentially from the author's earlier work), for a constant $\varepsilon > 0$ it is PPAD-hard to find an $\varepsilon$-fixed point of an $M$-Lipschitz function $f : [0, 1]^n \to [0, 1]^n$ given by an arithmetic circuit; Section 4 refines this to a specific function $f : [0, 1]^{2n+2} \to [0, 1]^{2n+2}$ with a controlled geometry of interior and corner points (Definitions 4 and 5) that can be computed by a generalized circuit, a circuit with cycles whose gates (constants, addition, scalar multiplication, comparison and similar) only have to hold up to additive error $\varepsilon$ (Definitions 2 and 3); this gives Theorem 2. Each gate is simulated by a small polymatrix gadget with two-action players in the style of Daskalakis, Goldberg and Papadimitriou, in which every $\varepsilon$-WSNE computes the gate's value up to $O(\varepsilon)$ (Lemma 4), and the gadgets compose to a bipartite polymatrix game of degree $3$ (Section 7). Lemma 5 then transfers the hardness from well-supported to approximate equilibria; membership in PPAD is part of Theorem 1.

Key unstated prerequisites needed before this node is ready for formalization:

- Polymatrix and graphical games with two actions per player, and the notions of $\varepsilon$-ANE and $\varepsilon$-WSNE.
- End of the Line, the class PPAD, and PPAD membership of approximate Nash equilibria of polymatrix games.
- The PPAD-hardness of constant-error fixed points of Lipschitz arithmetic-circuit functions (Theorem 3) and the refined function of Section 4.
- Generalized circuits with additive error, and the polymatrix gate gadgets with their error bounds.
- The conversion of approximate equilibria into well-supported ones in bounded-degree graphical games (Lemma 5).

## Depends on

- [Computing a Nash equilibrium of a two-player game is PPAD-complete](two-player-nash-ppad-complete.md)
- [Equilibrium search problems](../../equilibrium-search-problems.md)

## Proof depends on

- [Computing a Nash equilibrium of a two-player game is PPAD-complete](two-player-nash-ppad-complete.md)
- [Equilibrium search problems](../../equilibrium-search-problems.md)
- [Two-player Nash equilibrium is in PPAD](../../bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/two-player-nash-equilibrium-is-in-ppad.md)

## Sources

- Aviad Rubinstein, "Inapproximability of Nash equilibrium", *SIAM Journal on Computing* 47(3), 2018, 917–959, [https://doi.org/10.1137/15M1039274](https://doi.org/10.1137/15M1039274) (main theorem, stated in the abstract).
- Aviad Rubinstein, "Inapproximability of Nash equilibrium", [arXiv:1405.3322v5](https://arxiv.org/abs/1405.3322v5) (Theorems 1 and 2 in Section 1; Section 3.1 for $\varepsilon$-ANE and $\varepsilon$-WSNE; Definitions 2 and 3 for generalized circuits; Section 4 and Theorem 3; Section 7, Definition 6 and Lemmas 4 and 5).
