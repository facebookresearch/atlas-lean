# Goldberg–Papadimitriou–Savani: Lemke–Howson solutions are PSPACE-complete

Finding the particular Nash equilibrium of a two-player game that the Lemke–Howson algorithm reaches is PSPACE-complete for every choice of the initially dropped label, and so is finding the equilibrium selected by the Harsanyi–Selten linear tracing procedure; ordinary End-of-the-Line, which asks for any endpoint, is only PPAD-complete.

**Theorem (Goldberg, Papadimitriou and Savani, 2013).** A two-player game is given by rational payoff matrices $A, B \in \mathbb Q^{m \times n}$; its $m + n$ pure strategies are the labels. The search problems below ask for one designated equilibrium, defined by a path-following procedure, not for an arbitrary equilibrium.

1. (Lemke–Howson solutions, Theorem 7.) The Lemke–Howson algorithm starts from the artificial completely labelled point, drops a chosen label $k$, and follows the resulting path of almost completely labelled points to its other end, a Nash equilibrium $\mathrm{LH}_k(A, B)$ (the path is well defined when the game is nondegenerate); equivalently (Section 6), it follows the homotopy in which pure strategy $k$ receives a large bonus that decreases continuously to zero. The problem of computing $\mathrm{LH}_k(A, B)$ from $(A, B, k)$ is $\mathrm{PSPACE}$-complete. More strongly, there is a polynomial-time reduction mapping each instance of the $\mathrm{PSPACE}$-complete problem Other End of This Line to a two-player game in which each of the Lemke–Howson solutions, one for every possible dropped label, efficiently encodes the answer, so the hardness holds whichever label is dropped first.
2. (Linear tracing, Theorems 4 and 5.) Given a two-player game $G$, let $G_0$ be the game in which each player's payoff is $1$ for the first pure strategy and $0$ for all others, and $G_t = (1 - t)G_0 + tG$. The problem Linear Tracing asks for the Nash equilibrium of $G = G_1$ connected to the unique equilibrium of $G_0$ by a path of equilibria of the games $G_t$, $t \in [0, 1]$; it is $\mathrm{PSPACE}$-complete for two-player games.
3. (Homotopy method, Theorem 3.) For the linear homotopy $F_t$ between a basic Brouwer function $F_0$ and a function $F_1$ on the unit cube computed by a linear arithmetic circuit with complexity parameter $n$, finding within accuracy $2^{-n}$ the coordinates of the fixpoint of $F_1$ at the end of the homotopy path is $\mathrm{PSPACE}$-complete.

Here Other End of This Line is: given polynomial-size circuits $S, P$ on $\{0,1\}^n$ defining a graph with arcs $v \to S(v)$ whenever $P(S(v)) = v$, in which $0^n$ has an outgoing arc and no incoming arc, output the other end of the path that starts at $0^n$. The problem End of the Line, which accepts any vertex other than $0^n$ with exactly one incident arc (in-degree plus out-degree equal to $1$), defines $\mathrm{PPAD}$; isolated strings, with no incident arc, are not solutions, since the circuits may leave many strings off every path. A solution of End of the Line is certified locally, by evaluating $S$ and $P$ at it; for the designated endpoint, the local degrees certify only that it is an endpoint of some path, not that it is the other end of the path starting at $0^n$. The theorems above prove $\mathrm{PSPACE}$-completeness of the designated-endpoint problems; they do not by themselves exclude these problems from $\mathrm{PPAD}$, but a designated-endpoint problem in $\mathrm{PPAD}$ would put every $\mathrm{PSPACE}$ search problem in $\mathrm{PPAD}$ under polynomial-time reductions.

## Expansion

Membership in $\mathrm{PSPACE}$ holds because each procedure can be simulated step by step while storing only the current position on the path (for Lemke–Howson, the current pair of bases), and each step is a polynomial-time pivot. Hardness starts from Papadimitriou's theorem that Other End of This Line is $\mathrm{PSPACE}$-complete (Theorem 1). The instance is encoded as a Brouwer-mapping function on a cube and implemented by a linear arithmetic circuit (Theorem 2), so that the homotopy from the basic Brouwer function $F_0$ to this function $F_1$ follows the designated line (Theorem 3). This homotopy is simulated by linear graphical games with a "switch" player whose bonus decreases along the path (Proposition 3, Corollary 1), and then by two-player games through the reduction from graphical games to two-player games (Theorem 5). For Lemke–Howson, two copies of the circuit-encoding game are embedded in one game so that, whichever strategy receives the initial bonus, the copy not containing it simulates the linear-tracing homotopy (Section 6, Observation 6 and Lemma 4).

Key unstated prerequisites needed before this node is ready for formalization:

- The Lemke–Howson algorithm on the two labelled best-response polyhedra, the artificial starting point and the choice of the dropped label, and its description as a bonus homotopy.
- The problem Other End of This Line and its $\mathrm{PSPACE}$-completeness.
- Brouwer-mapping functions on the cube, their implementation by linear arithmetic circuits, and the linear homotopy between two such functions.
- The reductions from arithmetic circuits to linear graphical games and from graphical games to two-player games.

## Depends on

- [Lemke–Howson graph of two labelled polyhedra](bimatrix-polyhedral-theory/lemke-howson-graph-of-two-labelled-polyhedra.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Lemke–Howson graph of two labelled polyhedra](bimatrix-polyhedral-theory/lemke-howson-graph-of-two-labelled-polyhedra.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Two-player Nash equilibrium is in PPAD](bimatrix-polyhedral-theory/two-player-nash-equilibrium-is-in-ppad.md)

## Sources

- Paul W. Goldberg, Christos H. Papadimitriou and Rahul Savani, "The complexity of the homotopy method, equilibrium selection, and Lemke–Howson solutions", *ACM Transactions on Economics and Computation* 1(2), 2013, Article 9, [https://doi.org/10.1145/2465769.2465774](https://doi.org/10.1145/2465769.2465774) (main results, stated in the abstract).
- Paul W. Goldberg, Christos H. Papadimitriou and Rahul Savani, "The complexity of the homotopy method, equilibrium selection, and Lemke–Howson solutions", [arXiv:1006.5352v2](https://arxiv.org/abs/1006.5352v2) (Definition 1 and Theorem 1 for Other End of This Line; Theorems 2 and 3 for the homotopy method; Theorems 4 and 5 for linear tracing; Section 6 and Theorem 7 for Lemke–Howson).
