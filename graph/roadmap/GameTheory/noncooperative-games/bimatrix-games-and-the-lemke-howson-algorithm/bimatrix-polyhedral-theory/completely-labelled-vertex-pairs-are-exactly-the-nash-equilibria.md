# Nash equilibria as completely labelled pairs of best response regions

Let $(A, B)$ be
a bimatrix game with finite sets $M$ and $N$ of pure strategies for the row and the column player
and with all payoffs positive. Its best response regions are
$P = \{x \in \mathbb{R}^M : x \ge 0,\ B^\top x \le \mathbf 1\}$ and
$Q = \{y \in \mathbb{R}^N : A y \le \mathbf 1,\ y \ge 0\}$. A point $x \in P$ has the label
$i \in M$ if $x_i = 0$ and the label $j \in N$ if $(B^\top x)_j = 1$; a point $y \in Q$ has the
label $i \in M$ if $(A y)_i = 1$ and the label $j \in N$ if $y_j = 0$; a pair
$(x, y) \in P \times Q$ is completely labelled if every element of $M \sqcup N$ is a label of
$x$ or of $y$.

1. If $(x, y) \in P \times Q$ is completely labelled and $(x, y) \ne (0, 0)$, then
   $x / \sum_i x_i$ and $y / \sum_j y_j$ are mixed strategies and form a Nash equilibrium.
2. If $(\bar x, \bar y)$ is a Nash equilibrium, with payoffs $u = \bar x^\top A \bar y$ to the
   row player and $v = \bar x^\top B \bar y$ to the column player, then
   $(\bar x / v, \bar y / u)$ is completely labelled and different from $(0, 0)$, and the
   normalisation of part 1 takes it to $(\bar x, \bar y)$.
3. If the game is nondegenerate, that is, no mixed strategy with support of size $k$ has more
   than $k$ pure best responses, then for every completely labelled pair $(x, y)$, $x$ is a
   vertex (an extreme point) of $P$ and $y$ is a vertex of $Q$.

## Sources

- B. von Stengel, "Equilibrium computation for two-player games in strategic and extensive form", Chapter 3 of *Algorithmic Game Theory* (N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani, eds.), Cambridge University Press, 2007, Section 3.3, read in the author's copy: the polytopes (3.6) and their labels; the correspondence between the Nash equilibria and the completely labelled pairs other than $(0, 0)$, through the rescalings by the coordinate sums and by the payoffs; and, for nondegenerate games (Definition 3.2), that no point of $P$ has more than $|M|$ labels and no point of $Q$ more than $|N|$, and that only vertices reach these numbers. When both strategy sets are nonempty, entrywise positivity implies condition (3.5), so these regions are polytopes. The theorem also allows empty strategy sets; a region can then be unbounded. The proof reads the best response condition (Proposition 3.1) through the labels, as the source does; that every completely labelled pair of a nondegenerate game is a pair of vertices is derived here from those label counts.
