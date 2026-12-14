# Best response polytopes of a bimatrix game

Let $(A, B)$ be a bimatrix game with finite row set $M$, finite column set $N$ and real payoff matrices
$A, B \in \mathbb{R}^{M \times N}$. Define its *best response regions* by

$$
P = \{x \in \mathbb{R}^M : x \ge 0,\ B^\top x \le \mathbf 1\}, \qquad Q = \{y \in \mathbb{R}^N : A y \le \mathbf 1,\ y \ge 0\}.
$$

These are polyhedra; the definition does not assume that they are bounded.

Constraints are labelled by $M \sqcup N$: a point $x \in P$ has label $i \in M$ if $x_i = 0$ and label $j \in N$ if $(B^\top x)_j = 1$; a point $y \in Q$ has label $i \in M$ if $(Ay)_i = 1$ and label $j \in N$ if $y_j = 0$. A pair $(x, y) \in P \times Q$ is *completely labelled* if every label in $M \sqcup N$ is a label of $x$ or of $y$. The definition includes the pair $(0, 0)$, and neither vector needs to be a probability vector.

## Related topics

- [Nash equilibrium of a bimatrix game](../is-bimatrix-nash.md): neither player can gain by changing their strategy alone.
- [Completely labelled vertex pairs are exactly the Nash equilibria](completely-labelled-vertex-pairs-are-exactly-the-nash-equilibria.md): with positive payoffs, the nonzero completely labelled pairs correspond to Nash equilibria after normalization; with nondegeneracy, the pairs are vertex pairs.

## Sources

- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 3, Section 3.3 (best response polytopes and completely labelled pairs in the positive-payoff setting). The inequalities and labelling above are stated for arbitrary real payoffs.
