# An optimal mixed strategy to commit to can be computed in polynomial time

The page assumes that the game is given as an [explicit bimatrix game with rational payoffs](../explicit-bimatrix.md) $G$, with $m, n \ge 1$ rows and columns and rational payoff matrices $A$ of the leader (player 1, the rows) and $B$ of the follower (player 2, the columns), written in binary as in the [explicit encoding of finite games](../explicit-encoding-and-size-of-finite-games.md), that running time is measured against the [size](../size-2.md) $|G|$ of $G$, and that an algorithm returns a mixed strategy as the list of its entries written as rationals in binary. There is an algorithm that, given $G$, returns a mixed strategy $x^*$ of the leader that is an [optimal mixed strategy to commit to](optimal-strategy-to-commit-to.md) in the game whose payoff matrices are those of $G$ read as real matrices ([leader](../real-row-payoff.md), [follower](../real-col-payoff.md)), in time polynomial in $|G|$, polynomial time being read as for [polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md). It does so by solving the [linear program](linear-program-of-a-follower-pure-strategy.md) $\mathrm{LP}_j$ of each column $j$ and returning an optimal solution of a feasible $\mathrm{LP}_j$ whose optimum is largest.

## Remarks

The page adds the assumptions on the input, on its size and on the output. Conitzer and Sandholm's payoffs are real, "a utility function $u_i : S_1 \times S_2 \times \ldots \times S_n \to \mathbb{R}$" (§2.1, p. 83), and of the input they write: "For general normal-form games, each player's utility for each of the outcomes has to be explicitly represented in the input, so that the input size is itself $\Omega(\#\mathit{players} \cdot \#\mathit{outcomes})$." (§2.2, p. 85). Their Theorem 2 reads: "In 2-player normal-form games, an optimal mixed strategy to commit to can be found in polynomial time using linear programming." (§2.3, p. 85). Letchford, Conitzer and Munagala write: "For a normal-form game, the optimal mixed leader strategy can be computed in polynomial time, as follows" (§2.2, p. 4 of the copy read).

## Expansion

This node states a precise result.

A good expansion adds a page for each missing prerequisite below and links it under the dependency sections.

- Proof prerequisite: rewriting a linear program with constraints $\le$, $\ge$ and $=$ and rational data into the standard equality form with integer data that [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md) and its [encoding size](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/encoding-size-of-a-linear-program.md) use, with a polynomial bound on the encoding size of the rewritten program. Leads: the standard-form material of M. X. Goemans, *Linear Programming*, lecture notes for 18.415/6.854, MIT, 1994, which the page on polynomial-time linear programming cites, A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, and, for slack variables in the feasibility of $Ax \le b$ alone, [Feasibility through slack variables](../../../ComputerScience/algebraic-and-numerical-algorithms/simplex-dictionaries-and-pivot-rules/slack-form-of-a-system-of-linear-inequalities/feasible-iff-exists-slack-feasible.md).
- Statement prerequisite: the relation between the size $|G|$ and a canonical bitstring encoding of explicit bimatrix games and of mixed strategies with rational entries, which [polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) use; [Explicit encoding and size of finite games](../explicit-encoding-and-size-of-finite-games.md) is itself a node still to expand.

## Depends on

- [Explicit bimatrix game with rational payoffs](../explicit-bimatrix.md)
- [Size of an explicit bimatrix game](../size-2.md)
- [Explicit encoding and size of finite games](../explicit-encoding-and-size-of-finite-games.md)
- [Real Row Payoff](../real-row-payoff.md)
- [Real Col Payoff](../real-col-payoff.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Optimal mixed strategy to commit to](optimal-strategy-to-commit-to.md)
- [The linear program of a follower pure strategy](linear-program-of-a-follower-pure-strategy.md)

## Proof depends on

- [Some follower pure strategy has a feasible linear program](some-follower-pure-strategy-has-a-feasible-program.md)
- [The best feasible linear program gives an optimal mixed strategy to commit to](best-feasible-program-gives-an-optimal-commitment.md)
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- V. Conitzer and T. Sandholm, "Computing the optimal strategy to commit to", *Proceedings of the 7th ACM Conference on Electronic Commerce (EC '06)*, ACM, 2006, pp. 82–90, doi:10.1145/1134707.1134717, Theorem 2 and its proof in §2.3, p. 85. Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>, whose nine unnumbered pages are taken as pp. 82–90.
- J. Letchford, V. Conitzer and K. Munagala, "Learning and approximating the optimal strategy to commit to", *Algorithmic Game Theory (SAGT 2009)*, Lecture Notes in Computer Science 5814, Springer, 2009, pp. 250–262, doi:10.1007/978-3-642-04645-2_23, §1 (pp. 2–3 of the copy read) and §2.2 (p. 4). Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/learningSAGT09.pdf>, whose pages are numbered here from 1.
