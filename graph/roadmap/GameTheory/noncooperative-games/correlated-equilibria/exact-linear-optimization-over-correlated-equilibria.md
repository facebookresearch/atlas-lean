# Exact linear optimization over correlated equilibria

Let a finite game be given by its explicit normal form: the number $n$ of players, their nonempty finite strategy sets $S_i$ and a rational payoff $u_i(s)$ for each player $i$ and each pure profile $s\in S=\prod_i S_i$. Also give a rational weight $w_s$ for every profile. Use binary integers without leading zeros. Each payoff, weight and output probability is written in lowest terms as $p/q$ with $q>0$, with zero represented by $0/1$. Count one sign bit and the binary lengths of $|p|$ and $q$, taking the length of zero to be zero.

List the player count and strategy counts first, then the payoffs in player order and lexicographic profile order, then the weights in that profile order. Use the same profile order for the output. Fixed field separators are not charged to the size.

There is a deterministic polynomial-time algorithm that returns a rational probability distribution $x$ on $S$ maximizing

$$
\sum_{s\in S} w_s x_s
$$

over all correlated equilibria of the game, with costs $c_i=-u_i$ and error zero. The optimum is exact. The time bound is polynomial in the total bit length of the explicit game and the objective. For a fixed objective or one of polynomial encoding length in the game size, the bound is polynomial in the explicit game size alone.

The table has $\prod_i |S_i|$ profiles, at least $2^n$ when each player has at least two strategies. The bound concerns an explicit table, not a succinct game representation.

## Depends on

- [Explicit finite game with rational payoffs](../explicit-game.md), for the input table.
- [Size of an explicit game](../size.md), for its binary size before including the objective.
- [Binary size of a rational number](../rat-bit-length.md), for the reduced rational fields.
- [Polynomial-time computability under given encodings](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md), for the time bound on the encoded input and output.
- [Correlated equilibrium](is-correlated-eq.md), for the admissible distributions.

## Proof depends on

- [Obedience margins in standard equality form](obedience-margins-in-standard-equality-form.md), for a nonempty linear system with bounded profile weights and uniquely determined slacks.
- [Two mul card le table Bit Length](../two-mul-card-le-table-bit-length.md), for the lower bound of $2n\prod_i |S_i|$ bits on the payoff table.
- [Number of obedience rows](../../not-yet-classified/part-02/correlated-equilibrium-lptests/obedience-row-count.md), for the polynomial bound on the number of slacks.
- [Encoding size of a linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/encoding-size-of-a-linear-program.md), for the cost of encoding the matrix, right-hand side and objective.
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md), for an optimal vertex.

## Related results

- [Linear programming is in P (Khachiyan)](../../../TheoryOfComputation/polynomial-time-problems/linear-programming-feasibility/lp-in-p.md), for feasibility decision rather than recovery of an optimizer.

## Expansion

The missing results are a polynomial bit bound for the equality program, including the objective, and polynomial-time recovery of the reduced rational probabilities. Both bounds include the game with no players.

## Sources

- T. Roughgarden, [*From External Regret to Swap Regret and the Minimax Theorem*](https://theory.stanford.edu/~tim/f13/l/l18.pdf), Stanford CS364A, Lecture 18, 20 November 2013, §1, p. 1, Remark 1.1, for polynomial-time exact equilibrium computation and tractable linear optimization by linear programming. The bit bound for the specific rational input and output encodings above is derived here, not stated in that remark.
- C. H. Papadimitriou and T. Roughgarden, *Computing Correlated Equilibria in Multi-Player Games*, *Journal of the ACM* 55 (2008), no. 3, Article 14 (not read; unverified).
