# Zero-sum value as a linear program

Let $A$ be a real $m \times n$ matrix with $m, n \ge 1$, the payoff to the row player. The value $v = \max_{p \in \Delta_m} \min_{q \in \Delta_n} p^{\mathsf T} A q$
equals the optimum of the linear program "maximize $t$ subject to $p \in \Delta_m$ and $(A^{\mathsf T} p)_j \ge t$ for all $j$", whose dual is the
column player's program "minimize $w$ subject to $q \in \Delta_n$ and $(Aq)_i \le w$ for all $i$"; by strong duality the two optima agree,
and optimal solutions are optimal mixed strategies. No integrality assumption is needed. If $A$ has rational entries in binary, the value
and optimal strategies are computable in polynomial time by linear programming.

## Depends on

- [Value of a matrix game](matrix-game-value.md)
- [Optimality in the row player's linear program](is-row-lpoptimal.md)
- [Optimality in the column player's linear program](is-col-lpoptimal.md)
- [Maximin strategy of a zero-sum matrix game](optimal-strategies-of-a-zero-sum-matrix-game-for/is-maximin-strategy.md)
- [Minimax strategy of a zero-sum matrix game](optimal-strategies-of-a-zero-sum-matrix-game-for/is-minimax-strategy.md)
- [Polynomial-time computability under given encodings](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md)

- Prove that $\max_{p \in \Delta_m} \min_{q \in \Delta_n} p^{\mathsf T} A q = \max_{p \in \Delta_m} \min_{1 \le j \le n} (A^{\mathsf T} p)_j$ (Roughgarden, 2016, §1.4, p. 3).
- Prove that the column player's linear program has optimum $\min_{q \in \Delta_n} \max_{p \in \Delta_m} p^{\mathsf T} A q$ (stated without proof in Roughgarden, 2016, §1.4, pp. 4–5).
- Prove that linear programs can be solved in polynomial time in the worst case (stated without proof in Roughgarden, 2016, §2.1, p. 5).

## Proof depends on

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)
- [Von Neumann's minimax theorem](matrix-game-minimax.md)
- [Game-level certificate](matrix-game-value-eq-of-certificate.md)
- [Linear programming is in P (Khachiyan)](../../../TheoryOfComputation/polynomial-time-problems/linear-programming-feasibility/lp-in-p.md) (feasibility decision)
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md) (optimal vertex for rational data in standard equality form)

## Related topics

- [Saddle point of a matrix game](matrix-game-exists-is-saddle-point-on.md)

## Sources

- T. Roughgarden, CS261 Lecture #10: The Minimax Theorem and Algorithms for Linear Programming, Stanford University (2016), §1.4 (the row and column players' linear programs, their duality and the value) and §2 (polynomial-time solvability of linear programs). <http://timroughgarden.org/w16/l/l10.pdf>
