# Fine-grained reductions with zero error

Let $A$ be a decision problem, $B$ a problem with a unique answer on each valid input, and $a,b$ time scales taking values at least one. A zero-error $(a,b)$-reduction from $A$ to $B$ requires, for every $\varepsilon>0$, a $\delta>0$ and a Las Vegas oracle algorithm for $A$. Each query must be valid and may depend on previous answers. With the exact oracle, every terminating run is correct and termination has probability one.

For each input of size $n$, let $W$ count the algorithm's own steps, including forming queries and accessing replies. Let $q$ be the number of calls and $s_i$ the size of call $i$. For all sufficiently large $n$, on every such input, the bounds over the algorithm's coins are

$$
\mathbb E[W]\le a(n)^{1-\delta},\qquad
\mathbb E\!\left[\sum_{i=1}^{q} b(s_i)^{1-\varepsilon}\right]\le a(n)^{1-\delta}.
$$

An empty sum costs zero. Polynomial time scales use size one for a query of size zero. In the deterministic case the same bounds apply to the run itself. The reduction and its oracle subroutines use the same word operations; a subroutine on an already formed query is charged its actual running time in the simulation.

## Depends on

- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)
- [Las Vegas and Monte Carlo algorithms](../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/las-vegas-and-monte-carlo-algorithms-in-machine-models.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

None; this is a definition.

## Expansion

- Oracle access and transcript costs for variable-length replies.
- Expected work and query budgets for each fixed input.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
