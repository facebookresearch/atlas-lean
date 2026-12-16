# Concave generalized flow problem

Let $G = (V, E)$ be a finite loopless directed graph without parallel or oppositely directed arcs. Each arc $ij \in E$ has capacities $l_{ij} \le u_{ij}$ and a continuous, nondecreasing, concave *gain function* $\Gamma_{ij} : [l_{ij}, u_{ij}] \to \mathbb{R} \cup \{-\infty\}$: if $\alpha$ units of flow enter the arc, $\Gamma_{ij}(\alpha)$ units leave it. Each node $i$ has a demand $b_i \in \mathbb{R}$. A *pseudoflow* is a function $f : E \to \mathbb{R}$ with $l \le f \le u$; its *excess* at node $i$ is

$$e_i = \sum_{j : ji \in E} \Gamma_{ji}(f_{ji}) - \sum_{j : ij \in E} f_{ij} - b_i.$$

- In the *sink formulation* there is a distinguished node $t$. A pseudoflow is *feasible* if $e_i \ge 0$ for every $i \ne t$ and $e_t > -\infty$, and the problem is to maximize $e_t$ over feasible pseudoflows.
- In the *symmetric formulation* each node has a penalty factor $M_i > 0$, and the problem is to minimize the *excess discrepancy* $\sum_{i \in V} M_i \lambda_i$ over pseudoflows $f$ and $\lambda \ge 0$ with $e_i + \lambda_i \ge 0$ for every $i \in V$.

## Remarks

The source's claims beyond the statement above. Végh (§2, p. 574) gives the positive linear-gain case with incoming term “$\gamma_{ji} f_{ji}$” in (1). On the $e_i \ge 0$ formulation: “it gives a convex optimization problem, which is not the case for $e_i = 0$.” The logarithmic gain is used “on certain arcs in the market equilibrium applications”; a flow value with $\Gamma_{ij}(f_{ij})=-\infty$ “implies $e_j = -\infty$ and thus contradicts feasibility” (same section and page).

## Sources

- L. A. Végh, "Concave generalized flows with applications to market equilibria", *Mathematics of Operations Research* 39(2):573–596, 2014, <https://doi.org/10.1287/moor.2013.0623>: Section 2 (the linear and concave sink formulations, the symmetric formulation, the complexity model and Theorem 1) and Section 3 (the market applications). The source writes $\Gamma$ for the gain functions. For the two formulations see [§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2). The distinguished sink guarantees a nonempty vertex set.
