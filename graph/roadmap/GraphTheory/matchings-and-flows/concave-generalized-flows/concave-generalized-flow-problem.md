# The concave generalized flow problem

In a finite directed network with no loops,
parallel arcs or opposite arcs, each arc $ij$ admits inputs $l_{ij}\le f_{ij}\le u_{ij}$.
Its continuous, nondecreasing, concave gain $\Gamma_{ij}$ is real or $-\infty$. The excess
$e_i$ is the total gain delivered to $i$ minus the total flow sent from $i$ and its demand $b_i$.
The sink formulation maximizes $e_t$ subject to $e_t>-\infty$ and $e_i\ge0$ for $i\ne t$.
The symmetric formulation minimizes $\sum_i M_i\lambda_i$ over flows within the same bounds
and slacks $\lambda_i\ge0$ with $e_i+\lambda_i\ge0$ at every node, where all $M_i>0$.

## Remarks

The source's claims beyond the statement above. Végh (§2, p. 574) gives the positive linear-gain case with incoming term “$\gamma_{ji} f_{ji}$” in (1). On the $e_i \ge 0$ formulation: “it gives a convex optimization problem, which is not the case for $e_i = 0$.” The logarithmic gain is used “on certain arcs in the market equilibrium applications”; a flow value with $\Gamma_{ij}(f_{ij})=-\infty$ “implies $e_j = -\infty$ and thus contradicts feasibility” (same section and page).

## Sources

- L. A. Végh, *Concave generalized flows with applications to market equilibria*, [§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2), for the two formulations. The distinguished sink guarantees a nonempty vertex set.
