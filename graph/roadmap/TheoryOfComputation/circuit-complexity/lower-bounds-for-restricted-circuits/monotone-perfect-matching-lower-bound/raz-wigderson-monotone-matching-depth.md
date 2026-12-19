# Raz–Wigderson theorem: $\Omega(n)$ monotone circuit depth lower bound for bipartite matching

Any monotone fan-in-2 Boolean circuit deciding whether an $n \times n$ bipartite graph contains a perfect matching requires linear depth $\Omega(n)$.

**Theorem (Raz and Wigderson, 1992).** Let $\mathrm{PM}_n : \{0, 1\}^{n^2} \to \{0, 1\}$ be the monotone Boolean function whose input encodes the edges of a bipartite graph on $n + n$ vertices and which outputs $1$ if and only if the graph contains a perfect matching. Every well-formed monotone fan-in-2 Boolean circuit computing $\mathrm{PM}_n$ has depth $\Omega(n)$.

In contrast to non-monotone circuits, where bipartite perfect matching lies in $\mathsf{RNC}^2$ and $\mathsf{P}$, this establishes an exponential gap between monotone and non-monotone circuit depth for a problem in $\mathsf{P}$.

## Depends on

- [Monotone circuits](../../../complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Circuits of fan-in at most two](../../../complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)
- [Well-formed flat circuits](../../../complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Depth of a flat Boolean circuit](../../../complexity-classes/time-and-space-complexity-classes/circuit-depth.md)

## Proof depends on

- [Monotone circuits are rectangle-DAGs for monotone Karchmer–Wigderson games](../../../communication-complexity/randomized-and-dag-like-lifting/monotone-circuit-rectangle-dag.md)
- [Randomized communication complexity of disjointness](../../../communication-complexity/randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity-disj-fn-ge.md)

## Expansion

Formalize the monotone Karchmer–Wigderson communication game $\mathrm{KW}^+(f)$ (equivalently, via [monotone circuit rectangle DAGs](../../../communication-complexity/randomized-and-dag-like-lifting/monotone-circuit-rectangle-dag.md)) and prove that its deterministic communication complexity equals the minimum monotone fan-in-2 circuit depth of $f$. Following Raz and Wigderson (1992), prove the $\Omega(n)$ lower bound for the monotone Karchmer–Wigderson game of bipartite perfect matching via their probabilistic reduction from randomized two-party set disjointness ([the set-disjointness lower bound](../../../communication-complexity/randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity-disj-fn-ge.md)) and the intermediate fork/parity-mismatch search game on matchings of a complete bipartite graph. (Together with Spira's depth-balancing theorem for monotone formulas, this also implies an exponential $2^{\Omega(n)}$ lower bound on monotone formula size for $\mathrm{PM}_n$.)

## Sources

- R. Raz and A. Wigderson, "Monotone circuits for matching require linear depth", *Journal of the ACM* 39(3) (1992), 736–744 (conference version: *STOC 1990*, 287–292).
