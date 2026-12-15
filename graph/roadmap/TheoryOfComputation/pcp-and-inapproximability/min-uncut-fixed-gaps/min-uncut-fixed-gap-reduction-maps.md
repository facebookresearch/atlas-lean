# Fixed-gap maps from three-slot CNF formulas to Min-UnCut instances

A map from pairs of a natural number $K$ and a three-slot CNF formula to Min-UnCut instances has the fixed-gap property when, for every $K \ge 2$, satisfiable formulas give instances with optimum at most the threshold and unsatisfiable ones give instances whose optimum exceeds $K$ times the threshold.

Let $R$ assign to every natural number $K$ and every [three-slot CNF formula](min-uncut-three-slot-cnf-and-framed-code.md) $\varphi$ a [Min-UnCut instance](min-uncut-explicit-simple-graph-instances.md) $R(K, \varphi) = (G, k)$ with optimum $u(G)$. The map $R$ has the *fixed-gap property* if for every integer $K \ge 2$ and every formula $\varphi$:

- *completeness:* if $\varphi$ is satisfiable, then $u(G) \le k$;
- *strict soundness:* if $\varphi$ is not satisfiable, then $K\,k < u(G)$, a strict inequality between natural numbers.

Nothing is required for $K = 0$ and $K = 1$. The two clauses concern the optimum of the explicit simple graph $G$ over all labellings, constant ones included; no polynomial bound or machine is part of the property.

## Depends on

- [Three-slot CNF formulas and their framed binary code for Min-UnCut inputs](min-uncut-three-slot-cnf-and-framed-code.md)
- [Min-UnCut instances on explicit simple graphs](min-uncut-explicit-simple-graph-instances.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the fields `yes` and `no` of the structure `MinUncut.Reduction` in the challenge file [lean/ComparatorChallenges/MinUncut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L97-L121).
