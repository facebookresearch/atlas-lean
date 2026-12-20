# A set cover gives a wire upper bound

Let $S_1,\ldots,S_t$ cover $[n]$, with $n,t\ge1$, and let $\ell$ be the minimum number of these sets covering $[n]$. Take a truth-table length $m=2^k\ge(nt)^5$. For every length-$m$ truth table $T$ and every function $P:[m]\to[n]$, let $O$ be their masked set-cover oracle. The least number $\mathrm{CC}^O(T)$ of wires in an $O$-oracle circuit computing $T$ satisfies

$$
\mathrm{CC}^O(T)\le \ell(3+\log_2 m+\log_2 t).
$$

## Depends on

- [The masked truth-table oracle of a set system](set-cover-oracle.md)
- [Feasible set-cover instances](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-feasible.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)

## Proof depends on

None.

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Theorem 3.1 and Claim 3.2, p. 34:14.
