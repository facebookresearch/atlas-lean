# A one-sided reduction from factor-six Set Cover to MOCSP

Let $S_1,\ldots,S_t\subseteq[n]$ cover $[n]$, let $1\le c\le n$, and let $\ell$ be the minimum cover size. There is a randomized polynomial-time map from such a Set Cover instance to a single MOCSP instance with the following guarantees:

- If $\ell\le c$, every choice of random bits gives a yes-instance of MOCSP.
- If $\ell>6c$, the output is a no-instance of MOCSP with probability at least $2/3$.

There is no requirement on the output for $c<\ell\le6c$.

## Depends on

- [Set-cover instances](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-instance.md)
- [Feasible set-cover instances](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-feasible.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)
- [Polynomial-time computable functions](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [A set cover gives a wire upper bound](cover-wire-upper-bound.md)
- [The masked oracle gives a wire lower bound with high probability](random-wire-lower-bound.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §1.4, pp. 34:6–9 (the promise and reduction), and §2, p. 34:11 (one-sided error convention).
