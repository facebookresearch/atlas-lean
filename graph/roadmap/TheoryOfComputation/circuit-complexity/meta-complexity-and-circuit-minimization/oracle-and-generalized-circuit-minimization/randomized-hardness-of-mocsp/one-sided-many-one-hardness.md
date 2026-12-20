# MOCSP is NP-hard under one-sided randomized many-one reductions

For every language $L\in\mathrm{NP}$ there is a polynomial-time map $M$ such that $M(x,r)$ is a single MOCSP instance. The string $r$ consists of uniformly random bits of length polynomial in $|x|$. If $x\in L$, then $M(x,r)$ is a yes-instance for every $r$. If $x\notin L$, then $M(x,r)$ is a no-instance with probability at least $2/3$.

## Depends on

- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time computable functions](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)

## Proof depends on

- [Lund–Yannakakis–Feige: Set Cover is NP-hard to approximate within every constant](../../../../pcp-and-inapproximability/approximation-hardness-of-classical-problems/set-cover-hardness-of-approximation.md)
- [A one-sided reduction from factor-six Set Cover to MOCSP](six-set-cover-reduction.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Theorem 1.1, §2 (many-one reductions), and Corollary 3.4, pp. 34:4, 34:11 and 34:16.
