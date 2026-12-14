# MCSP is not hard under deterministic local reductions

Whether MCSP is NP-complete is open. No reduction computing each output bit in time $n^{\delta}$ with $\delta<1/2$ reduces even PARITY to MCSP, so MCSP is not $\mathrm{AC}^0[2]$-hard under such reductions; in particular it is not NP-complete under reductions of that kind, which suffice for many NP-complete problems (see Remarks).

A [$\mathrm{TIME}(t(n))$ reduction](local-time-t-n-reductions.md) computes any single bit of its output in time $O(t(n))$ with random access to the input.

**Theorem (Murray–Williams).** For every $\delta<1/2$ there is no $\mathrm{TIME}(n^{\delta})$ reduction from PARITY to MCSP; hence MCSP is not $\mathrm{AC}^0[2]$-hard under $\mathrm{TIME}(n^{\delta})$ reductions.

## Remarks

The source's claims beyond the statement above.

- Section 1: “Under “local” polynomial-time reductions where any given output bit can be computed in $n^{o(1)}$ time, MCSP is provably not NP-complete, contrary to many other natural NP-complete problems.”
- Proposition 1.2: “SAT, Vertex Cover, Independent Set, Hamiltonian Path, and 3-Coloring are NP-complete under $\mathrm{TIME}(\mathrm{poly}(\log n))$ reductions.”

## Depends on

- [Local (TIME(t(n))) reductions](local-time-t-n-reductions.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Parity](../../../complexity-classes/time-and-space-complexity-classes/parity-dec.md)
- [AC0(m): constant-depth circuits with MOD gates](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on

- [Depth-d circuit size of parity](../../lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)

## Sources

- Cody D. Murray and R. Ryan Williams, "On the (Non) NP-Hardness of Computing Circuit Complexity", *Theory of Computing* 13, article 4 (2017), pp. 1–22, https://doi.org/10.4086/toc.2017.v013a004, Definition 1.1, Theorem 1.3, Theorem 2.1 and Section 3 (the quotations are from Section 1, including Proposition 1.2).
