# MCSP is not hard under randomized local reductions

For every $\delta<1/5$ there is no randomized reduction computing each output bit in time $n^{\delta}$ from PARITY to MCSP: MCSP is not hard under randomized local reductions, with a weaker exponent than in the deterministic case.

**Randomized local reductions.** A $\mathrm{TIME}(t(n))$ reduction as on [MCSP is not hard under deterministic local reductions](mcsp-is-not-hard-under-deterministic-local-reductions.md) is *randomized* if it also takes $O(t(|x|))$ random bits $r$ and, for a constant $p<1/2$, $x\in L$ implies that $R(x,r,1)\cdots R(x,r,\ell_x)\in L'$ with probability at least $1-p$ over $r$, and $x\notin L$ implies that this holds with probability at most $p$.

**Theorem (Murray–Williams).** For every $\delta<1/5$ there is no $\mathrm{TIME}(n^{\delta})$ randomized reduction from PARITY to MCSP.

## Expansion

Make the reduction natural as for the deterministic case: answer "no" to every bit query made while computing the size parameter, and pad the PARITY instance with zeros placed to agree with those answers. This raises the running time to $\tilde O(n^{\delta'})$ with $\delta'=\delta/(1-\delta)$. For a fixed random string $r$ the produced instances can be solved by searching small circuits, giving a depth-three circuit $C_r$ of size $2^{\tilde O(n^{\delta'})}$ for PARITY. One depth-three circuit for each random string, combined by Ajtai's depth-three circuits for approximate majority, gives depth-five circuits of size $2^{\tilde O(n^{\delta'})}$ for PARITY, which Håstad's bound rules out when $\delta'<1/4$, that is, when $\delta<1/5$.

Known unstated proof prerequisites needed before this node is ready for formalization:

- Ajtai's depth-three (OR-AND-OR) circuits for approximate majority (Murray–Williams, proof of Theorem 1.5)

## Depends on

- [MCSP is not hard under deterministic local reductions](mcsp-is-not-hard-under-deterministic-local-reductions.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Parity](../../../complexity-classes/time-and-space-complexity-classes/parity-dec.md)

## Proof depends on

- [Depth-d circuit size of parity](../../lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)

## Sources

- Cody D. Murray, R. Ryan Williams, "On the (Non) NP-Hardness of Computing Circuit Complexity", *Theory of Computing* 13(4), 2017, https://doi.org/10.4086/toc.2017.v013a004 (Definition 1.4, Theorem 1.5, Theorem 2.1 and Section 3, Claim 3.5 and the proof of Theorem 1.5).
