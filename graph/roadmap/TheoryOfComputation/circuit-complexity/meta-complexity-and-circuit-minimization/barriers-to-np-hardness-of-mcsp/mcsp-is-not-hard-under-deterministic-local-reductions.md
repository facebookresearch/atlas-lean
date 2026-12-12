# MCSP is not hard under deterministic local reductions

No reduction computing each output bit in time $n^{\delta}$ with $\delta<1/2$ reduces even PARITY to MCSP, so MCSP is not $\mathrm{AC}^0[2]$-hard under such reductions.

**Local reductions.** For $t:\mathbb{N}\to\mathbb{N}$, an algorithm $R$ is a $\mathrm{TIME}(t(n))$ reduction from $L$ to $L'$ if there is a constant $c\ge1$ such that for every $x$: $R(x,i)$ has random access to $x$ and runs in time $O(t(|x|))$ for all $i\in\{0,1\}^{\lceil 2c\log_2|x|\rceil}$; there is $\ell_x\le|x|^c+c$ with $R(x,i)\in\{0,1\}$ for $i\le\ell_x$ and $R(x,i)=\star$ for $i>\ell_x$; and $x\in L$ iff $R(x,1)\cdots R(x,\ell_x)\in L'$.

**Theorem (Murray–Williams).** For every $\delta<1/2$ there is no $\mathrm{TIME}(n^{\delta})$ reduction from PARITY to MCSP; hence MCSP is not $\mathrm{AC}^0[2]$-hard under $\mathrm{TIME}(n^{\delta})$ reductions.

## Remarks

The source's claims beyond the statement above.

- Proposition 1.2: “SAT, Vertex Cover, Independent Set, Hamiltonian Path, and 3-Coloring are NP-complete under $\mathrm{TIME}(\mathrm{poly}(\log n))$ reductions.”

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Parity](../../../complexity-classes/time-and-space-complexity-classes/parity-dec.md)
- [AC0(m): constant-depth circuits with MOD gates](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Depth-d circuit size of parity](../../lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)

## Sources

- Cody D. Murray, R. Ryan Williams, "On the (Non) NP-Hardness of Computing Circuit Complexity", *Theory of Computing* 13(4), 2017, https://doi.org/10.4086/toc.2017.v013a004 (Definition 1.1, Theorem 1.3, Theorem 2.1 and Section 3).
