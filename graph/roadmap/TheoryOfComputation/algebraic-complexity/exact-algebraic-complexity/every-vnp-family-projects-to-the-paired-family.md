# Every exact VNP family is a polynomial projection of the paired family

Let $F$ be a field and let $P^F_n$ be the coefficient image in $F$ of the integer polynomial $P_n=\sum_xU_n(x)\prod_iX_{i,x_i}$ on the variables $X_{i,b}$, $i\in[n]$, $b\in\{0,1\}$, as on the page on the [paired family of unsigned path counts](the-paired-family-of-path-counts-has-degree-n.md). Polynomial bounds and the exact classes $\mathsf{VP}_F$ and $\mathsf{VNP}_F$ are as on the page on [the paired family in exact VNP](the-paired-family-is-in-exact-vnp.md).

A family $g_n$ on a finite variable type $\tau(n)$ is a *polynomial projection* of $(P^F_n)_n$ if there is a polynomially bounded index function $r(n)$, not necessarily monotone, and for every $n$ a substitution of each variable of $P^F_{r(n)}$ by a variable of $g_n$ or by a constant in $F$ that gives $g_n$ as a formal polynomial.

**Theorem.** Over every field $F$, every exact $\mathsf{VNP}_F$ family $g_n$ on varying finite variable types is a polynomial projection of $(P^F_n)_n$.

## Depends on

- [The paired family of unsigned path counts has degree n over every field](the-paired-family-of-path-counts-has-degree-n.md)
- [The paired family of path counts is in exact VNP over every field](the-paired-family-is-in-exact-vnp.md)

## Proof depends on

None.

## Expansion

The page is not ready because its proof is not stated on any page. In the source, a $\mathsf{VNP}$ summand has a polynomial-size ordered-parse CNF presentation; copying each selected production flag separates its scalar and variable labels; witness variables become free Boolean bits constrained by their selected occurrences, leaving only variable and scalar projection weights; and the universal coefficient machine can check the resulting CNF by querying its payload (`Hardness.lean`, `HardnessCircuitRepresentation.lean`, `HardnessWitness.lean`, `VerifierFamily.lean`). Each step needs its own page, with the decoder and machine of the [clocked two-tape path counts](clocked-two-tape-path-counts.md).

## Sources

- OpenAI, [`pProjects_P_of_isVNP`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Hardness.lean#L43-L49) and its use in [`P_vnpComplete`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Hardness.lean#L53-L61), with [the polynomial projections of the source's exact classes](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Classes.lean#L56-L59).
- The repository's comparator configuration ([VPVNP.json](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.json)) names only `OAI.Computability.VPVNP.Standalone.vp_ne_vnp`; I did not find the completeness statement in its dependency chain (`vp_ne_vnp` uses `P_isVNP`, not `P_vnpComplete`), which is one more reason the page is not ready.
