# The paired family of unsigned path counts has degree n over every field

For $n\in\mathbb N$ use variables $X_{i,b}$ for $i\in[n]=\{0,\ldots,n-1\}$ and $b\in\{0,1\}$. For each length-$n$ bit word $x$, let $U_n(x)$ be the unsigned coefficient of the [clocked two-tape path counts](clocked-two-tape-path-counts.md), with clock $n^{10^9}$. The integer polynomial is $P_n=\sum_xU_n(x)\prod_iX_{i,x_i}$, the [paired polynomial](the-paired-polynomial-of-a-coefficient-function.md) of $x\mapsto U_n(x)$. For a field $F$ let $P_n^F$ be its coefficient image in $F[X_{i,b}]$.

**Proposition.** Over every field $F$ and for every $n\in\mathbb N$:

1. the variable type has cardinality $2n$;
2. $P_n^F$ is homogeneous of degree $n$;
3. the total degree of $P_n^F$ is exactly $n$;
4. every variable has degree at most one in $P_n^F$.

## Proof

By the lemma on paired polynomials, $P_n^F$ is the paired polynomial of the words' counts $U_n(x)$ mapped to $F$, so it is homogeneous of degree $n$ and each variable has degree at most one. For $n=0$ the total degree is at most $0$ by homogeneity. For $n>0$, the all-false word starts with a zero bit and decodes the empty program, which has exactly one accepting path, so its coefficient is $1\ne0$ in $F$, and the lemma gives total degree $n$, also after base change to positive characteristic.

## Depends on

- [The paired polynomial of a coefficient function](the-paired-polynomial-of-a-coefficient-function.md)
- [Clocked two-tape path counts](clocked-two-tape-path-counts.md)

## Proof depends on

- [The paired polynomial of a coefficient function](the-paired-polynomial-of-a-coefficient-function.md)
- [Clocked two-tape path counts](clocked-two-tape-path-counts.md)

## Expansion

The page is not ready because nothing settles it: The repository's only documented check for this development is the comparator configuration [VPVNP.json](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.json), listed in `lean/formalization.yaml`, which names one statement, `OAI.Computability.VPVNP.Standalone.vp_ne_vnp`. Its proof ([`vp_ne_vnp_of_uniform_P`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/SeparationConsequences.lean#L61-L68)) uses `P_isVNP` and the lower-bound chain, not `explicit_complete_family`; I did not find the lemmas of this page in that chain. The README of the repository calls its manuscripts "raw research data" and says that unformalized results "could have issues", so the preprint does not settle anything either. It also depends on the clocked two-tape path counts page, which is itself still a node to expand.

## Sources

- OpenAI, [the integer polynomial of equation (1.1), its interpretation in a commutative ring, and the total degree after base change](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairedFamily.lean#L88-L131), and the [structural clause of `explicit_complete_family`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/FamilyResult.lean#L9-L16).
