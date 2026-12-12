# An explicit paired-variable VNP-complete family

For $n\in\mathbb N$ use variables $X_{i,b}$ for $i\in[n]=\{0,\ldots,n-1\}$ and $b\in\{0,1\}$. For each length-$n$ bit word $x$, take the unsigned coefficient $U_n(x)$ from the [clocked two-tape path counts](clocked-two-tape-path-counts.md), with clock $n^{10^9}$. The integer polynomial is $P_n=\sum_x U_n(x)\prod_i X_{i,x_i}$. Let $P_n^F$ be its coefficient image in a field $F$.

Over every field $F$, at every index $n$ the variable type has cardinality $2n$, the polynomial $P_n^F$ is homogeneous of degree $n$, its total degree equals $n$, and the degree in each variable is at most one. The family is in exact $\mathsf{VNP}_F$, and every exact $\mathsf{VNP}_F$ family $f_n$ on varying finite variable types is a polynomial projection of it. This means there is a polynomially bounded index function $r(n)$ (not necessarily monotone), and at each $n$ a substitution of each variable of $P^F_{r(n)}$ by a variable of $f_n$ or a constant in $F$, giving $f_n$ as a formal polynomial.

Here polynomial bounds mean $A n^d$ beyond a threshold. Exact $\mathsf{VP}_F$ requires polynomial bounds on arity, degree and minimum exact circuit size. Circuit size charges each binary $+,-,\times$ gate on constants, variables or earlier results; inputs/constants and selection of an available output do not add gates. Exact $\mathsf{VNP}_F$ also bounds the target arity and degree, and sums one exact VP verifier over all Boolean assignments to a polynomially bounded finite witness type while leaving the target variables formal.

## Proof

The structural claims (the cardinality $2n$, homogeneity of degree $n$, total degree $n$, degree at most one in each variable) are the [proposition on the paired family](the-paired-family-of-path-counts-has-degree-n.md). Membership in exact $\mathsf{VNP}_F$ is [the page on membership](the-paired-family-is-in-exact-vnp.md), and the projection property of every exact $\mathsf{VNP}_F$ family is [the page on completeness](every-vnp-family-projects-to-the-paired-family.md); together they are the statement of `explicit_complete_family`, whose proof is exactly this assembly.

## Depends on

- The unsigned coefficient in the [clocked two-tape path counts](clocked-two-tape-path-counts.md), and the formal circuit size, Boolean verifier sums and polynomial projections specified above.

## Proof depends on

- [The paired family of unsigned path counts has degree n over every field](the-paired-family-of-path-counts-has-degree-n.md)
- [The paired family of path counts is in exact VNP over every field](the-paired-family-is-in-exact-vnp.md)
- [Every exact VNP family is a polynomial projection of the paired family](every-vnp-family-projects-to-the-paired-family.md)

## Expansion

The page is not ready until the two not-ready pages it depends on for the proof (membership in exact $\mathsf{VNP}$ and completeness) are, which in turn need the decoder and machine of the clocked two-tape path counts and the exact classes as pages; see their `## Expansion` sections.

## Related topics

- [Exact VP–VNP predicate inequality on paired variables](exact-vp-ne-vnp-on-two-n-variables.md) does not name a separating witness or prove completeness.

## Sources

- OpenAI, [Complete family and all structural claims](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/FamilyResult.lean#L9-L25), [Paired polynomial and specialization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairedFamily.lean#L22-L101), [Clocked decoding and accepting count](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/UniversalMachine.lean#L152-L263), and [Exact classes and projections](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Classes.lean#L18-L65).
- The repository's comparator configuration ([VPVNP.json](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.json)) names only `OAI.Computability.VPVNP.Standalone.vp_ne_vnp`; of the claims of this page its proof uses the membership in exact VNP (`P_isVNP`) only.
