# The paired family of path counts is in exact VNP over every field

Let $F$ be a field and let $P^F_n$ be the coefficient image in $F$ of the integer polynomial $P_n=\sum_xU_n(x)\prod_iX_{i,x_i}$ on the variables $X_{i,b}$, $i\in[n]$, $b\in\{0,1\}$, as on the page on the [paired family of unsigned path counts](the-paired-family-of-path-counts-has-degree-n.md).

Polynomial bounds mean $An^d$ beyond a threshold, for fixed natural $A$, $d$ and threshold. Exact $\mathsf{VP}_F$ requires polynomial bounds on the arity (the number of variables), the total degree and the minimum exact circuit size of the polynomials indexed by $n$. Circuit size charges each binary $+,-,\times$ gate on constants, variables or earlier results; inputs and constants and selection of an available output do not add gates, and field constants are arbitrary. Exact $\mathsf{VNP}_F$ also bounds the target arity and degree, and sums one exact $\mathsf{VP}_F$ verifier family over all Boolean assignments to a polynomially bounded finite witness type, leaving the target variables formal.

**Theorem.** Over every field $F$, the family $(P^F_n)_n$ is in exact $\mathsf{VNP}_F$.

## Depends on

- [The paired family of unsigned path counts has degree n over every field](the-paired-family-of-path-counts-has-degree-n.md)

## Proof depends on

None.

## Expansion

The page is not ready because its proof is not stated on any page. In the source, $P_n^F$ is the sum over the words $x$ and over the machine-choice strings $w$ of length $n^{c}$, where $c$ is the clock exponent, of the Boolean value of a deterministic verifier of the pair $(x,w)$ times $\prod_jX_{j,x_j}$ (`map_P_eq_sum_witnesses`), and the verifier has circuits of polynomial size (`VerifierFamily.lean`). Stating this needs the decoder and the machine of the [clocked two-tape path counts](clocked-two-tape-path-counts.md), the canonical encoding of an accepting path as a witness string, the verifier, and a page on the exact classes with the definition of exact circuit size; each is a prerequisite page.

## Sources

- OpenAI, [`P_isVNP`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/VerifierFamily.lean#L13-L15) (used in the VNP-completeness assertion [`P_vnpComplete`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Hardness.lean#L53-L61)), the [expansion over input words and machine-choice strings](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairedFamily.lean#L99-L111), the [exact classes](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Classes.lean#L18-L54), and the [definition of minimum exact circuit size](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CircuitSize.lean#L1-L50).
- The repository's comparator configuration ([VPVNP.json](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.json)) names only `OAI.Computability.VPVNP.Standalone.vp_ne_vnp`, whose proof ([`vp_ne_vnp_of_uniform_P`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/SeparationConsequences.lean#L61-L68)) uses `P_isVNP`; so the membership statement lies in a comparator-checked proof.
