# Support of perfect-matching product weights

Let $G$ be a finite loopless multigraph with labelled edges. A perfect matching is a subset of labels containing exactly one edge incident to each vertex. Let $p$ be a probability law on perfect matchings, with edge marginals $x_e=\Pr_p(e\in M)$. For each perfect matching $M$ define $q_x(M)=\prod_{e\in M}x_e$. Then $q_x(M)\ge 0$ for every $M$, and $q_x(M)>0$ whenever $p(M)>0$. The empty product is one, and each parallel edge has its own marginal coordinate.

## Depends on

- [Labelled perfect matching](../is-labelled-perfect-matching.md)
- [Labelled edge indicator](../labelled-edge-indicator.md)

## Proof outline

If $p(M)>0$, then for every $e\in M$ the nonnegative sum defining $x_e$ includes $p(M)$. Thus all factors of $q_x(M)$ are positive. Nonnegativity without the support assumption holds because all marginals are nonnegative.

## Sources

- OpenAI, [`matching_boolean_factor_pos`, included-edge case](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/EntropyUpper.lean#L79-L92); [definition and nonnegativity of `matchingProduct`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L334-L340); [positivity calculation in `matching_entropy_le_F`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L450-L460). These are steps in the checked upper-bound proof.
