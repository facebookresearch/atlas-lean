# Extracting the selected fields from a final vertex

The equation graph ends at a vertex carrying a word $W'$. The output of the EDT0L automaton, by contrast, is obtained by applying an accepted endomorphism to a single seed $\#$. The fields of $W'$ for the selected variables are marker-free; the encoded tuple places markers **between** successive fields.

## Depends on

- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)
- [EDT0L language](edt0l-language.md)

## Proof depends on

- [An accepting path recovers a solution](accepting-path-recovers-a-solution.md)

## Expansion

Specify the final output transition and establish that, after composition with the equation-path labels, its value on the seed is the selected tuple of variable images in order. This must include one selected variable (no separator) and no selected variables (the empty tuple, encoded by the empty word). The field identity for an equation-graph path and a formula for the additional transition are distinct requirements.

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), Theorem 2, §§2.7 and 2.9 (the augmentation), and §3.7, Proposition 3 (the field identity).
- The same authors, [journal version](https://doi.org/10.1142/S0218196716500363), *International Journal of Algebra and Computation* 26 (2016), 843–886; [arXiv:1508.02149v2](https://arxiv.org/abs/1508.02149v2), §2, before Corollary 5 (empty-tuple convention).
