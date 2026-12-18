# Fixed-length binary coding embeds a free monoid

Let $A$ be a finite alphabet with $|A|\ge 2$, and put $\ell=\lceil\log_2|A|\rceil$. Let $c$ assign distinct binary words of length $\ell$ to distinct letters of $A$. Extend $c$ to $A^*$, the monoid of finite words over $A$ under concatenation, by replacing each letter by its assigned block, in order, and sending the empty word to the empty word. This extension is an injective monoid homomorphism from $A^*$ into $\{0,1\}^*$.

## Depends on

- [Word](../decision-problems-in-semigroups/word.md)

## Proof depends on

None.

## Sources

- J.-C. Birget and A. L. Talambutsa, "The symmetric Post correspondence problem, and errata for the freeness problem for matrix semigroups", International Journal of Algebra and Computation 32 (2022), 1261–1274, doi:10.1142/S0218196722500540; arXiv:2112.02408v2, proof of Proposition 2.1, final paragraph, p. 3; proof of Proposition 3.4, four-letter specialization, p. 11.
