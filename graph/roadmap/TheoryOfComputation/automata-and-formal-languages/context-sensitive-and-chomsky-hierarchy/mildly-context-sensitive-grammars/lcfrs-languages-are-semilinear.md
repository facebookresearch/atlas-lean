# Languages of linear context-free rewriting systems are semilinear

The linear, non-erasing composition of a linear context-free rewriting system makes its language letter-equivalent to a context-free language, so its letter counts form a semilinear set.

**Theorem (Vijay-Shanker, Weir and Joshi).** Let $G$ be a [linear context-free rewriting system](linear-context-free-rewriting-system.md) over $\Sigma$ with language $L(G)$. The [Parikh image](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md) of $L(G)$ is a [semilinear](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md) subset of $\mathbb N^{\Sigma}$. In fact $L(G)$ is letter-equivalent to a context-free language.

For semilinearity, write $\psi$ for Parikh vectors. Each rule $B \to f(B_1, \dots, B_r)$ satisfies $\psi(f(\bar x_1, \dots, \bar x_r)) = \sum_q \psi(\bar x_q) + c_f$, where $c_f$ counts the terminals introduced by $f$. The context-free grammar with productions $B \to B_1 \cdots B_r u_f$, where $\psi(u_f) = c_f$, is letter-equivalent to $G$, and Parikh's theorem applies.

## Depends on

- [Linear context-free rewriting system](linear-context-free-rewriting-system.md)
- [Parikh image of a language](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Expansion

Prove the correspondence between derivations of the constructed context-free grammar and Parikh vectors of derived tuples, and apply Parikh's theorem, that the Parikh image of a context-free language is semilinear, which is not yet on the graph.

## Sources

- K. Vijay-Shanker, D. J. Weir and A. K. Joshi, "Characterizing structural descriptions produced by various grammatical formalisms", in *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics (ACL 1987)*, 1987, 104–111, [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190), [ACL Anthology P87-1015](https://aclanthology.org/P87-1015/): Section 4.2 (semilinearity of LCFRL's via a letter-equivalent context-free grammar and Parikh's theorem).
