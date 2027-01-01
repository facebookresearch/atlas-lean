# Dershowitz's recursive path ordering

For any well-founded precedence on a finite signature, the recursive path ordering on terms is a simplification ordering, hence well-founded, and proves termination of every rewrite system all of whose rules decrease.

**Theorem (Dershowitz, 1982).** Let $F$ be a finite signature with a strict partial order $\succ$ (precedence) on $F$, and define the recursive path ordering $>_{\mathrm{rpo}}$ on ground terms by: $s = f(s_1, \dots, s_m) >_{\mathrm{rpo}} t = g(t_1, \dots, t_n)$ iff (i) $s_i \ge_{\mathrm{rpo}} t$ for some $i$, or (ii) $f \succ g$ and $s >_{\mathrm{rpo}} t_j$ for all $j$, or (iii) $f = g$ and $\{s_1, \dots, s_m\} >^{\mathrm{mul}}_{\mathrm{rpo}} \{t_1, \dots, t_n\}$ in the multiset extension, where $\ge_{\mathrm{rpo}}$ includes equivalence up to permutation of arguments at every level of the terms, and the multisets in (iii) are formed from the classes of this equivalence, so that equivalent arguments cancel. Then $>_{\mathrm{rpo}}$ is a simplification ordering: it is closed under contexts and substitutions and has the subterm property. Consequently it is well-founded, and every term rewriting system with $l >_{\mathrm{rpo}} r$ for all rules (extended to terms with variables) is terminating.

## Expansion

Monotonicity and stability under substitution are proved by induction on term size from the recursive definition, and the subterm property is case (i). Well-foundedness follows from Kruskal's tree theorem: any simplification ordering over a finite signature is well-founded, since an infinite descending chain would contain an embedding of an earlier term in a later one, contradicting the subterm property and irreflexivity. Termination of the rewrite system then follows from compatibility with the rules.

Key unstated prerequisites needed before this node is ready for formalization:

- Multiset extensions of orderings and their well-foundedness
- Kruskal's tree theorem and well-foundedness of simplification orderings

## Depends on

- [The Dershowitz–Manna multiset ordering is well-founded](../../term-rewriting/termination/the-multiset-extension-preserves-well-foundedness.md)
- [Reduction orderings characterize termination](../../term-rewriting/reduction-orderings-characterize-termination.md)

## Proof depends on

- [Kruskal's tree theorem](../../term-rewriting/kruskal-s-tree-theorem.md)
- [The Dershowitz–Manna multiset ordering is well-founded](../../term-rewriting/termination/the-multiset-extension-preserves-well-foundedness.md)
- [Reduction orderings characterize termination](../../term-rewriting/reduction-orderings-characterize-termination.md)

## Sources

- N. Dershowitz, "Orderings for term-rewriting systems", Theoretical Computer Science 17(3) (1982), 279–301, [doi:10.1016/0304-3975(82)90026-3](https://doi.org/10.1016/0304-3975%2882%2990026-3) (main theorems on simplification orderings and the recursive path ordering).
