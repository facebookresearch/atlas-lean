# Density of lexicographic orders of context-free languages is undecidable

Order binary words lexicographically, with $0 < 1$: $u <_\ell v$ if $u$ is a proper prefix of $v$,
or if $u = x0y$ and $v = x1z$ for some words $x,y,z$.

No [multi-stack Turing machine](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
decides, given an [encoded context-free grammar](../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md)
$G$ over $\{0,1\}$, whether the language $L(G)$ generated from its start nonterminal is dense in this order.
Density means that $L(G)$ contains at least two words and that for every $u,v \in L(G)$ with
$u <_\ell v$ there is a word $w \in L(G)$ with $u <_\ell w <_\ell v$. A least or greatest word is allowed.

## Remarks

The source's claims beyond the statement above. From an instance $(\alpha, \beta)$ of the Post correspondence problem the proof builds a context-free prefix grammar $G_{\alpha,\beta}$ over a larger alphabet whose language, under the lexicographic order, is dense if and only if $(\alpha, \beta)$ has no solution (Proposition 3.1 of the source) (not read; unverified). The proof of Theorem 3.3 encodes its letters into $\{0,1\}$ by an order-preserving coding; in the no-solution case it is then a dense order of [type $\eta$](lexicographic-order-type-eta.md) (Remark 3.2 and Theorem 3.3) (not read; unverified). Comparing with a right-linear prefix grammar for a regular language of order type $\eta$ gives [Theorem 3.4](lexicographic-isomorphism-prefix-grammars.md) (not read; unverified).

## Informally uses

- [The Post correspondence problem is undecidable](../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- Source: [Z. Ésik, *An undecidable property of context-free linear orders* (arXiv:1004.1736v1, Section 1, Section 2 and Theorem 3.3)][esik2011undecidable] (not read; unverified). *Information Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018.

[esik2011undecidable]: https://arxiv.org/abs/1004.1736v1
