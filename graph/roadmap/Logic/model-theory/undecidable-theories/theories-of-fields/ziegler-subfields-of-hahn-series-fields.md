# Ziegler's subfields of a Hahn series field

Let $k$ be a countable [field](../../../../Algebra/rings-and-fields/field.md) and $\Gamma$ a countable nontrivial ordered abelian group. Let $k((\Gamma))$ be the field of formal series $\sum_{\gamma} a_\gamma t^\gamma$ with $a_\gamma \in k$ and well-ordered support, with the valuation $v_\Gamma$ sending a nonzero series to the minimum of its support, and let $k(\Gamma)$ be its subfield of fractions of series with finite support. Let $v$ be a valuation on $k((\Gamma))$ that extends uniquely to every algebraic extension (a henselian valuation) and is the [composite](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md) $v = v' \circ v_\Gamma$ of $v_\Gamma$ with a valuation $v'$ on $k$. Fix one of two readings of *pliant*: an element is pliant over a subfield if it is algebraic over it, or, in the other reading, if it is [separably](../../../../FieldTheory/extensions-and-closure/separable-extension.md) algebraic over it. Then for every prime $q > \operatorname{char}(k)$ there is a field $K_q$ with $k(\Gamma) \subseteq K_q \subseteq k((\Gamma))$ such that

1. $(K_q, v_\Gamma|_{K_q})$ is an immediate extension of $(k(\Gamma), v_\Gamma|_{k(\Gamma)})$, and $(K_q, v|_{K_q})$ is an immediate extension of $(k(\Gamma), v|_{k(\Gamma)})$;
2. $\mathbb Z$, if $k$ has [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $0$, or $\mathbb F_p[z]$ for some $z \in k((\Gamma))$ transcendental over $\mathbb F_p$, if $k$ has characteristic $p > 0$, is definable with parameters in $K_q$ in the language of rings with a predicate for the valuation ring of $v|_{K_q}$;
3. if $a \in k((\Gamma)) \setminus K_q$ is pliant over $K_q$, then $q \mid [K_q(a) : K_q]$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-extension.md)
- [Composite valuation and coarsening of higher-rank valuations](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/composite-valuation-and-coarsening.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

None.

## Expansion

- Define immediate extension of valued fields (used without definition in Tyrrell, Section 4).
- Define ordered abelian group (used without definition in Tyrrell, Section 4).
- Define a valuation on a field (used without definition in Tyrrell, Section 4).
- Define the valuation ring of a valuation (used without definition in Tyrrell, Section 4).
- Define definability with parameters of a subset of a structure in a given language (used without definition in Tyrrell, Section 4).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Section 4, Theorem 4.8 and its proof.
