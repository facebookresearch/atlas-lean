# Linear-regular equational theories

An *equational theory* $T = (L, A)$ consists of a language $L = \bigcup_{n \in \omega} L_n$ and a set $A$ of [equations in context](linear-regular-terms-and-equations.md) over $L$, its axioms. For an equation in context $s = t : \vec x_n$ over $L$, $T \vdash s = t : \vec x_n$, also written $A \vdash s = t : \vec x_n$, means that $s \approx t$ is derivable from the equations of $A$ in the [equational calculus](../equational-calculus.md); the equation is then a *consequence* of $T$.

$T$ is a *linear-regular theory* if every consequence of $T$ is a consequence of the linear-regular consequences of $T$: whenever $A \vdash s = t : \vec x_n$, also $A_{\mathrm{lr}} \vdash s = t : \vec x_n$, where $A_{\mathrm{lr}}$ is the set of the [linear-regular](linear-regular-terms-and-equations.md) equations in context $s' = t' : \vec x_k$, $k \in \omega$, with $A \vdash s' = t' : \vec x_k$.

## Remarks

The source defines: "By an equational theory we mean a pair of sets $T = (L, A)$, $L = \bigcup_{n \in \omega} L_n$ and $L_n$ is the set of $n$-ary operations. The sets of operations of different arities are disjoint." (p. 1), and refers to "the provability in the equational logic from axioms in the set of axioms $A'$ (or theory $T'$)" (p. 2), with "A derivation consists of a finite number of rewrite steps. One rewrite step replaces a part of a term tree that matches a substitution of one side of an equation in $T$ by the same substitution of the other side of that equation." (p. 2). It defines: "An equational theory $T = (L, A)$ is a linear-regular theory iff all the consequences of $T$ are consequences of linear-regular consequences of $T$." (p. 2). The page reads provability in context, $A \vdash s = t : \vec x_n$, as derivability of $s \approx t$ in the equational calculus.

The source's claims beyond the statement above. "For example the theory of monoids, commutative monoids, and monoids with anti-involution are linear-regular." (p. 1). The source gives no proof of this claim.

## Depends on

- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)
- [Equational calculus](../equational-calculus.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 1, p. 1 (examples), and Section 2, pp. 1–2 (equational theories, derivations and linear-regular theories).
