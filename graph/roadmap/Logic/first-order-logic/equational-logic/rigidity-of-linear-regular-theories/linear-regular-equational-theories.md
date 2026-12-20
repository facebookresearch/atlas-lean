# Linear-regular equational theories

An *equational theory* $T = (L, A)$ consists of a language $L = \bigcup_{n \in \omega} L_n$ and a set $A$ of [equations in context](linear-regular-terms-and-equations.md) over $L$, its axioms. For an equation in context $s = t : \vec x_n$ over $L$, $T \vdash s = t : \vec x_n$, also written $A \vdash s = t : \vec x_n$, means that $s \approx t$ is derivable from the equations of $A$ in the [equational calculus](../equational-calculus.md); the equation is then a *consequence* of $T$.

$T$ is a *linear-regular theory* if every consequence of $T$ is a consequence of the linear-regular consequences of $T$: whenever $A \vdash s = t : \vec x_n$, also $A_{\mathrm{lr}} \vdash s = t : \vec x_n$, where $A_{\mathrm{lr}}$ is the set of the [linear-regular](linear-regular-terms-and-equations.md) equations in context $s' = t' : \vec x_k$, $k \in \omega$, with $A \vdash s' = t' : \vec x_k$.

## Remarks

The source's claims beyond the statement above. The source takes provability from a set of axioms to be provability in equational logic (p. 2) and describes a derivation as a finite sequence of rewrite steps, each of which replaces, inside a term, a substitution instance of one side of an axiom by the corresponding instance of the other side (p. 2). The page reads provability in context, $A \vdash s = t : \vec x_n$, as derivability of $s \approx t$ in the equational calculus. The source gives the theories of monoids, of commutative monoids and of monoids with an anti-involution as examples of linear-regular theories, without proof (p. 1).

## Depends on

- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)
- [Equational calculus](../equational-calculus.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 1, p. 1 (examples), and Section 2, pp. 1–2 (equational theories, derivations and linear-regular theories).
