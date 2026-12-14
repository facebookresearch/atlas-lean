# Conservative interpretations

An [interpretation](interpretations-of-equational-theories.md) $I : T \to T'$ of an [equational theory](linear-regular-equational-theories.md) $T = (L, A)$ in an equational theory $T' = (L', A')$ is *conservative* if, for every [equation in context](linear-regular-terms-and-equations.md) $s = t : \vec x_n$ over $L$,

$$
T' \vdash \bar I(s) = \bar I(t) : \vec x_n \quad \text{implies} \quad T \vdash s = t : \vec x_n.
$$

## Remarks

The source defines: "An interpretation $I : T \to T'$ is conservative iff for any equation in context $s = t : \vec x_n$ in $T$ if $T' \vdash \bar I(s) = \bar I(t) : \vec x_n$ then $T \vdash s = t : \vec x_n$." (p. 2).

## Depends on

- [Interpretations of equational theories](interpretations-of-equational-theories.md)
- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 2, p. 2 (conservative interpretations).
