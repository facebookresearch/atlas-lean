# Interpretations of equational theories

Let $T = (L, A)$ and $T' = (L', A')$ be [equational theories](linear-regular-equational-theories.md). Let $I$ be a family of functions $I_n : L_n \to \mathcal{T}r(L', \vec x_n)$, $n \in \omega$, assigning to each $n$-ary function symbol $f$ of $L$ a [term in context](linear-regular-terms-and-equations.md) $I(f) : \vec x_n$ of $L'$. Its extension $\bar I : \mathcal{T}r(L, \vec x_n) \to \mathcal{T}r(L', \vec x_n)$, for each $n \in \omega$, is defined by recursion on terms: $\bar I(x_i) = x_i$ for $i = 1, \dots, n$, and

$$
\bar I(f(t_1, \dots, t_k)) = I(f)(x_1 \backslash \bar I(t_1), \dots, x_k \backslash \bar I(t_k))
$$

for $f \in L_k$ and $t_1, \dots, t_k \in \mathcal{T}r(L, \vec x_n)$, the term obtained from $I(f)$ by substituting $\bar I(t_1), \dots, \bar I(t_k)$ simultaneously for $x_1, \dots, x_k$. Such a family is an *interpretation* $I : T \to T'$, a morphism of equational theories, if it preserves the axioms: $A' \vdash \bar I(t) = \bar I(s) : \vec x_n$ for every axiom $t = s : \vec x_n$ in $A$.

## Remarks

The source's claims beyond the statement above. The source identifies two interpretations $I, I' : (L, A) \to (L', A')$ when $A' \vdash I(f) = I'(f) : \vec x_n$ for every $n \in \omega$ and every $f \in L_n$ (p. 2).

## Depends on

- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 2, p. 2 (interpretations and their extension to terms).
