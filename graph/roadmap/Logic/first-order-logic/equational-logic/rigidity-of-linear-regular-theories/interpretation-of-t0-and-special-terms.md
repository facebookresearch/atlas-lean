# The interpretation of T₀ in the theory of an instance, and special terms

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with words $u$ and $v$, and let $T_0$ be the [theory with symbols $l$, $r$, $m$](the-theory-t0.md). Let $I$ assign to the symbols of $T_0$ the terms of $T$ in context $x_1, x_2$

$$
I(l) = m(u(\alpha(x_1)), x_2), \qquad I(r) = m(v(\alpha(x_1)), x_2), \qquad I(m) = m(x_1, x_2),
$$

and let $\bar I$ be its [extension to terms](interpretations-of-equational-theories.md) of $T_0$: $\bar I(x_i) = x_i$, $\bar I(l(s_1, s_2)) = m(u(\alpha(\bar I(s_1))), \bar I(s_2))$, $\bar I(r(s_1, s_2)) = m(v(\alpha(\bar I(s_1))), \bar I(s_2))$ and $\bar I(m(s_1, s_2)) = m(\bar I(s_1), \bar I(s_2))$. A term of $T$ is *special* if it is $\bar I(s)$ for some term $s$ of $T_0$; $\mathcal{S}p(T)$ is the set of special terms.

## Remarks

The source defines: "Now we define a linear-regular interpretation $I : T_0 \to T$ as follows $I(l) = m(u\alpha(x_1), x_2)$, $I(r) = m(v\alpha(x_1), x_2)$, $I(m) = m(x_1, x_2)$." (p. 5), and "Special terms of $T$ are terms in the image of the function $\bar I : \mathcal{T}r(T_0) \to \mathcal{T}r(T)$. The set of special terms is denoted by $\mathcal{S}p(T)$." (p. 5).

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [The theory T₀ with the axiom l(x₁, x₂) = r(x₂, x₁)](the-theory-t0.md)
- [Interpretations of equational theories](interpretations-of-equational-theories.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, p. 5 (the interpretation $I$ and special terms).
