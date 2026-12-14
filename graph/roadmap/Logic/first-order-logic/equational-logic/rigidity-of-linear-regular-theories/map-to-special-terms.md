# The map sending each term of the theory of an instance to a special term

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with alphabet $G$ and words $u$ and $v$, and let $\mathcal{S}p(T)$ be its set of [special terms](interpretation-of-t0-and-special-terms.md). The map $t \mapsto \hat t$ from the terms of $T$ to $\mathcal{S}p(T)$ is defined by recursion on $t$:

- $\hat t = x_i$ if $t$ is a variable $x_i$;
- $\hat t = \widehat{t'}$ if $t = g(t')$, where $g$ is a letter of $G$ or $g = \alpha$;
- $\hat t = m(u(\alpha(\widehat{t_1})), \widehat{t_2})$ if $t = m(w(\alpha(t_1)), t_2)$ for a word $w$ over $G$ with $T \vdash u(x) = w(x)$;
- $\hat t = m(v(\alpha(\widehat{t_1})), \widehat{t_2})$ if $t = m(w(\alpha(t_1)), t_2)$ for a word $w$ over $G$ with $T \vdash v(x) = w(x)$, and the instance does not hold;
- $\hat t = m(\widehat{t_1}, \widehat{t_2})$ if $t = m(t_1, t_2)$ and none of the above applies.

Here $T \vdash$ is provability in the [equational theory](linear-regular-equational-theories.md) $T$, and an instance holds when $u$ and $v$ are equivalent under its Thue system.

## Remarks

The source defines: "The function $\widehat{(-)} : \mathcal{T}r(T) \to \mathcal{S}p(T)$ is defined, for $t = t(x_1, \dots, x_n) \in \mathcal{T}r(T)$ as follows", with the five cases "$x_i$ if $t = x_i$", "$\widehat{t'}$ if $t = g(t')$ where $g \in G \cup \{\alpha\}$", "$m(u\alpha(\widehat{t_1}), \widehat{t_2})$ if $t = m(w\alpha(t_1), t_2)$ and $T \vdash u(x) = w(x)$", "$m(v\alpha(\widehat{t_1}), \widehat{t_2})$ if $t = m(w\alpha(t_1), t_2)$ and $T \vdash v(x) = w(x)$ and not (2)" and "$m(\widehat{t_1}, \widehat{t_2})$ if $t = m(t_1, t_2)$, and none of the above applies." (p. 5).

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [The interpretation of T₀ in the theory of an instance, and special terms](interpretation-of-t0-and-special-terms.md)
- [Linear-regular equational theories](linear-regular-equational-theories.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, p. 5 (the function $\widehat{(-)}$).
