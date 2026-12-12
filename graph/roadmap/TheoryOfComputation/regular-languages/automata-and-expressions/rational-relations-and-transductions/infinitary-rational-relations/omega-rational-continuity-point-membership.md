# Nonemptiness of the continuity set of an ω-rational function is in Σ¹₁

Let $S$ be the set of natural-number codes of functional Büchi transducers $\mathcal{T}$ for which the partial function $F_{\mathcal{T}}$ has a point of continuity relative to its domain. Then $S$ belongs to the lightface class $\Sigma^1_1$. Nonfunctional transducers are excluded, and functionality is decidable.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Büchi acceptance condition](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof sketch

For a finite word $u$, let $[u]$ be the cylinder of infinite words extending $u$. Fix a functional $\mathcal T$ and write $F=F_{\mathcal T}$. For $x\in\operatorname{Dom}(F)$, continuity at $x$ is equivalent to the following: for each $n\ge 1$ there is $k\ge 1$ such that all outputs from $[x|_{k+1}]\cap\operatorname{Dom}(F)$ have the same prefix of length $n+1$. Here $x|_m$ is the initial word of length $m$; the strict radius $2^{-k}$ in the prefix metric accounts for the $k+1$. The cylinder contains $x$, so the common output prefix has to be the prefix of $F(x)$.

Given the finite prefix and $n$, restrict the transducer's inputs to the cylinder and project the restricted relation onto its outputs. The restriction and projection give a Büchi automaton for the output language. For each output word of length $n+1$, one can test whether its cylinder meets this language by Büchi emptiness. Thus the common-prefix test uses only the finite input prefix. Domain membership is itself arithmetical in $x$ because the domain is effectively ω-regular. The $\forall n\,\exists k$ test and the domain condition together remain arithmetical in $x$ and the transducer code. Existentially quantifying the infinite input word gives the required $\Sigma^1_1$ formula.

## Sources

- O. Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7), 1481–1497 (2012), [doi:10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). Lemma 4.7, and the functionality decision result cited in Theorem 4.3, in [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1).
