# Nonemptiness of the continuity set of an ω-rational function is in Σ¹₁

Let $S$ be the set of natural-number codes of functional Büchi transducers $\mathcal{T}$ for which the partial function $F_{\mathcal{T}}$ has a point of continuity relative to its domain. Then $S$ belongs to the lightface class $\Sigma^1_1$. Nonfunctional codes are excluded from $S$.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Gire's functionality decision theorem](../tm2-decidable-functional.md)
- [Computable domain and image projections](../computable-projections.md)
- [Büchi acceptance condition](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)
- [Correctness of the Büchi emptiness test](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/is-empty-b-iff.md)
- [Relative continuity characterized by prefixes](../continuous-at-subtype-iff-prefix.md)
- [Strict balls are successor-length cylinders](../mem-cylinder-succ-iff-dist-lt.md)

## Proof sketch

First conjoin the decidable test that the code describes a functional Büchi transducer, using Gire's theorem. For a finite word $u$, let $[u]$ be the cylinder of infinite words extending $u$. Fix a functional $\mathcal T$ and write $F=F_{\mathcal T}$. For $x\in\operatorname{Dom}(F)$, continuity at $x$ is equivalent to the following: for each $n\ge 1$ there is $k\ge 1$ such that all outputs from $[x|_{k+1}]\cap\operatorname{Dom}(F)$ have the same prefix of length $n+1$. Here $x|_m$ is the initial word of length $m$; the strict radius $2^{-k}$ in the prefix metric accounts for the $k+1$. The cylinder contains $x$, so the common output prefix has to be the prefix of $F(x)$.

Given the finite prefix and $n$, restrict the transducer's inputs to the cylinder and project the restricted relation onto its outputs. The restriction and projection give a Büchi automaton for the output language. For each output word of length $n+1$, one can test whether its cylinder meets this language by Büchi emptiness. Thus the common-prefix test uses only the finite input prefix. Express $x\in\operatorname{Dom}(F)$ by the existence of a run of the effectively constructed domain Büchi automaton on $x$ that visits accepting states infinitely often. The assertions that this run follows the transitions and visits accepting states infinitely often are arithmetical in the run and $x$. Combine them with the $\forall n\,\exists k$ finite-prefix test. The input and the accepting run can be encoded together by one function on the natural numbers; existentially quantifying that function gives the required $\Sigma^1_1$ formula.

## Sources

- O. Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7), 1481–1497 (2012), [doi:10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). Lemma 4.7 for the finite-prefix test, Theorem 4.3 for Gire's functionality decision result, and the membership proof of Theorem 3.3 for the joint input-and-accepting-run quantification, in [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1).
