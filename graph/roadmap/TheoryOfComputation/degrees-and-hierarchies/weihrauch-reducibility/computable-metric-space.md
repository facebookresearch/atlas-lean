# Computable metric space

A *computable metric space* is a separable metric space $(X,d)$ with a chosen
dense sequence $\alpha:\mathbb N\to X$ for which $(d(\alpha(i),\alpha(j)))_{i,j\in\mathbb N}$
is a computable double sequence of reals. Thus one algorithm, given $i,j,k$, can
approximate $d(\alpha(i),\alpha(j))$ by a rational with error at most $2^{-k}$.
Completeness is not required. For instance, $\mathbb Q$ with its usual distance
and a standard effective enumeration of the rationals is a computable metric space:
the basic distances are rational and can be computed exactly.

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definition 2.6, item 1 (p. 6); Proposition 7.7, item 1 (p. 23) assumes completeness separately. Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4.
