# Evaluating a polynomial in letter counts

Fix distinct letters $a_1,\ldots,a_m$, with $m\ge 1$, and let $\Sigma=\{a_1,\ldots,a_m\}$.
Write an integer polynomial as a sum of $\ell\ge 1$ terms, with integer coefficients $c_i$ and
nonnegative integer exponents $e_{ij}$. Form the subword history $H$ by using the letter $a_j$
in place of the variable $x_j$:

$$
P(x_1,\ldots,x_m)=\sum_{i=1}^{\ell} c_i\prod_{j=1}^{m} x_j^{e_{ij}},
\qquad H=\sum_{i=1}^{\ell} c_i\bigl(a_1^{\times e_{i1}}\times\cdots\times a_m^{\times e_{im}}\bigr).
$$

Here $a^{\times e}$ is the product of $e$ copies of the single-letter history $a$, not a word
of length $e$. Its zeroth power is the empty-word history $\lambda$, of value $1$; each $c_i$
acts by integer scalar multiplication. The history $H$ is letter-restricted: its only word
monomials are single letters or $\lambda$. For every word $w\in\Sigma^*$, including $\lambda$,
its value is

$$
|w|_H=P(|w|_{a_1},\ldots,|w|_{a_m}),
$$

where $|w|_{a_j}$ counts the occurrences of $a_j$ in $w$.

## Depends on

- [Subword histories](subword-histories.md)
- [Letter-restricted subword histories](is-letter-restricted.md)
- [Scalar multiple of a subword history](scalar-mul.md)
- [Power of a subword history](pow-sh.md)
- [Value of a subword history in a word](eval.md)
- [Parikh vector of a word](../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-vector.md)

## Proof depends on

- [Values of scalar multiples and powers of subword histories](extended-subword-history-eval.md)

## Proof sketch

For nonnegative counts $n_1,\ldots,n_m$, take any interleaving of $n_j$ copies of each $a_j$.
The letter $a_j$ has value $n_j$, so its $e_{ij}$-fold history product has value $n_j^{e_{ij}}$.
Multiplying within each term, scaling by $c_i$, and adding the terms gives Seki’s equation (1).
Every such tuple is realized by an interleaving, and every word is an interleaving with its own
letter counts.

## Sources

- S. Seki, “[Absoluteness of subword inequality is undecidable](https://doi.org/10.1016/j.tcs.2011.10.017),” *Theoretical Computer Science* 418 (2012), 116–120. [arXiv:1108.2758v1](https://arxiv.org/abs/1108.2758v1), §1, Definition 1 and Proposition 1; §2, proof of Theorem 1 through equation (1) and its evaluation on an arbitrary word. The paragraph following Corollary 1 identifies the letter restriction.
