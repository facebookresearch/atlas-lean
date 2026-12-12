# One-variable solutions are powers of the first word

Every solution of a one-variable word equation in normal form substitutes a power of the first word followed by a prefix of it, so a solution is determined by its length.

Let $\mathcal A = \mathcal B$ be a one-variable word equation over the alphabet $\Gamma$ of constants in the normal form

$$A_0 X A_1 \cdots X A_{n_{\mathcal A}} = X B_1 \cdots X B_{n_{\mathcal B}},$$

with $A_0 \ne \varepsilon$ and exactly one of $A_{n_{\mathcal A}}$, $B_{n_{\mathcal B}}$ empty. Then every solution $S$ of $\mathcal A = \mathcal B$ with $S(X) \ne \varepsilon$ satisfies

$$S(X) = A_0^k A$$

for some $k \ge 0$ and some prefix $A$ of $A_0$. In particular two solutions of the same length are equal, so a solution is determined by the length of $S(X)$.

## Depends on

- [Normal form of a one-variable word equation](normal-form.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Lemma 2 (p. 6), with the standing exclusion of the substitution $S(X) = \varepsilon$ from Section 2.1 (p. 5). Preprint: arXiv:1302.3481v2.
