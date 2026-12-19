# Solutions that are powers of a single letter

For a fixed constant, a one-variable word equation has no solution that is a power of it, or exactly one, or has every power of it as a solution; which of the three holds is decided in linear time.

Let $\mathcal A = \mathcal B$ be a one-variable word equation over the alphabet $\Gamma$ of constants in the normal form

$$A_0 X A_1 \cdots X A_{n_{\mathcal A}} = X B_1 \cdots X B_{n_{\mathcal B}},$$

with $A_0 \ne \varepsilon$ and exactly one of $A_{n_{\mathcal A}}$, $B_{n_{\mathcal B}}$ empty, and consider the solutions $S$ with $S(X) \ne \varepsilon$. Fix a constant $a \in \Gamma$. Then exactly one of the following holds:

- no substitution $S(X) = a^\ell$ with $\ell \ge 1$ is a solution;
- exactly one $\ell \ge 1$ gives a solution $S(X) = a^\ell$;
- every $\ell \ge 1$ gives a solution $S(X) = a^\ell$.

Which case holds, and the length $\ell$ in the second case, is computed in $O(|\mathcal A| + |\mathcal B|)$ word-RAM steps. Neither the first word nor the last word is assumed to be a power of $a$. The source states the bound without naming a machine model.

## Depends on

- [Normal form of a one-variable word equation](normal-form.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [The word-RAM model](../../../fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Lemma 11 (p. 15), with the standing exclusion of the substitution $S(X) = \varepsilon$ from Section 2.1 (p. 5). Preprint: arXiv:1302.3481v2.
