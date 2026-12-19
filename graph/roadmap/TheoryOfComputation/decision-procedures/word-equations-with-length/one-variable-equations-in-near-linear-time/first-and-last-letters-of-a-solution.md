# First and last letters of one-variable solutions

Every nonempty solution of a one-variable word equation in normal form begins with the first letter of the first word and ends with the last letter of the last word, and the solutions that are powers of a single letter are pinned down by the first word.

Let $\mathcal A = \mathcal B$ be a one-variable word equation over the alphabet $\Gamma$ of constants in the normal form

$$A_0 X A_1 \cdots X A_{n_{\mathcal A}} = X B_1 \cdots X B_{n_{\mathcal B}},$$

with $A_0 \ne \varepsilon$ and exactly one of $A_{n_{\mathcal A}}$, $B_{n_{\mathcal B}}$ empty, and consider the solutions $S$ with $S(X) \ne \varepsilon$. For a constant $a$, the $a$-prefix of a word is its longest prefix in $a^*$. Then:

1. for every solution $S$, the first letter of $S(X)$ is the first letter of $A_0$, and the last letter of $S(X)$ is the last letter of whichever of $A_{n_{\mathcal A}}$, $B_{n_{\mathcal B}}$ is nonempty;
2. if $A_0 \in a^+$, then $S(X) \in a^+$ for every solution $S$;
3. if the first letter of $A_0$ is $a$ and $A_0 \notin a^+$, then at most one solution has $S(X) \in a^+$, and whether it exists, together with its length, is computed in $O(|\mathcal A| + |\mathcal B|)$ word-RAM steps;
4. in that case, every solution with $S(X) \notin a^+$ has an $a$-prefix of the same length as the $a$-prefix of $A_0$.

The source states the bound of item 3 without naming a machine model.

## Depends on

- [Normal form of a one-variable word equation](normal-form.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [The word-RAM model](../../../fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Lemma 1 (p. 5), with the standing exclusion of the substitution $S(X) = \varepsilon$ from Section 2.1 (p. 5). Preprint: arXiv:1302.3481v2.
